/* 
CM2030 Graphics Programming – Snooker App (Coursework 1)

COMMENTARY (≤ 500 words)

This project is an interactive snooker simulation created using p5.js for drawing and Matter.js for physics. My main goal was to follow the assignment brief while also making design choices that improve how the game feels to play and understand.

The snooker table is drawn using a fixed 2:1 length-to-width ratio so it always stays proportionally correct, even when the window is resized. From this ratio, all other measurements are calculated. The ball diameter is set to one-thirty-sixth of the table width, and the pocket diameter is 1.5 times the ball diameter, matching the specification. The baulk line and D-zone are clearly drawn and are also used directly in the game logic. The cue ball can only be placed inside the D-zone, which enforces the rule through interaction instead of relying on written instructions.

All ball movement and collisions are handled using Matter.js. Each ball is a dynamic physics body with restitution, friction, and air resistance so that collisions feel realistic and balls slow down naturally. The cushions are static bodies with different restitution values, which creates believable rebounds. Using a physics engine for all motion avoids manually moving objects and keeps behaviour consistent.

For the cue interaction, I chose a combination of mouse and keyboard input. The mouse controls the aiming direction, while holding and releasing the spacebar controls shot power. This approach was chosen because it gives precise control and avoids elastic-band style behaviour, where force keeps building unrealistically. The cue ball is also not placed automatically at the start, the player must press a key and click inside the D-zone, which encourages more deliberate and rule-based play.

Three gameplay modes are included. Mode 1 uses a standard snooker layout with reds arranged in a triangle and coloured balls on fixed spots. Mode 2 introduces variation by placing reds in clustered random formations using nested loops and random offsets, so each layout feels slightly different while still being structured. Mode 3 acts as a practice mode, using fewer reds arranged in a fixed formation so the player can focus on aiming and cue control rather than complex ball layouts.

The extensions were added to improve clarity, feedback, and overall user experience. A start screen was included to prevent accidental input and give the game a clear beginning. Mode toggle buttons were added so players do not need to memorise keyboard controls. A guiding line helps users understand shot direction while learning the controls, especially in practice mode. An end-game button allows the player to finish a session cleanly and view a summary instead of restarting manually. A second visual theme, Neon Night, was added to explore a more creative visual style while keeping the gameplay mechanics unchanged. Short audio effects provide feedback for actions such as cue strikes and potting, making interactions feel more responsive, while remaining optional if audio is unavailable. Additionally, a centred “Scratch” popup is shown when the cue ball is potted, clearly informing the player that the score has been reset and that the game must be restarted.
 
*/

"use strict";

/* 
   Imports / Matter.js aliases
*/
const {
  Engine,
  World,
  Bodies,
  Body,
  Composite,
  Events,
  Vector,
  Query
} = Matter;

/* 
   Global state 
*/

// Matter.js engine/world
let engine, world;

// Canvas + table geometry
let canvasW, canvasH;
let table = null; // computed in buildTable()

// Game objects
let cushions = [];         // static bodies (rectangles)
let pocketSensors = [];    // sensor bodies (circles)
let balls = [];            // BallEntity objects (wrappers around Matter bodies)

// Cue / interaction state
let cueBall = null;                // reference to BallEntity (white)
let placingCueBall = false;         // when true, click places cue ball in D
let cueAngle = 0;                   // radians
let powerCharge = 0;                
let charging = false;               // holding SPACE
let canShoot = true;                // disabled during scratch prompt
let lastShotAt = 0;                 

// Modes
let mode = 1;

// UI Buttons Extension (Mode Buttons)
let uiBar = null;                 // p5 DOM container for buttons
let btnMode1 = null;
let btnMode2 = null;
let btnMode3 = null;

// Cached instruction panel rect so DOM elements can be positioned around it.
// Updated each frame by drawUI().
let uiPanelRect = { x: 14, y: 12, w: 780, h: 62 };

// Animations
let impactRipples = [];   // 
let pocketPulses = [];    // map-like array entries 
let potParticles = [];    // visual particles for Theme extension

// Neon Space theme extra: drifting planets 
let planets = [];          // {x,y,r,vx,vy,alpha}

// Trails: Map body.id -> array of trail points
let trails = new Map();   // each point = {x,y,life}

// Score / UI
let score = 0;
let gameMessage = "";       // e.g. scratch prompt
let themeIndex = 0;         // 0 classic, 1 neon space

// Sound Effects (p5.sound) 
// Note: sound only plays after a user gesture (browser autoplay policy).
let soundEnabled = true;
let audioReady = false;
let sfxOsc, sfxEnv, sfxNoise, sfxFilter;
let sfxScratchOsc, sfxScratchEnv;
let sfxNeonOsc, sfxNeonEnv;


// Scratch popup 
// When the cue ball is potted,  reset the score and show a centred
// black rounded popup (instead of putting the message inside the
// instructions panel). The popup stays until the user restarts (R).
let scratchPopup = {
  active: false,
  title: "",
  message: ""
};

// Start screen state 
// The game begins on a splash screen: black background with a red
// "Start Game" button in the centre. Clicking it reveals the snooker game.
let gameStarted = false;

// End screen / summary popup 
// When the user presses the red END GAME button,  freeze gameplay and
// show a centred black rounded popup summarising:
// - total score
// - which modes were played
// - number of restarts
let gameEnded = false;

// Track which modes were used during this run (for the end-game summary).
let modesUsed = new Set();

// Track score earned per mode (helps explain "score in which modes").
// Example: modeScores[1] = points earned while playing Mode 1.
let modeScores = { 1: 0, 2: 0, 3: 0 };

// Track how many times the user restarted (R).
let restartCount = 0;

// Cached END GAME button geometry (recomputed each frame).
let endBtn = { x: 0, y: 0, w: 110, h: 36 };

// Cached start button geometry (recomputed each frame)
let startBtn = { x: 0, y: 0, w: 240, h: 78 };

// Mute toggle button (drawn under the power meter)
let muteBtn = { x: 0, y: 0, w: 110, h: 30 };

// Debug logging toggle 
const LOG_ACTIONS = false; // Set true while developing 

// Debounce collision logs so the console is informative, not unusable.
const collisionLogCooldown = new Map(); // key -> lastFrame

/* 
   Theme palette (Extension)
*/
const THEMES = [
  {
    name: "Classic",
    cloth: [0, 122, 0],
    cushion: [30, 80, 30],
    wood: [70, 40, 15],
    line: [245, 245, 245],
    ui: [255, 255, 255],
    bg: [10, 40, 20],
    starfield: false
  },
  {
  name: "Neon Space",
  // More vibrant “night” palette so the table pops against the background
  cloth: [22, 10, 70],
  cushion: [90, 25, 170],
  wood: [10, 10, 22],
  line: [200, 245, 255],
  ui: [225, 255, 255],
  bg: [4, 4, 20],
  starfield: true,
  // Starfield tuning
  starCount: 220,
  starAlpha: 190,
  starSpeed: 3.8
}
];

/* 
   Utility logging helper
*/
function logAction(msg, data = null) {
  if (!LOG_ACTIONS) return;
  if (data !== null) console.log(`[ACTION] ${msg}`, data);
  else console.log(`[ACTION] ${msg}`);
}

/* 
   p5.js setup & lifecycle
*/
function setup() {
  // Full-window canvas, but compute table to fit nicely.
  canvasW = windowWidth;
  canvasH = windowHeight;
  createCanvas(canvasW, canvasH);

  // UI extension: buttons for Mode 1/2/3
  createModeButtons();

  // Hide DOM UI until the user presses Start.
  // 
  if (uiBar) uiBar.hide();

  // Matter engine setup
  engine = Engine.create();
  world = engine.world;
  world.gravity.y = 0; // top-down snooker (no gravity)

  // Build table + initial mode
  buildTable();
  setMode(1);

  initPlanets();

  // Matter events: detect pocket entries via sensor collisions
  Events.on(engine, "collisionStart", onCollisionStart);

  logAction("Game initialised", { mode, theme: THEMES[themeIndex].name });
}


function createModeButtons() {
  // Buttons are an extension so users can switch modes without keyboard.
  //  keep them minimal so they don't cover the play area.
  if (uiBar) uiBar.remove();

  uiBar = createDiv();
  uiBar.style("position", "absolute");
  uiBar.style("display", "flex");
  uiBar.style("gap", "8px");
  uiBar.style("padding", "6px 8px");
  uiBar.style("border-radius", "10px");
  uiBar.style("background", "rgba(0,0,0,0.35)");
  uiBar.style("backdrop-filter", "blur(6px)");

  btnMode1 = createButton("Mode 1");
  btnMode2 = createButton("Mode 2");
  btnMode3 = createButton("Mode 3");

  // Shared styling helper
  [btnMode1, btnMode2, btnMode3].forEach(b => {
    b.parent(uiBar);
    b.style("font-family", "system-ui, -apple-system, Segoe UI, Roboto, Arial");
    b.style("font-size", "14px");
    b.style("padding", "6px 10px");
    b.style("border-radius", "10px");
    b.style("border", "1px solid rgba(255,255,255,0.25)");
    b.style("background", "rgba(0,0,0,0.35)");
    b.style("color", "white");
    b.style("cursor", "pointer");
  });

  // Click handlers
  btnMode1.mousePressed(() => { setMode(1); logAction("Mode button clicked -> 1"); });
  btnMode2.mousePressed(() => { setMode(2); logAction("Mode button clicked -> 2"); });
  btnMode3.mousePressed(() => { setMode(3); logAction("Mode button clicked -> 3"); });

  positionModeButtons();
}

function positionModeButtons() {
  //layout: place the mode buttons UNDER the table and CENTER them.
  // This keeps the top area clean for instructions, and avoids covering the cloth.
  // UI can be created before the table is built, so guard against null.
  if (!uiBar || !table) return;

  // Measure the DOM element width so can truly centre it.
  const barW = uiBar.elt ? uiBar.elt.getBoundingClientRect().width : 0;

  // Anchor below the table, but clamp to stay within the canvas.
  const margin = 12;
  const x = constrain(table.cx - barW / 2, margin, canvasW - barW - margin);
  const y = min(canvasH - 46, table.bottom + 14);

  uiBar.position(x, y);
}

function windowResized() {
  // Keep the game responsive.
  canvasW = windowWidth;
  canvasH = windowHeight;
  resizeCanvas(canvasW, canvasH);
  rebuildAll();
}

function draw() {
  // Start screen overlay 
  // While not started, don't advance physics or show any game UI.
  if (!gameStarted) {
    drawStartScreen();
    return;
  }

  // End-game summary state 
  // When ended,  freeze the simulation (no physics stepping, no cue updates).
  if (!gameEnded) {
    // Step physics first (consistent frame)
    Engine.update(engine, 1000 / 60);
  }

  // Draw background and table
  drawBackground();
  drawTable();

  // Update and draw entities
  updateBallTrails();
  drawBalls();

  // Visual feedback animations
  drawTrails();
  drawImpactRipples();
  drawPocketPulses();
  updateAndDrawPotParticles();

  // Cue rendering + interaction (only if cue ball exists and not in scratch lock)
  if (!gameEnded) updateCue();
  drawCue();

  // UI overlay: instructions, score, mode, theme, prompts
  drawUI();

  // Scratch popup: appears when the cue ball is potted.
  // Draw it above the UI so the message is impossible to miss.
  if (!gameEnded && scratchPopup.active) {
    drawScratchPopup();
  }

  // End-game popup: centred black rounded box with summary.
  if (gameEnded) {
    drawEndSummary();
  }
}

/* 
   Start screen (extension)
*/

function drawStartScreen() {
  // Simple, high-contrast start screen:
  //  solid black background
  // red button centered
  //  minimal instructions
  background(0);

  // Compute button rectangle
  startBtn.w = min(320, max(220, width * 0.28));
  startBtn.h = min(92,  max(66,  height * 0.10));
  startBtn.x = width / 2 - startBtn.w / 2;
  startBtn.y = height / 2 - startBtn.h / 2;

  // Hover feedback (slightly brighter red)
  const hovering = (
    mouseX >= startBtn.x && mouseX <= startBtn.x + startBtn.w &&
    mouseY >= startBtn.y && mouseY <= startBtn.y + startBtn.h
  );

  push();
  rectMode(CORNER);
  noStroke();
  if (hovering) fill(255, 40, 40);
  else fill(210, 0, 0);
  rect(startBtn.x, startBtn.y, startBtn.w, startBtn.h, 14);

  // Button label
  fill(255);
  textAlign(CENTER, CENTER);
  textStyle(BOLD);
  textSize(22);
  text("START GAME", width / 2, height / 2);

  // Small hint beneath
  textStyle(NORMAL);
  textSize(14);
  fill(220);
  text("Click to begin", width / 2, height / 2 + startBtn.h * 0.95);
  pop();
}

function startGame() {
  ensureAudioReady();
  playStartSfx();

  // Reveal the full snooker game.
  gameStarted = true;
  gameEnded = false;

  // Fresh run stats
  modesUsed = new Set([mode]);
  modeScores = { 1: 0, 2: 0, 3: 0 };
  restartCount = 0;

  if (uiBar) uiBar.show();
  positionModeButtons();
  logAction("Start button clicked -> game started");
}


/* 
   Sound effects (p5.sound)
    Uses simple synthesis (oscillator/noise) so there are NO external audio files.
   if p5.sound isn't available, everything becomes a no-op.
    Autoplay-safe: we only start audio after a user gesture (Start button / key press).
*/
function initAudio() {
  try {
    // If p5.sound isn't loaded, these constructors won't exist.
    if (typeof p5 === "undefined" || typeof p5.Oscillator === "undefined") return;

    // A short percussive "beep" for hits.
    sfxOsc = new p5.Oscillator("triangle");
    sfxEnv = new p5.Envelope();
    sfxEnv.setADSR(0.001, 0.06, 0.0, 0.08);
    sfxEnv.setRange(0.25, 0);

    // Scratch buzz oscillator
    sfxScratchOsc = new p5.Oscillator('sawtooth');
    sfxScratchEnv = new p5.Envelope();
    sfxScratchEnv.setADSR(0.001, 0.09, 0.0, 0.12);
    sfxScratchEnv.setRange(0.28, 0);

    // Neon cue 'zap' oscillator
    sfxNeonOsc = new p5.Oscillator('square');
    sfxNeonEnv = new p5.Envelope();
    sfxNeonEnv.setADSR(0.001, 0.05, 0.0, 0.08);
    sfxNeonEnv.setRange(0.26, 0);

    // A filtered noise burst for potting.
    sfxNoise = new p5.Noise("white");
    sfxFilter = new p5.LowPass();
    sfxNoise.disconnect();
    sfxNoise.connect(sfxFilter);
    sfxFilter.freq(900);
    sfxFilter.res(10);

    sfxOsc.start();
    sfxOsc.amp(0);
    sfxNoise.start();
    sfxNoise.amp(0);

    // Start extra oscillators
    if (sfxScratchOsc) { sfxScratchOsc.start(); sfxScratchOsc.amp(0); }
    if (sfxNeonOsc) { sfxNeonOsc.start(); sfxNeonOsc.amp(0); }

    audioReady = true;
  } catch (e) {
    // If anything fails, keep audio disabled but let the game run.
    audioReady = false;
  }
}

function ensureAudioReady() {
  if (!soundEnabled) return false;
  try {
    if (!audioReady) initAudio();

    // Browser policy: must be called in a user-gesture handler (mouse/key).
    if (typeof userStartAudio === "function") userStartAudio();
    return audioReady;
  } catch (e) {
    return false;
  }
}

function playHitSfx(intensity = 0.5, kind = "cue") {
  if (!ensureAudioReady()) return;
  try {
    intensity = constrain(intensity, 0, 1);

    // Map "kind" to a pitch band
    let base = 420;
    if (kind === "ball") base = 520;
    if (kind === "cushion") base = 320;

    const freq = base + intensity * 450;
    sfxOsc.freq(freq);

    // Trigger envelope
    sfxEnv.setRange(0.06 + intensity * 0.18, 0);
    sfxEnv.play(sfxOsc);
  } catch (e) {}
}

function playPotSfx(isCueBall = false) {
  if (!ensureAudioReady()) return;
  try {
    // A short "thump" noise burst.
    sfxFilter.freq(isCueBall ? 520 : 820);
    sfxNoise.amp(isCueBall ? 0.18 : 0.14, 0.001);
    sfxNoise.amp(0, 0.12);
  } catch (e) {}
}


function playStartSfx() {
  if (!ensureAudioReady()) return;
  try {
    // Two quick bright blips (start)
    sfxOsc.setType("sine");
    sfxOsc.freq(880);
    sfxEnv.setRange(0.22, 0);
    sfxEnv.play(sfxOsc);
    setTimeout(() => {
      if (!soundEnabled) return;
      sfxOsc.freq(1180);
      sfxEnv.setRange(0.18, 0);
      sfxEnv.play(sfxOsc);
    }, 80);
  } catch (e) {}
}

function playEndSfx() {
  if (!ensureAudioReady()) return;
  try {
    // Gentle descending tone (end)
    sfxOsc.setType("triangle");
    sfxOsc.freq(420);
    sfxEnv.setRange(0.18, 0);
    sfxEnv.play(sfxOsc);
    setTimeout(() => {
      if (!soundEnabled) return;
      sfxOsc.freq(260);
      sfxEnv.setRange(0.16, 0);
      sfxEnv.play(sfxOsc);
    }, 120);
  } catch (e) {}
}

function playScratchSfx() {
  if (!ensureAudioReady()) return;
  try {
    // Harsh buzz to signal SCRATCH!
    if (sfxScratchOsc && sfxScratchEnv) {
      sfxScratchOsc.freq(140);
      sfxScratchEnv.setRange(0.26, 0);
      sfxScratchEnv.play(sfxScratchOsc);
      setTimeout(() => {
        if (!soundEnabled) return;
        sfxScratchOsc.freq(90);
        sfxScratchEnv.setRange(0.22, 0);
        sfxScratchEnv.play(sfxScratchOsc);
      }, 110);
    }
  } catch (e) {}
}

function playCueStrikeSfx(power01 = 0.5) {
  if (!ensureAudioReady()) return;
  try {
    const p = constrain(power01, 0, 1);

    // Neon Space theme: "shooting" / sci‑fi zap
    if (THEMES[themeIndex] && THEMES[themeIndex].starfield && sfxNeonOsc && sfxNeonEnv) {
      sfxNeonOsc.freq(700 + p * 900);
      sfxNeonEnv.setRange(0.24, 0);
      sfxNeonEnv.play(sfxNeonOsc);

      // tiny pitch sweep
      setTimeout(() => {
        if (!soundEnabled) return;
        sfxNeonOsc.freq(900 + p * 1100);
        sfxNeonEnv.setRange(0.18, 0);
        sfxNeonEnv.play(sfxNeonOsc);
      }, 45);
      return;
    }

    // Classic theme: use the normal cue hit
    playHitSfx(p, "cue");
  } catch (e) {}
}

/* 
   Table geometry calculation (ratio + derived sizes)
*/
function buildTable() {
  // Table is centred. Choose a length that fits the canvas comfortably.
  // Reserve a little UI space so the right-side power meter and bottom buttons
  // don't overlap the play area.
  const margin = 80;
  const uiRight = 120;
  const uiBottom = 90;

  // Layout reserve: keep the table slightly LOWER so it is never
  // obstructed by the translucent instructions panel at the top.
  // drawUI() can grow dynamically (extra prompt lines), so we use a
  // conservative reserve that still keeps the 2:1 table ratio requirement.
  const uiTop = 170;

  const playW = max(320, canvasW - uiRight);
  // Play area excludes bottom UI and a top UI reserve.
  const playH = max(240, canvasH - uiBottom);

  const maxLengthByWidth = (playW - margin) * 0.95;          // horizontal constraint
  const maxLengthByHeight = (playH - margin) * 2.0;          // because length = 2*width
  const tableLength = max(520, min(maxLengthByWidth, maxLengthByHeight));
  const tableWidth = tableLength / 2;

  // Center the table in the remaining play space, but shifted downward by
  // uiTop so the instructions never cover the table surface.
  const centerX = playW / 2;
  const centerY = uiTop + max(0, (playH - uiTop) / 2);

  // Derived sizes from the brief
  const ballD = tableWidth / 36;          // ball diameter
  const pocketD = ballD * 1.5;            // pocket diameter

  // Baulk line is at 1/5 table length from the baulk end 
//use a proportional approach to match visuals.
// In the HORIZONTAL layout, the baulk end is on the LEFT side of the table.
const baulkX = centerX - tableLength * 0.25; // left-of-centre line
const dRadius = tableWidth * 0.18;           // visual D radius

table = {
  cx: centerX,
  cy: centerY,
  length: tableLength, // horizontal span (x)
  width: tableWidth,   // vertical span (y)
  ballD,
  pocketD,
  // Edges of cloth rectangle
  left: centerX - tableLength / 2,
  right: centerX + tableLength / 2,
  top: centerY - tableWidth / 2,
  bottom: centerY + tableWidth / 2,
  // D zone info
  baulkX,
  dRadius
};

  // Rebuild static physics objects (cushions/pockets)
  buildCushionsAndPockets();

  logAction("Table built", {
    length: round(tableLength),
    width: round(tableWidth),
    ballD: nf(ballD, 1, 2),
    pocketD: nf(pocketD, 1, 2)
  });
}

function rebuildAll() {
  // Clear everything and recreate
  World.clear(world, false);
  Engine.clear(engine);

  engine = Engine.create();
  world = engine.world;
  world.gravity.y = 0;

  cushions = [];
  pocketSensors = [];
  balls = [];
  trails.clear();
  cueBall = null;

  impactRipples = [];
  pocketPulses = [];
  potParticles = [];

  buildTable();
  setMode(mode);

  initPlanets();

  Events.on(engine, "collisionStart", onCollisionStart);
  logAction("Rebuilt all after resize");
}

/* 
   Static physics: cushions and pocket sensors
*/
function buildCushionsAndPockets() {
  // Clear previous statics (if any)
  cushions.length = 0;
  pocketSensors.length = 0;

  // Cushion thickness relative to ball size
  const t = table.ballD * 0.9;
  const pad = t * 0.4;

  // Cloth bounds
  const L = table.left, R = table.right, T = table.top, B = table.bottom;

  // Create cushions as static rectangles slightly outside the cloth.
  // Cushions must have different restitution from balls.
  const cushionOpts = {
    isStatic: true,
    restitution: 0.92,   // “livelier” bounce than balls
    friction: 0.2
  };

  // Top / Bottom
  // For a horizontal table, the cushion length must span the TABLE LENGTH (x-axis).
  // If use table.width here instead, there will be gaps where balls can escape.
  const cTop = Bodies.rectangle(table.cx, T - pad, table.length + t * 2, t, cushionOpts);
  cTop.label = "cushion_top";
  cushions.push(cTop);

  const cBottom = Bodies.rectangle(table.cx, B + pad, table.length + t * 2, t, cushionOpts);
  cBottom.label = "cushion_bottom";
  cushions.push(cBottom);

  // Left / Right
  // For a horizontal table, the cushion height must span the TABLE WIDTH (y-axis).
  const cLeft = Bodies.rectangle(L - pad, table.cy, t, table.width + t * 2, cushionOpts);
  cLeft.label = "cushion_left";
  cushions.push(cLeft);

  const cRight = Bodies.rectangle(R + pad, table.cy, t, table.width + t * 2, cushionOpts);
  cRight.label = "cushion_right";
  cushions.push(cRight);
  // Add cushions to world
  World.add(world, cushions);

  // Pocket sensors: 6 pockets (4 corners + 2 middles)
  // Sensors let us detect “potting” without physically blocking balls.
  const pr = table.pocketD / 2;
  const pocketOpts = { isStatic: true, isSensor: true };

  const pocketPositions = [
    { x: L, y: T },                 // top-left corner
    { x: R, y: T },                 // top-right corner
    { x: L, y: B },                 // bottom-left corner
    { x: R, y: B },                 // bottom-right corner
    { x: table.cx, y: T },          // top-middle
    { x: table.cx, y: B }           // bottom-middle
  ];

  pocketPositions.forEach((p, idx) => {
    const s = Bodies.circle(p.x, p.y, pr, pocketOpts);
    s.label = `pocket_${idx}`;
    pocketSensors.push(s);
  });

  World.add(world, pocketSensors);
}

/* 
   Ball entity wrapper 
*/
class BallEntity {
  constructor(x, y, diameter, col, label) {
    this.d = diameter;
    this.r = diameter / 2;
    this.col = col;          // [r,g,b]
    this.label = label;      // "red", "blue", "cue", etc.

    // Ball physics properties: restitution + friction + frictionAir (slows down)
    this.body = Bodies.circle(x, y, this.r, {
      restitution: 0.86,
      friction: 0.02,
      frictionAir: 0.03,
      density: 0.01
    });

    this.body.label = `ball_${label}`;
    this.isPotted = false;       // true while shrink/fade animation runs
    this.potT = 0;               // 0..1
    this.potFromPocket = -1;     // which pocket index, for visuals

    World.add(world, this.body);

    // Initialise trail store
    trails.set(this.body.id, []);
  }

  // Current position helper
  get pos() {
    return this.body.position;
  }

  // Current speed helper
  get speed() {
    const v = this.body.velocity;
    return sqrt(v.x * v.x + v.y * v.y);
  }

  // Trigger pot animation
  startPot(pocketIndex) {
    this.isPotted = true;
    this.potT = 0;
    this.potFromPocket = pocketIndex;
  }

  // Update pot animation and remove when done
  updatePot() {
    if (!this.isPotted) return false;

    this.potT += 0.08; // animation speed
    // While potted, “freeze” physics so it doesn’t collide weirdly
    Body.setVelocity(this.body, { x: 0, y: 0 });
    Body.setAngularVelocity(this.body, 0);

    if (this.potT >= 1) {
      // Fully remove from the world
      World.remove(world, this.body);
      trails.delete(this.body.id);
      return true; // tell caller to remove from array
    }
    return false;
  }

  // Draw the ball (with pot shrink/fade)
  draw() {
    const p = this.pos;

    // Pot animation: shrink + fade
    let scale = 1;
    let alpha = 255;
    if (this.isPotted) {
      scale = max(0, 1 - this.potT);
      alpha = 255 * (1 - this.potT);
    }

    push();
    noStroke();
    fill(this.col[0], this.col[1], this.col[2], alpha);
    ellipse(p.x, p.y, this.d * scale, this.d * scale);
    pop();
  }
}

/* 
   Modes: ball setup logic (Mode 1/2/3)
*/
function setMode(newMode) {
  mode = newMode;

  // Track which modes were used during this run (for end-game summary).
  // only start tracking once the game has started.
  if (gameStarted) modesUsed.add(mode);

  // Clear existing balls from world
  balls.forEach(b => World.remove(world, b.body));
  balls.length = 0;
  trails.clear();
  cueBall = null;

  // Reset score and messages only when starting fresh.. (keep score across modes unless restart.)
  gameMessage = "";
  canShoot = true;
  placingCueBall = false;
  powerCharge = 0;
  charging = false;

  // Build the chosen layout
  if (mode === 1) buildMode1();
  if (mode === 2) buildMode2();
  if (mode === 3) buildMode3();

  logAction(`Switched mode -> ${mode}`);
}

function buildMode1() {
  // Coloured balls on their approximate spots + full red triangle.
  addColouredBalls();
  addRedTriangle();

  // Cue ball must be inserted in D zone by human interaction (so DO NOT spawn it here).
  logAction("Mode 1 layout created (cue ball not placed yet)");
}
/*
  MODE 2 – Clustered Random Reds

  Coloured balls remain on the table,
  Reds are generated in clustered formations using:
    * nested loops
    * randomised offsets
  A hardening pass ensures exactly 15 reds are present
    while keeping them near cluster centres
   Cue ball is NOT spawned automatically
*/

function buildMode2() {
  addColouredBalls();

  const centers = addRedClusters(3, 5, 4);

  // guarantee 15 reds BUT keep them clustered 
  fillMissingRedsNearClusters(15, centers);

  logAction("Mode 2 layout created (clustered random reds; guaranteed 15; cue ball not placed yet)");
}

/*
  MODE 3 – Practice Mode

   Designed as a controlled training layout
   Reds are arranged in a fixed T-shaped formation
   Coloured balls remain present on the table
   Fewer reds are intentional to reduce cognitive load
   Black ball is repositioned near the red formation
    to encourage repeated practice shots
*/
function buildMode3() {
  addColouredBalls();

  const layoutInfo = addPracticeRedsT();

  // keep the “extras” near the T formation (practice feel)
  fillMissingRedsNearPoint(12, layoutInfo.cx, layoutInfo.barY);

  moveBlackNearMode3(layoutInfo);

  logAction("Mode 3 layout created (practice T reds; guaranteed minimum; black moved; cue ball not placed yet)");
}



/* 
   Ball placement helpers
*/
function addColouredBalls() {
  // Spots are approximated proportionally for a good visual snooker layout.
  // Screen coordinates (horizontal table): LEFT is “baulk end”, RIGHT is “black end”.
  const L = table.left, R = table.right, T = table.top, B = table.bottom;
  const cx = table.cx;

  // Approximate spots (horizontal table):
// - Blue at centre
// - Pink toward the black end (right)
// - Black near the right end cushion
// - Baulk line is on the left side; brown sits on it; yellow/green are on it vertically.
const blue = { x: table.cx, y: table.cy };
const pink = { x: table.cx + table.length * 0.20, y: table.cy };
const black = { x: R - table.length * 0.12, y: table.cy };

const baulkLineX = table.baulkX;
const brown = { x: baulkLineX, y: table.cy };
const yellow = { x: baulkLineX, y: table.cy + table.dRadius };
const green  = { x: baulkLineX, y: table.cy - table.dRadius };

  const d = table.ballD;

  balls.push(new BallEntity(yellow.x, yellow.y, d, [240, 200, 0], "yellow"));
  balls.push(new BallEntity(green.x, green.y, d, [0, 170, 50], "green"));
  balls.push(new BallEntity(brown.x, brown.y, d, [120, 60, 25], "brown"));
  balls.push(new BallEntity(blue.x, blue.y, d, [30, 80, 220], "blue"));
  balls.push(new BallEntity(pink.x, pink.y, d, [255, 120, 170], "pink"));
  balls.push(new BallEntity(black.x, black.y, d, [10, 10, 10], "black"));
}

function addRedTriangle() {
  // Reds arranged in a triangle near the pink spot.
  // Horizontal table: triangle points toward the black end (right side).
  const d = table.ballD;
  const gap = d * 1.05;

  const pinkX = table.cx + table.length * 0.20;
  const startX = pinkX + d * 1.8; // triangle starts slightly to the RIGHT of the pink spot
  const startY = table.cy;

  // 5 rows gives 15 reds
  let count = 0;
  for (let row = 0; row < 5; row++) {
    for (let col = 0; col <= row; col++) {
      // Build triangle pointing right:
      // row controls x (further to the right as row increases),
      // col controls y (stacking vertically around centre).
      const x = startX + row * gap;
      const y = startY + (col - row / 2) * gap;
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${count}`));
      count++;
    }
  }
}

/*
  Creates a deterministic T-shaped red ball formation
  for practice mode.

  Layout characteristics:
  . Fixed positions (no randomness)
  . Positioned on the right half of the table
  . Intersection point acts as the visual anchor
  . Uses overlap and boundary checks for robustness

  Returns layout metadata used to reposition
  the black ball relative to the red formation.
*/

function addPracticeRedsT() {
  const d = table.ballD;
  const gap = d * 1.08;

  // Pink spot (keep pink ball where it already is)
  const pinkX = table.cx + table.length * 0.20;
  const pinkY = table.cy;

  // Put the RED T slightly to the RIGHT of the pink ball
  // so the pink is nearby but NOT part of the T.
  const cx = pinkX + gap * 1.4;     // T center X (red intersection)
  const topY = pinkY - gap * 2.0;   // T bar Y (higher than pink line)

  let placed = 0;

  //  TOP BAR: 7 reds (3 left, center, 3 right) 
  const halfBar = 3;
  for (let i = -halfBar; i <= halfBar; i++) {
    const x = cx + i * gap;
    const y = topY;

    if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.6)) {
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${placed++}`));
    }
  }

  //  5 reds DOWN from the center (do NOT duplicate intersection) 
  const stemLen = 5;
  for (let j = 1; j <= stemLen; j++) {
    const x = cx;
    const y = topY + j * gap;

    if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.6)) {
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${placed++}`));
    }
  }

  // Return info for black positioning
  return {
    cx,
    cy: topY,
    gap,
    rightEndX: cx + halfBar * gap,
    barY: topY
  };
}
function countReds() {
  // Reds are labeled like "red_0", "red_1"
  let n = 0;
  for (const b of balls) {
    if (typeof b.label === "string" && b.label.startsWith("red_")) n++;
  }
  return n;
}
/*
  Safety helper for Mode 3.

  If resizing or edge cases prevent all intended
  reds from being placed, this function adds
  additional reds near the T formation anchor.

  This maintains the practice-layout intent
  without introducing random scatter.
*/

function fillMissingRedsTo(targetCount, bias = "right") {
  // Ensures exactly targetCount reds by adding extra reds safely.
  // bias = "right" keeps reds away from the D-zone so cue-ball placement stays clear.
  const d = table.ballD;

  let attempts = 0;
  const maxAttempts = 2000; // high enough to be reliable, still fast

  while (countReds() < targetCount && attempts < maxAttempts) {
    attempts++;

    let x;
    if (bias === "right") {
      x = random(table.cx, table.right - d * 3);
    } else {
      x = random(table.left + d * 3, table.right - d * 3);
    }

    const y = random(table.top + d * 3, table.bottom - d * 3);

    // slightly stricter spacing to prevent “almost touching” placements
    if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.70)) {
      const id = countReds(); // next red index
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${id}`));
    }
  }
}
function fillMissingRedsNearPoint(targetCount, anchorX, anchorY) {
  const d = table.ballD;
  const gap = d * 1.08;

  let attempts = 0;
  const maxAttempts = 2000;

  while (countReds() < targetCount && attempts < maxAttempts) {
    attempts++;

    const x = anchorX + random(-gap * 2.0, gap * 2.8);
    const y = anchorY + random(-gap * 2.2, gap * 2.2);

    if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.70)) {
      const id = countReds();
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${id}`));
    }
  }
}
/*
  Ensures Mode 2 always contains the correct number of reds.

  Any missing reds (due to overlap rejection or resizing)
  are placed near existing cluster centres rather than
  randomly across the table.

  This preserves the visual identity of “clustered reds”
  while guaranteeing a full set for marking reliability.
*/

function fillMissingRedsNearClusters(targetCount, centers) {
  const d = table.ballD;
  const gap = d * 1.08;

  let attempts = 0;
  const maxAttempts = 2500;

  while (countReds() < targetCount && attempts < maxAttempts) {
    attempts++;

    // pick a random cluster center and jitter around it
    const c = centers && centers.length ? random(centers) : { x: table.cx, y: table.cy };

    const x = c.x + random(-gap * 2.2, gap * 2.2);
    const y = c.y + random(-gap * 2.2, gap * 2.2);

    if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.70)) {
      const id = countReds();
      balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${id}`));
    }
  }
}
/*
  Generates clustered red ball formations for Mode 2.

  Each cluster:
  . has a randomly chosen centre on the right half of the table
   spawns reds in a small grid around that centre
   uses nested loops + randomness (assignment requirement)

  Returns:
  . an array of cluster centre positions, which allows
    later logic to add additional reds near clusters
    without breaking the “clustered” requirement.
*/

function addRedClusters(clusterCount, gridW, gridH) {
  const d = table.ballD;
  const gap = d * 1.08;

  let nextId = countReds();
  const MAX_REDS = 15;

  const centers = [];

  for (let c = 0; c < clusterCount && countReds() < MAX_REDS; c++) {
    const cx = random(table.cx - table.length * 0.05, table.right - d * 3);
    const cy = random(table.top + table.width * 0.15, table.bottom - table.width * 0.15);

    centers.push({ x: cx, y: cy });

    for (let i = 0; i < gridW && countReds() < MAX_REDS; i++) {
      for (let j = 0; j < gridH && countReds() < MAX_REDS; j++) {
        const x = cx + (i - gridW / 2) * gap + random(-d * 0.2, d * 0.2);
        const y = cy + (j - gridH / 2) * gap + random(-d * 0.2, d * 0.2);

        if (isInsideCloth(x, y) && !overlapsAnyBall(x, y, d * 0.55)) {
          balls.push(new BallEntity(x, y, d, [200, 0, 0], `red_${nextId++}`));
        }
      }
    }
  }

  return centers;
}

function moveBlackNearMode3(layoutInfo) {
  
  if (!layoutInfo) return;

  // Find the black ball entity
  const blackBall = balls.find(b => b.label === "black");
  if (!blackBall) return;

  const d = table.ballD;

  // Place black slightly to the right of the last red on the arm
  const targetX = layoutInfo.rightEndX + layoutInfo.gap * 1.2;
  //const targetY = layoutInfo.cy;
  const targetY = layoutInfo.barY; // match the bar height


  // Clamp to stay inside cloth safely
  const x = constrain(targetX, table.left + d * 2, table.right - d * 2);
  const y = constrain(targetY, table.top + d * 2, table.bottom - d * 2);

  // Move the Matter body cleanly (and stop any motion)
  Body.setPosition(blackBall.body, { x, y });
  Body.setVelocity(blackBall.body, { x: 0, y: 0 });
  Body.setAngularVelocity(blackBall.body, 0);

  logAction("Mode 3: black ball moved near red formation", { x: round(x), y: round(y) });
}

/* 
   Cue ball placement (D zone enforcement)
*/
function beginCueBallPlacement() {
  if (cueBall && !cueBall.isPotted) {
    // If cue ball exists, don't allow re-placement unless it was potted (scratch).
    logAction("Cue ball already present; placement ignored");
    return;
  }
  placingCueBall = true;
  gameMessage = "Click inside the D to place the cue ball.";
  logAction("Entered cue ball placement mode");
}

function tryPlaceCueBall(mx, my) {
  // Only allow placement if in placement mode
  if (!placingCueBall) return;

  // Enforce D zone: inside semicircle above baulk line. On screen, baulk end is bottom.
  // D is centered on the baulk line, but the playable D is “above” the baulk line towards the centre.
  // Enforce D zone (horizontal table):
// D is centered on the baulk line at (baulkX, table.cy).
// The playable D is the right half of the circle (toward the centre of the table).
const dx = mx - table.baulkX;
const dy = my - table.cy;

const insideCircle = (dx * dx + dy * dy) <= (table.dRadius * table.dRadius);
const correctSide = mx >= table.baulkX - 1; // allow on/just right of line for practicality
const insideCloth = isInsideCloth(mx, my);

  if (insideCircle && correctSide && insideCloth) {
    // Create cue ball entity
    cueBall = new BallEntity(mx, my, table.ballD, [245, 245, 245], "cue");
    balls.push(cueBall);

    placingCueBall = false;
    gameMessage = "";
    logAction("Cue ball placed in D zone", { x: round(mx), y: round(my) });
  } else {
    logAction("Cue ball placement rejected (outside D)", { x: round(mx), y: round(my) });
    gameMessage = "Invalid position. Place the cue ball inside the D.";
  }
}

/* 
   Cue mechanics (mouse aim + SPACE charge/release)
 */
function updateCue() {
  if (!cueBall || cueBall.isPotted) return;

  // Mouse controls cue direction.
  // Cue points from cue ball to mouse, but cue stick is drawn behind the cue ball.
  const p = cueBall.pos;
  cueAngle = atan2(mouseY - p.y, mouseX - p.x);

  // Fine aim with left/right arrows
  if (keyIsDown(LEFT_ARROW)) cueAngle -= 0.02;
  if (keyIsDown(RIGHT_ARROW)) cueAngle += 0.02;

  // Only allow shots if the cue ball is near-rest (prevents spam)
  const nearRest = cueBall.speed < 0.12;

  // Charging logic (SPACE)
  if (charging && nearRest && canShoot) {
    powerCharge = min(1, powerCharge + 0.02);
  }

  // Visual: if not charging, slowly decay power
  if (!charging) {
    powerCharge = max(0, powerCharge - 0.03);
  }
}

function strikeCueBall() {
  if (!cueBall || cueBall.isPotted) return;

  if (!canShoot) {
    logAction("Shot blocked (scratch prompt active)");
    return;
  }

  // Prevent striking while balls are still moving significantly
  const anyMoving = balls.some(b => !b.isPotted && b.speed > 0.25);
  if (anyMoving) {
    logAction("Shot blocked (balls still moving)");
    return;
  }

  // Ensure cue ball is actually placed
  if (!cueBall) return;

  // Convert power charge into an impulse force
  const p = cueBall.pos;
  const dir = { x: cos(cueAngle), y: sin(cueAngle) };

  // Force magnitude tuned for feel (scaled by ball size)
  const mag = lerp(0.006, 0.03, powerCharge) * (table.ballD / 10);

  // Apply force opposite the cue direction.. Actually in direction from cue to mouse (dir).
  Body.applyForce(cueBall.body, p, { x: dir.x * mag, y: dir.y * mag });

  // Impact animation at cue ball
  impactRipples.push({ x: p.x, y: p.y, t: 0 });

  logAction("Cue strike: cue ball impulse applied", { power: nf(powerCharge, 1, 2), mag: nf(mag, 1, 4) });
  playCueStrikeSfx(powerCharge);

  // Reset charge
  powerCharge = 0;
}

/* 
   Collision handling: pocket sensors + scoring
*/
function onCollisionStart(evt) {
  const pairs = evt.pairs;
  for (const pair of pairs) {
    const a = pair.bodyA;
    const b = pair.bodyB;

    
    const pocket = a.isSensor ? a : (b.isSensor ? b : null);
    const other = pocket === a ? b : (pocket === b ? a : null);

    // Log other collision types (ball-ball / ball-cushion) with debouncing
    logNonSensorCollisions(a, b);

    if (!pocket || !other) continue;

    if (pocket.label && pocket.label.startsWith("pocket_") && other.label && other.label.startsWith("ball_")) {
      const pocketIndex = int(pocket.label.split("_")[1]);

      // Find the BallEntity wrapper
      const ballEnt = balls.find(be => be.body === other);
      if (!ballEnt) continue;

      // If already potted, ignore duplicate events
      if (ballEnt.isPotted) continue;

      // Start pocket animation visuals
      pocketPulses.push({ pocketIndex, t: 0 });

      // Start pot animation for the ball
      ballEnt.startPot(pocketIndex);

      if (ballEnt.label === 'cue') playScratchSfx();
      else playPotSfx(false);

      // Extension 2: pot particles in Neon theme
      if (THEMES[themeIndex].starfield) spawnPotParticles(pocketIndex);

      // Score handling
      if (ballEnt.label === "cue") {
        // Scratch: score reset + prompt to restart
        score = 0;
        // Reset per-mode scoring too (keeps end-summary consistent with total).
        modeScores = { 1: 0, 2: 0, 3: 0 };
        canShoot = false;
        // Requested UI change: show this message in a centred black rounded popup
        // instead of inside the instructions panel.
        gameMessage = "";
        scratchPopup.active = true;
        scratchPopup.title = "SCRATCH!";
        scratchPopup.message = "Cue ball potted!\nScore reset to 0.\nPress R to restart.";
        logAction("SCRATCH: cue ball potted -> score reset and restart prompted");
      } else {
        score += 5;

        // Track score earned in the current mode (requested for end summary).
        if (modeScores[mode] === undefined) modeScores[mode] = 0;
        modeScores[mode] += 5;

        logAction("Ball potted -> +5 points", { label: ballEnt.label, score, mode });
      }
    }
  }
}


function logNonSensorCollisions(a, b) {
  // Log meaningful impacts:
  // . ball-ball collisions
  // . ball-cushion collisions
  //  debounce per pair so we don't spam the console every frame.
  if (!a || !b) return;
  if (a.isSensor || b.isSensor) return;

  const la = a.label || "";
  const lb = b.label || "";

  const isBallA = la.startsWith("ball_");
  const isBallB = lb.startsWith("ball_");
  const isCushA = la.startsWith("cushion_");
  const isCushB = lb.startsWith("cushion_");

  // Only log collisions involving at least one ball
  if (!(isBallA || isBallB)) return;

  // Build a stable pair key
  const key = [a.id, b.id].sort((x, y) => x - y).join("_");
  const last = collisionLogCooldown.get(key) ?? -9999;

  // Debounce: log at most once per ~10 frames per pair
  if (frameCount - last < 10) return;

  // Estimate impact “strength” using relative speed
  const va = a.velocity || { x: 0, y: 0 };
  const vb = b.velocity || { x: 0, y: 0 };
  const rel = { x: va.x - vb.x, y: va.y - vb.y };
  const relSpd = Math.sqrt(rel.x * rel.x + rel.y * rel.y);

  // Only log meaningful impacts
  if (relSpd < 1.2) return;

  collisionLogCooldown.set(key, frameCount);

  // Sound: play a light tick for significant impacts
  const intensity = constrain(map(relSpd, 1.2, 8.0, 0.1, 1.0), 0.1, 1.0);
  if (isBallA && isBallB) playHitSfx(intensity, 'ball');
  else if ((isBallA && isCushB) || (isBallB && isCushA)) playHitSfx(intensity, 'cushion');

  if (isBallA && isBallB) {
    logAction("Ball-ball collision", { a: la, b: lb, relSpeed: nf(relSpd, 1, 2) });
  } else if ((isBallA && isCushB) || (isBallB && isCushA)) {
    const ballLabel = isBallA ? la : lb;
    const cushLabel = isCushA ? la : lb;
    logAction("Ball-cushion bounce", { ball: ballLabel, cushion: cushLabel, relSpeed: nf(relSpd, 1, 2) });
  }
}

/* 
   Update loops for balls + pot animation cleanup
*/
function drawBalls() {
  // Update pot animations and remove fully potted balls from the array.
  for (let i = balls.length - 1; i >= 0; i--) {
    const b = balls[i];

    // If potted and finished, remove from list
    if (b.updatePot()) {
      balls.splice(i, 1);
      logAction("Ball removed after pot animation", { removed: b.label });
      continue;
    }

    // Draw ball
    b.draw();
  }
}

/* 
   Trail effect 
*/
function updateBallTrails() {
  // Add trail points only for moving balls
  for (const b of balls) {
    if (b.isPotted) continue;

    const spd = b.speed;
    const arr = trails.get(b.body.id) || [];

    // Only create trail if ball is meaningfully moving
    if (spd > 0.18) {
      arr.push({ x: b.pos.x, y: b.pos.y, life: 1.0 });
      // Keep trail length bounded for performance
      while (arr.length > 18) arr.shift();
    }

    // Fade existing trail points
    for (const p of arr) p.life *= 0.88;

    // Remove dead points
    const filtered = arr.filter(p => p.life > 0.05);
    trails.set(b.body.id, filtered);
  }
}

function drawTrails() {
  push();
  noFill();

  // Trails are faint and fade; draw per ball
  for (const b of balls) {
    const arr = trails.get(b.body.id);
    if (!arr || arr.length < 2) continue;

    for (let i = 0; i < arr.length - 1; i++) {
      const p1 = arr[i];
      const p2 = arr[i + 1];
      const a = 180 * p2.life;

      stroke(b.col[0], b.col[1], b.col[2], a);
      strokeWeight(2);
      line(p1.x, p1.y, p2.x, p2.y);
    }
  }

  pop();
}

/* 
   Cue impact ripple 
*/
function drawImpactRipples() {
  for (let i = impactRipples.length - 1; i >= 0; i--) {
    const r = impactRipples[i];
    r.t += 0.09;
    const alpha = 255 * (1 - r.t);

    push();
    noFill();
    stroke(255, alpha);
    strokeWeight(2);

    const radius = lerp(table.ballD * 0.3, table.ballD * 2.2, r.t);
    ellipse(r.x, r.y, radius, radius);

    pop();

    if (r.t >= 1) impactRipples.splice(i, 1);
  }
}

/* 
   Pocket pulse + pocket entry animation 
*/
function drawPocketPulses() {
  // Update and draw pocket pulses
  for (let i = pocketPulses.length - 1; i >= 0; i--) {
    const pp = pocketPulses[i];
    pp.t += 0.10;

    const pocket = pocketSensors[pp.pocketIndex];
    const p = pocket.position;

    const pulse = sin(pp.t * PI) * 0.38; // 0..0.25
    const base = table.pocketD;
    const d = base * (1 - pulse);

    push();
    noStroke();
    fill(0, 0, 0, 210);
    ellipse(p.x, p.y, d, d);
    pop();

    if (pp.t >= 1) pocketPulses.splice(i, 1);
  }
}

/* 
   Extension: Aim guide (ghost line)
*/
let showAimGuide = false;

function drawAimGuide() {
  if (!showAimGuide) return;
  if (!cueBall || cueBall.isPotted) return;

  // Simple ray-like guide: sample along direction until near a cushion edge or a ball.
  const start = cueBall.pos;
  const dir = { x: cos(cueAngle), y: sin(cueAngle) };

  // A longer guide is helpful when the cue ball has moved away from the baulk area.
  const maxSteps = 180;
  const step = table.ballD * 0.35;

  let x = start.x;
  let y = start.y;

  push();
  stroke(THEMES[themeIndex].line[0], THEMES[themeIndex].line[1], THEMES[themeIndex].line[2], 120);
  strokeWeight(2);

  for (let i = 0; i < maxSteps; i++) {
    const nx = x + dir.x * step;
    const ny = y + dir.y * step;

    // Stop if outside cloth bounds.
    // NOTE: intentionally use the *raw* cloth edges here (no extra margin),
    // so the guide still shows even when the cue ball is close to a cushion.
    if (nx < table.left || nx > table.right || ny < table.top || ny > table.bottom) break;

    // Stop if near another ball (first collision preview)
    const hit = balls.some(b => b !== cueBall && !b.isPotted && dist(nx, ny, b.pos.x, b.pos.y) < table.ballD * 0.6);
    line(x, y, nx, ny);
    x = nx;
    y = ny;

    if (hit) break;
  }

  pop();
}

/* 
   Extension : Neon theme pot particles + starfield
*/
function initPlanets() {
  // Create a few large, softly glowing “planets” that drift slowly.
  // This makes the night theme feel more alive (requested).
  planets = [];
  if (!THEMES[themeIndex].starfield) return;

  const count = 4;
  for (let i = 0; i < count; i++) {
    planets.push({
      x: random(0, width),
      y: random(0, height),
      r: random(min(width, height) * 0.06, min(width, height) * 0.14),
      vx: random(0.08, 0.22),
      vy: random(-0.08, 0.08),
      alpha: random(35, 70)
    });
  }
  logAction("Planets initialised (Neon Space theme)", { count: planets.length });
}

function drawBackground() {
  const th = THEMES[themeIndex];

  background(th.bg[0], th.bg[1], th.bg[2]);

  if (th.starfield) {
  // Draw drifting planets 
  drawPlanets(th);

  // Extension Theme polish: brighter + more obvious starfield with parallax drift.
  // Uses theme parameters when present, otherwise falls back to sensible defaults.
  const starCount = th.starCount ?? 180;
  const starAlpha = th.starAlpha ?? 150;
  const starSpeed = th.starSpeed ?? 3.2;

  push();
  noStroke();

  for (let i = 0; i < starCount; i++) {
    // Two-layer parallax: small stars + a few larger “near” stars
    const layer = (i % 6 === 0) ? 1 : 0;
    const spd = layer ? starSpeed * 1.9 : starSpeed;

    const sx = (i * 131 + frameCount * spd) % width;
    const sy = (i * 71  + frameCount * (spd * 0.55)) % height;

    const s = layer ? 2.6 + (i % 3) : 1.2 + (i % 2);
    const a = layer ? starAlpha : starAlpha * 0.65;

    fill(255, 255, 255, a);
    ellipse(sx, sy, s, s);

    // Occasional faint streak for “motion”
    if (layer && (i % 18 === 0)) {
      stroke(255, 255, 255, a * 0.35);
      strokeWeight(1);
      line(sx - 12, sy, sx + 18, sy + 6);
      noStroke();
    }
  }
  pop();
  }
}
function drawPlanets(th) {
  // Update planet positions (wrap around screen) and render soft glows.
  if (!planets || planets.length === 0) return;

  push();
  noStroke();

  for (const pl of planets) {
    pl.x += pl.vx;
    pl.y += pl.vy;

    // Wrap around for infinite drift
    if (pl.x - pl.r > width) pl.x = -pl.r;
    if (pl.x + pl.r < 0) pl.x = width + pl.r;
    if (pl.y - pl.r > height) pl.y = -pl.r;
    if (pl.y + pl.r < 0) pl.y = height + pl.r;

    // Soft layered circles to fake a glow.
    // make planets more OBVIOUS in the Neon Space theme, so we use
    // a stronger, higher-contrast yellow + a brighter core.
    fill(255, 245, 0, pl.alpha * 0.72);
    ellipse(pl.x, pl.y, pl.r * 2.2, pl.r * 2.2);

    fill(255, 210, 40, pl.alpha * 0.65);
    ellipse(pl.x + pl.r * 0.15, pl.y - pl.r * 0.10, pl.r * 1.6, pl.r * 1.6);

    fill(255, 255, 255, pl.alpha * 0.55);
    ellipse(pl.x + pl.r * 0.25, pl.y - pl.r * 0.20, pl.r * 0.9, pl.r * 0.9);
  }

  pop();
}


function spawnPotParticles(pocketIndex) {
  const p = pocketSensors[pocketIndex].position;
  for (let i = 0; i < 22; i++) {
    potParticles.push({
      x: p.x,
      y: p.y,
      vx: random(-2, 2),
      vy: random(-2, 2),
      life: 1.0,
      size: random(2, 5)
    });
  }
  logAction("Neon pot particles spawned", { pocketIndex });
}

function updateAndDrawPotParticles() {
  if (!THEMES[themeIndex].starfield) return;

  for (let i = potParticles.length - 1; i >= 0; i--) {
    const pt = potParticles[i];
    pt.life *= 0.90;
    pt.x += pt.vx;
    pt.y += pt.vy;
    pt.vx *= 0.92;
    pt.vy *= 0.92;

    push();
    noStroke();
    fill(200, 255, 250, 200 * pt.life);
    ellipse(pt.x, pt.y, pt.size, pt.size);
    pop();

    if (pt.life < 0.05) potParticles.splice(i, 1);
  }
}

/* 
   Drawing: table, lines, pockets, cushions
*/
function drawTable() {
  const th = THEMES[themeIndex];

  // Outer “wood frame”
const framePad = table.ballD * 2.1;
push();
rectMode(CENTER);
noStroke();
fill(th.wood[0], th.wood[1], th.wood[2]);
rect(table.cx, table.cy, table.length + framePad * 2, table.width + framePad * 2, 18);

// Cloth (horizontal table: length is x-span, width is y-span)
fill(th.cloth[0], th.cloth[1], th.cloth[2]);
rect(table.cx, table.cy, table.length, table.width, 14);

// Markings: baulk line and D arc
stroke(th.line[0], th.line[1], th.line[2]);
strokeWeight(2);
noFill();

// Baulk line (vertical line at the baulk end side)
line(table.baulkX, table.top, table.baulkX, table.bottom);

// D arc (semi-circle inside the table, opening toward the centre/right)
arc(table.baulkX, table.cy, table.dRadius * 2, table.dRadius * 2, -HALF_PI, HALF_PI);

// Label the D area 
noStroke();
fill(th.line[0], th.line[1], th.line[2], 220);
textSize(18);
textAlign(CENTER, CENTER);
// Place label slightly inside the D
text("D", table.baulkX + table.dRadius * 0.55, table.cy);

// Center line (subtle, horizontal midline)
stroke(th.line[0], th.line[1], th.line[2], 90);
strokeWeight(2);
line(table.left, table.cy, table.right, table.cy);

pop();

  // Draw pockets as dark circles (visual; sensors exist separately)
  drawPocketsVisual();

  // Extension: aim guide (visual overlay) — draw above table, below cue
  drawAimGuide();
}

function drawPocketsVisual() {
  const d = table.pocketD;

  push();
  noStroke();
  // night-theme problem: pockets were hard to see against the darker
  // Neon Space cloth, so render them as a BRIGHT PURPLE with a subtle pulse.
  // (In Classic theme keep them near-black for realism.)
  const th = THEMES[themeIndex];
  if (th.starfield) {
    // Pulse between near-black and bright purple so the hole edge is obvious.
    const pulse = 0.5 + 0.5 * sin(frameCount * 0.12);
    const r = lerp(20, 205, pulse);
    const g = lerp(20, 40, pulse);
    const b = lerp(20, 255, pulse);
    fill(r, g, b, 235);
  } else {
    fill(0, 0, 0, 220);
  }
  for (const p of pocketSensors) {
    ellipse(p.position.x, p.position.y, d, d);
  }
  pop();
}

/* 
   Drawing: cue (mouse aim + charged power)
*/
function drawCue() {
  if (!cueBall || cueBall.isPotted) return;

  // Don’t draw cue during cue-ball placement mode (keeps UX clear)
  if (placingCueBall) return;

  const p = cueBall.pos;
  const dir = { x: cos(cueAngle), y: sin(cueAngle) };

  // Cue stick is drawn “behind” the cue ball (opposite direction to shot)
  const backDir = { x: -dir.x, y: -dir.y };

  const baseLen = table.ballD * 10;
  const pullBack = lerp(table.ballD * 1.2, table.ballD * 3.5, powerCharge);

  const x1 = p.x + backDir.x * (table.ballD * 1.2 + pullBack);
  const y1 = p.y + backDir.y * (table.ballD * 1.2 + pullBack);

  const x2 = x1 + backDir.x * baseLen;
  const y2 = y1 + backDir.y * baseLen;

  push();
  stroke(200, 160, 90);
  strokeWeight(6);
  line(x1, y1, x2, y2);

  // Cue tip
  stroke(240);
  strokeWeight(3);
  line(x1, y1, x1 + backDir.x * 10, y1 + backDir.y * 10);

  pop();
}

/* 
   UI / scoreboard / instructions
*/
function drawUI() {
  const th = THEMES[themeIndex];

  push();

  // Translucent instruction panel 
  // Make it AUTO-SIZE so it always encapsulates all lines (no text spilling out).
  const panelX = 14;
  const panelY = 12;
  const pad = 10;
  const r = 12;

  textSize(16);
  textAlign(LEFT, TOP);

  const uiLines = [];
  uiLines.push(`Mode: ${mode}    Theme: ${THEMES[themeIndex].name}    Score: ${score}`);
  uiLines.push(`Keys: 1/2/3 = modes | C = place cue ball | SPACE hold+release = shoot | G = aim guide | T = theme | R = restart`);

  if (placingCueBall) uiLines.push(`PLACEMENT: Click inside the D to place the cue ball.`);
  if (gameMessage) uiLines.push(gameMessage);

  // Measure panel size from text.
  let maxTextW = 0;
  for (const ln of uiLines) maxTextW = max(maxTextW, textWidth(ln));
  const lineH = 20;
  const panelW = constrain(maxTextW + pad * 2, 420, max(420, canvasW - 170));
  const panelH = pad * 1.2 + uiLines.length * lineH + pad * 0.8;

  // Cache for DOM button positioning.
  uiPanelRect.x = panelX;
  uiPanelRect.y = panelY;
  uiPanelRect.w = panelW;
  uiPanelRect.h = panelH;

  noStroke();
  fill(0, 0, 0, 120);
  rect(panelX, panelY, panelW, panelH, r);

  // UI text on top of the panel
  fill(th.ui[0], th.ui[1], th.ui[2]);
  for (let i = 0; i < uiLines.length; i++) {
    text(uiLines[i], panelX + pad, panelY + pad + i * lineH);
  }

  // Ensure the mode buttons stay below the (dynamic) panel.
  positionModeButtons();

  // END GAME button 
  // A small red button in the corner. When clicked, it shows a centred
  // summary popup with score, modes played, and restarts.
  endBtn.w = 110;
  endBtn.h = 36;
  endBtn.x = canvasW - endBtn.w - 14;
  endBtn.y = 14;

  const endHover = (
    mouseX >= endBtn.x && mouseX <= endBtn.x + endBtn.w &&
    mouseY >= endBtn.y && mouseY <= endBtn.y + endBtn.h
  );

  noStroke();
  if (endHover) fill(255, 45, 45);
  else fill(210, 0, 0);
  rect(endBtn.x, endBtn.y, endBtn.w, endBtn.h, 12);

  fill(255);
  textSize(14);
  textStyle(BOLD);
  textAlign(CENTER, CENTER);
  text("END GAME", endBtn.x + endBtn.w / 2, endBtn.y + endBtn.h / 2);
  textStyle(NORMAL);

  // Power meter 
  // Draw a compact vertical meter so it doesn't steal table space.
  const meterBoxW = 54;
  const meterBoxH = 220;
  const meterX = canvasW - meterBoxW - 14;
  // Move the meter down slightly so it doesn't overlap the END GAME button.
  const meterY = panelY + endBtn.h + 12;

  // meter background panel
  noStroke();
  fill(0, 0, 0, 120);
  rect(meterX, meterY, meterBoxW, meterBoxH, 14);

  // label
  fill(th.ui[0], th.ui[1], th.ui[2]);
  textSize(12);
  textAlign(CENTER, TOP);
  text("POWER", meterX + meterBoxW / 2, meterY + 10);

  // bar
  const barW = 16;
  const barH = meterBoxH - 52;
  const barX = meterX + meterBoxW / 2 - barW / 2;
  const barY = meterY + 32;

  // background bar
  fill(255, 255, 255, 35);
  rect(barX, barY, barW, barH, 10);

  // fill from bottom
  const filledH = barH * constrain(powerCharge, 0, 1);
  fill(th.ui[0], th.ui[1], th.ui[2], 220);
  rect(barX, barY + (barH - filledH), barW, filledH, 10);


// Mute button (below power meter) - theme-aware styling
muteBtn.w = 110;
muteBtn.h = 30;
muteBtn.x = width - muteBtn.w - 20;
muteBtn.y = height - muteBtn.h - 20;


const muteHover = (
  mouseX >= muteBtn.x && mouseX <= muteBtn.x + muteBtn.w &&
  mouseY >= muteBtn.y && mouseY <= muteBtn.y + muteBtn.h
);

// Neon theme gets a subtle glow
if (th.starfield) {
  drawingContext.save();
  drawingContext.shadowBlur = muteHover ? 18 : 10;
  drawingContext.shadowColor = `rgba(${th.ui[0]},${th.ui[1]},${th.ui[2]},0.65)`;
}

stroke(th.ui[0], th.ui[1], th.ui[2], 180);
strokeWeight(th.starfield ? 1.6 : 1.0);
if (soundEnabled) {
  fill(th.ui[0], th.ui[1], th.ui[2], muteHover ? 190 : 150);
} else {
  // muted: darker panel
  fill(0, 0, 0, muteHover ? 200 : 160);
}
rect(muteBtn.x, muteBtn.y, muteBtn.w, muteBtn.h, 10);

noStroke();
fill(soundEnabled ? 0 : th.ui[0], soundEnabled ? 0 : th.ui[1], soundEnabled ? 0 : th.ui[2], 230);
textSize(12);
textAlign(CENTER, CENTER);
text(soundEnabled ? "SOUND ON" : "MUTED", muteBtn.x + muteBtn.w / 2, muteBtn.y + muteBtn.h / 2);

if (th.starfield) drawingContext.restore();


  // highlight active mode button 
  // This makes it obvious which mode you're currently in.
  try {
    if (btnMode1 && btnMode2 && btnMode3) {
      const active = "rgba(255,255,255,0.22)";
      const inactive = "rgba(0,0,0,0.35)";
      btnMode1.style("background", mode === 1 ? active : inactive);
      btnMode2.style("background", mode === 2 ? active : inactive);
      btnMode3.style("background", mode === 3 ? active : inactive);
    }
  } catch (e) {
    // If DOM isn't available, ignore.
  }

  pop();
}

/* 
   Input handling (mouse + keyboard)
*/
function mousePressed() {
  // Start screen: clicking the button begins the game.
  if (!gameStarted) {
    const inside = (
      mouseX >= startBtn.x && mouseX <= startBtn.x + startBtn.w &&
      mouseY >= startBtn.y && mouseY <= startBtn.y + startBtn.h
    );
    if (inside) startGame();
    return;
  }


// Unlock audio on first user interaction (autoplay policy)
ensureAudioReady();

// Mute button click (below power meter)
if (
  mouseX >= muteBtn.x && mouseX <= muteBtn.x + muteBtn.w &&
  mouseY >= muteBtn.y && mouseY <= muteBtn.y + muteBtn.h
) {
  soundEnabled = !soundEnabled;
  logAction(`Sound toggled via button -> ${soundEnabled ? 'ON' : 'OFF'}`);
  return;
}

  // If the game has ended, ignore other clicks (keeps the summary stable).
  if (gameEnded) return;

  // If scratch popup is showing, ignore clicks (user must restart).
  if (scratchPopup.active) return;

  // END GAME button click (requested)
  const clickedEnd = (
    mouseX >= endBtn.x && mouseX <= endBtn.x + endBtn.w &&
    mouseY >= endBtn.y && mouseY <= endBtn.y + endBtn.h
  );
  if (clickedEnd) {
    endGame();
    return;
  }

  // In-game click: cue ball placement (only works when placingCueBall is true)
  tryPlaceCueBall(mouseX, mouseY);
}

function keyPressed() {
  // Toggle sound effects
  if (key === 'm' || key === 'M') {
    soundEnabled = !soundEnabled;
    logAction(`Sound toggled -> ${soundEnabled ? 'ON' : 'OFF'}`);
    return;
  }

  // Ignore gameplay keys until the user has started the game.
  if (!gameStarted) return;

  // When the end-game summary is showing, freeze gameplay input.
  if (gameEnded) return;

  // When the scratch popup is showing, only allow restart (R).
  // This prevents mode/theme toggles while the user is being prompted.
  if (scratchPopup.active && !(key === "r" || key === "R")) return;

  // Mode switches
  if (key === "1") setMode(1);
  if (key === "2") setMode(2);
  if (key === "3") setMode(3);

  // Cue ball placement
  if (key === "c" || key === "C") beginCueBallPlacement();

  // Aim guide toggle (Extension 1)
  if (key === "g" || key === "G") {
    showAimGuide = !showAimGuide;
    logAction(`Aim guide toggled -> ${showAimGuide}`);
  }

  // Theme toggle (Extension 2)
  if (key === "t" || key === "T") {
    themeIndex = (themeIndex + 1) % THEMES.length;
    logAction(`Theme changed -> ${THEMES[themeIndex].name}`);
    initPlanets();
  }

  // Restart
  if (key === "r" || key === "R") {
    restartGame();
  }

  // Shot charge (SPACE)
  if (keyCode === 32) { // SPACE
    charging = true;
    logAction("Shot charge started (SPACE down)");
  }
}

function keyReleased() {
  // Release shot (SPACE up)
  if (keyCode === 32) {
    charging = false;
    logAction("Shot charge released (SPACE up)");
    strikeCueBall();
  }
}

/* 
   Restart logic
*/
function restartGame() {
  // Full reset: score resets, mode rebuilds, cue ball removed.
  score = 0;
  modeScores = { 1: 0, 2: 0, 3: 0 };
  restartCount++;
  canShoot = true;
  gameMessage = "";
  // Hide any active scratch modal.
  scratchPopup.active = false;
  scratchPopup.title = "";
  scratchPopup.message = "";
  placingCueBall = false;

  setMode(mode);

  logAction("Game restarted", { mode, score, restartCount });
}

/* 
   End game 
*/

function endGame() {
  playEndSfx();
  // Freeze the game and show the summary popup.
  gameEnded = true;
  charging = false;
  canShoot = false;
  placingCueBall = false;

  // Hide mode buttons so the summary popup is the focus.
  if (uiBar) uiBar.hide();

  logAction("End Game pressed", {
    totalScore: score,
    modeScores,
    modesUsed: Array.from(modesUsed).sort(),
    restartCount
  });
}

/* 
   Scratch popup 
   =
   When the cue ball is potted we:
   - reset score to 0
   - lock shooting
   - show this centred modal popup
   The user dismisses it by pressing R (restart).
*/
function drawScratchPopup() {
  push();

  // Dim the background to focus attention on the popup
  noStroke();
  fill(0, 0, 0, 160);
  rect(0, 0, width, height);

  // Popup dimensions
  const boxW = min(520, width * 0.78);
  const boxH = 200;
  const x = width / 2 - boxW / 2;
  const y = height / 2 - boxH / 2;

  // Rounded black panel
  fill(0, 0, 0, 230);
  rect(x, y, boxW, boxH, 22);

  // Title
  fill(255);
  textAlign(CENTER, TOP);
  textStyle(BOLD);
  textSize(26);
  text(scratchPopup.title || "SCRATCH!", x + boxW / 2, y + 18);

  // Body message
  textStyle(NORMAL);
  textSize(16);
  textLeading(22);
  text(
    scratchPopup.message || "Cue ball potted!\nScore reset to 0.\nPress R to restart.",
    x + boxW / 2,
    y + 62
  );

  pop();
}

function drawEndSummary() {
  // Dim the background slightly (focus attention on modal)
  push();
  noStroke();
  fill(0, 0, 0, 160);
  rect(0, 0, width, height);

  // Popup box
  const boxW = min(560, width * 0.78);
  const boxH = 260;
  const x = width / 2 - boxW / 2;
  const y = height / 2 - boxH / 2;

  fill(0, 0, 0, 230);
  rect(x, y, boxW, boxH, 22);

  // Text content
  fill(255);
  textAlign(CENTER, TOP);
  textStyle(BOLD);
  textSize(24);
  text("GAME SUMMARY", x + boxW / 2, y + 18);
  textStyle(NORMAL);
  textSize(16);

  // Build summary lines
  const used = Array.from(modesUsed).sort((a, b) => a - b);
  const usedStr = used.length ? used.join(", ") : "(none)";

  const lines = [];
  lines.push(`Total score: ${score}`);
  lines.push(`Score by mode: 1 → ${modeScores[1] || 0}, 2 → ${modeScores[2] || 0}, 3 → ${modeScores[3] || 0}`);
  lines.push(`Modes played: ${usedStr}`);
  lines.push(`Restarts: ${restartCount}`);

  const startY = y + 70;
  const lh = 28;
  for (let i = 0; i < lines.length; i++) {
    text(lines[i], x + boxW / 2, startY + i * lh);
  }

  // Small hint
  textSize(13);
  fill(220);
  text("(Refresh the page to start a new session)", x + boxW / 2, y + boxH - 40);

  pop();
}

/* 
   Geometry helpers
*/
function isInsideCloth(x, y) {
  // Keep a small margin so balls don’t spawn inside cushions
  const m = table.ballD * 1.2;
  return (x > table.left + m && x < table.right - m && y > table.top + m && y < table.bottom - m);
}

function overlapsAnyBall(x, y, minDist) {
  // Check if (x,y) would overlap with any existing ball
  for (const b of balls) {
    if (dist(x, y, b.pos.x, b.pos.y) < minDist + table.ballD * 0.45) return true;
  }
  return false;
}
