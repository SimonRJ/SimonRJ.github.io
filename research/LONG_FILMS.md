# How to make the long films

Each problem page has a film of the problem, and one of its solution or of its partial solution. The five-minute films are drawn live in the browser from `assets/long/<id>-problem.js`, `<id>-partial.js` and `<id>-solution.js`. As soon as such a file exists the page shows it in place of the old MP4. **`other-20-problem.js`, `other-20-partial.js` and `ss-01-problem.js` are the approved models since 31 December 2026. Watch them and read them first; match their pace, look and depth.**

## Who makes which

| Session | Problems | Films |
|---|---|---|
| Claude (chat) | OPAC-001 to OPAC-038 | 62 |
| Claude (chat) | Simon’s Six, SS-01 to SS-06 (all open: a problem film each) | 6 |
| Claude Duet | Stanley-01 to Stanley-25, Other-01 to Other-19 | 81 |

Order inside each share: solved or disproved first, then partly solved, then the rest. A film is needed for every kind listed in the `videos` of the problem in `assets/problems.js` (`problem`, and `partial` or `solution`). What is still to do: compare with `ls assets/long`.

Touch only your own films and their check files. Do not edit the shared files (`assets/long/kit.js`, `kit.css`, `assets/films/kit.js`, `workspace.js`, the tools) or anything of the other session. If the kit lacks something, draw it inside your film. If the kit has a bug, tell Simon.

## What a film must contain

- **4:30 to 5:45 long**, 14 to 18 scenes, 5 to 7 named chapters. A solution with much more to cover may run longer if Simon agrees: add it with its longest time to `LONGER` in `research/tools/check_long.py` (so far `other-20-partial`, 7:54).
- **Problem film:** where the question comes from in mathematics and who worked on it, with years; every object built up from nothing on one small example; the exact question in notation; why it is hard or what the obvious idea misses; who posed it and when; a last scene that sums it up and says where it stands today.
- **Solution film:** the answer and who found it, when; the key idea worked through step by step on a small, real example; how it becomes a proof for every case; what is checked, refereed or not; what is still open.
- **Partial film:** what exactly is solved, each part with who and when and a worked picture of the idea; then exactly what is left, and why the method stops there.
- Real notation (KaTeX between `$…$`), and every symbol explained in words, with an arrow, when it first appears.
- Text stands inside the picture next to what it explains. Never a caption along the bottom. Notes come and go, and move, as the picture changes. Use arrows (`to`), brackets (`g.span`) and the colour of the thing itself to point.
- Plain words and short sentences. The viewer is clever but new to the topic. No jargon without a picture. No hype.

## The look since 31 December 2026: the dark stage

Simon saw the two new films of Other-20 and made them the standard for every video: “Same style, same colours, same everything.” All long films are being rebuilt in this look, Simon’s Six first. A film without `night: true` is in the old look and still has to be redone.

- **`night: true` and the whole stage.** The picture fills all of the 640 × 430 units. Never an animation on the left with boxes of text on the right.
- **Short notes without boxes**, set in the picture beside the thing they are about: a formula or one short sentence, with a curved arrow (`to`, `bend`) where it helps. They float in and leave when the picture moves on. Put a heading of one line at the top or the bottom.
- **More mathematics.** Every object gets its symbol in KaTeX, in the same colour as in the picture.
- **One set of colours, from `K.night`:** `UP` green for plus, `LOW` amber for minus, `NIL` blue for zero, `SUN` for what matters now, `HOT` for danger or a second line, `VIO` and `SKY` for more things to tell apart, `INK`, `SOFT` and `DIM` for text and thin lines.
- **Depth and light.** Glowing dots (`orb`), glowing lines that draw themselves (`beam`), coins that turn (`coin`), blocks, sheets and tables lying in space (`blocks`, `sheet`, `lying`), pictures made of single dots (`pic`, `put`, `signPic`). A slow turn of the camera keeps a picture in space alive.
- **No rings, no marbles** (Simon, 1 January 2027: “It’s distracting”). No `g.halo` or `g.glow`, no dot that runs round and round, nothing that jumps from one thing to the next just to keep the picture busy. To show which thing a note means, give that thing another colour, raise it, or draw an arrow from the note. No balls or marbles as counters either: use blocks, tiles, coins or bars. The dots of a network (`orb`) are fine.
- **Never show a limit as reached.** A curve that comes close stays short of the line.
- Notes are made with `K.night.T(g, s, from, until, x, y, words, {size, w, tone, to, bend})`, and `K.night.film([...])` round the scenes lets each one fade out.

The rules below still hold.

## Real things in 3D: part of the standard since 1 January 2027

Simon saw the turned queens on the wooden board in `ss-06-problem.js` and wrote: “Make this the new standard. Use 3d realistic where it makes sense if it visually enhances the understanding of the problem or solution for the viewer.”

- **Use it when the thing could be real and its solidity says something:** pieces on a board, a number built from bricks, heights to compare, things in layers, a clock, coins. Counting, stacking, hiding, turning and fitting together all gain from it.
- **Don't use it when it hides the point.** Formulas, graphs of a function, networks with many dots, tables with thousands of entries and pictures too small to see a shape stay flat or glowing. If a solid thing covers something that the viewer must see, turn the camera, make it glass, or draw it flat.
- **The tools are in `K.real`** in `assets/long/kit.js`; don't draw your own. One lamp at the upper left lights everything, so all shadows fall to the right.
  - `see(x, y, h, o)`: a point in space; `o = {cx, cy, turn, tilt, U, V, E}` with `V = U` and `E` the distance of the camera. It gives `[x, y, nearness, size factor]`.
  - `turned(name, outline, {teeth, size})`: a piece turned on a lathe; it has `draw`, `shadow` and `mirror`. Ready made: `counter`, a coin. The queen is in `ss-06-problem.js`.
  - `board` (chessboard), `slab` (table with a wooden frame), `square` and `plank` (wood on a patch).
  - `bricks(g, o, list)` with `[x, y, w, d, from height, to height, colour, strength]`, and `rows(partition, x, y, colour)` for the shape of a partition.
  - `clock(g, o, x, y, R, hours, hand, {lit})`, `clockAt`, `flat` (words lying on a surface), `ring`.
  - `towers(g, o, heights, {c, water, nums, hz})`: a landscape of brick towers with clear water up to any level; `towerAt` gives the top of a tower for an arrow. Look from high up (`tilt` about 1) when numbers must be read.
  - `paper(g, o, angle, rows, columns, {lines})`: a Miura sheet that really folds, its tiles stay stiff. `creased(g, o, numbers, {tile, next, slant, nums})`: the flat sheet with its mountain and valley creases, and a tile that turns over. See `other-01-problem.js`.
  - `terms(g, o, look)`: the terms m^a n^b of a polynomial as blocks on a wooden board; `termAt` finds one of them. See `other-02-problem.js`.
  - `cube.draw(g, x, y, edge, colour, strength, {words, roll})`: one solid block seen from the front, for rows, piles and numbered pieces; `cube.step(edge)` is the height of one layer. See `other-04-problem.js`.
- The colours stay those of `K.night`. Notes, arrows and `beam` go on top as before.
- Turn the camera slowly. Keep a frame under about 30 ms: many small things are drawn once and kept (`pic`).

## The standard since 1 January 2027: no gaps, no stories, flat where flat is clearer

Simon: “Not EVERYTHING has to be in 3d. Only where it makes it far better to visually understand it. If a 2d animation far exceeds a 3d visual then use that. The viewer will be able to follow along with the problems and solution and maths completely without any large conceptual gaps from one part to the next. Don't use anecdotes though, only the real maths.”

1. **Every step follows from the one before.** Read the film's notes in order, as a viewer who sees the topic for the first time. For each scene ask: which question does it answer, and has the film already raised it? Is every word, letter and colour on the screen explained by now? Could the viewer say *why* the conclusion holds, not only that it does? If not, a step is missing: add it, on the running example, with its real numbers.
2. **One running example from start to finish** where possible. When the example changes, say so and say why.
3. **Say where we are.** A proof with several steps names them at the start and shows at each step which one it is and what it will be used for.
4. **Only the real mathematics.** No stories, no everyday comparisons in place of a definition (no rain for random points, no flood for level sets, no fence, price or mountain for an integrand). Name the real object and write its formula. A name and a year for a theorem or a question are fine; biography and uses elsewhere are not.
5. **Flat or solid?** Graphs, points in a plane, arrows that add up, tables, networks, partitions as diagrams and anything whose lengths are to be compared are flat. Solid is for things whose height or depth carries the meaning: a height function on a grid, a surface over a region, layers. Ask of every solid picture: would the flat one be read faster? Then draw it flat.
6. A film that needs more time for a missing step gets it: put its longest time into `LONGER` in `check_long.py`.

## The standard since 24 December 2026: show it happening

Simon compared the films and found most of them far below OPAC-001: a simple picture on the left, boxes of text on the right, scene after scene. He was right. **Every film is being rebuilt.**

1. **The mathematics happens on the screen.** Squares fly off, strips creep along an edge, loads tip a balance, dots fall into place, a limit slides. Before you write a scene, finish this sentence: “The viewer sees … turn into …”. If you can't, the scene is a slide.
2. **No scene of text alone.** History, “why is it hard” and “how sure is this” need a picture that moves as well.
3. **Every scene looks different** from the one before: a new stage, a new way of moving, sometimes the camera. Never the same layout twice in a row, and don't end every film with the same checklist.
4. **Point, but quietly.** An arrow from a note to its object, a bracket, or the object in the colour of the note. Never a pulsing frame or ring.
5. **Notation where it belongs**: a formula next to the part of the picture it describes, its symbols explained by arrows, its numbers changing with the picture.
6. The drawing itself moves at least half of the time.

`python3 research/tools/review_long.py <film> --scenes` measures this. Its pass line is the level of OPAC-001. `publish_long.sh` refuses films that fail. Passing is not the aim, only the floor: watch the film.

## Truth

- The facts come from the problem's record in `assets/problems.js` (`statement`, `history`, `cite`, `explain`, `publication`), `problems/partial-results.json`, its explained paper in `read/`, and the original sources. Look up anything else on the web and check it against a primary source. If a date or a claim can't be confirmed, leave it out.
- Say so when a result is a preprint, only announced, not refereed or not confirmed. An open problem never gets a solution. Don't make a sketch look like a proof.
- Pictures show true examples. Compute the data in the film, or paste it and check it. Never fake a pattern.
- Explain papers in your own words. Don't copy their sentences or their figures. Don't show logos, portraits or known characters.
- Every film returns `logic: {…}` with the data and rules it draws. `research/tools/long_checks/<id>.js` works them out again independently, from the definitions, not by calling the film's own functions. See `opac-001.js` there.

## The code

```js
longFilms.add('stanley-01-problem', K => {
const {span, sum, C, go, mix, on, spot, centred, shape, card, chip, boxes, graph, bars, years, HUES} = K;
return {name: 'Short title: the problem', poster: 131, logic: {…}, scenes: [
  [14, 'Chapter name', (g, s) => { … }],   // seconds, chapter, picture at s seconds into the scene
]};
});
```

The picture is **640 × 430** units. A scene is drawn afresh for every moment `s`, so it must depend on `s` alone. `poster` is the second shown before Play is pressed. `night: true` in the returned object gives a dark stage with light notes without boxes; see `other-20-problem.js`.

- `on(s, a, b)`: fades in at `a` and out at `b` (leave out `b` to stay). `go(s, a, b)`: 0 to 1 from `a` to `b`, for movement; `mix(x, y, k)` lies between.
- `g.say(k, x, y, 'words with $x^2$ and **bold**', {w, size, tone, to, bend})`: a note centred on (x, y). `w` widest (default 250), `size` default 18.5 and never under 16.5. `tone`: `''` white box, `'gold'` key point or question, `'green'` result or formula, `'blue'` definition or aside, `'red'` obstacle, `'bare'` no box, `'big'` heading. `to: [x, y]` draws an arrow to that point.
- `g.stack(…)` puts notes one under another in a side column. **Do not build scenes on it.** It made the films look like slides; see the new standard below.
- `g.view(zoom, x, y, () => {…})` is a camera: fly into a detail and back out. `g.dim(k, [x, y, w, h])` is a spotlight. `over: true` on a note lets it lie on top of the picture.
- `g.glow` and `g.halo` (pulsing frame and ring) belong to the old look only. `g.span(k, [x, y], [x, y])` measuring bracket, `years(g, k, ['1919', …], lit)` timeline.
- Drawing: `g.box`, `g.disc`, `g.line`, `g.grow`, `g.area`, `g.arrow`, `g.hop`, `g.text`, `g.fade(k, () => …)`, and everything in `K` from `assets/films/kit.js`. The short film `assets/films/<id>.js` often has a picture worth building on.

Practice that worked:

- One idea per scene, 14 to 28 seconds. A new note every 2.5 to 4 seconds, longer after a long note or a formula. Leave at least 2 seconds after the last note.
- Use the whole picture. Put each note next to the thing it talks about, with an arrow to it, and let it go when the picture moves on.
- An arrow ends at the edge of its target, not inside another note, because notes lie on top of the drawing.
- Don't start a line of text with `$x$` followed at once by letters or a quote mark; it can break there.

## Check, look, publish

```sh
node research/tools/check_long_maths.js stanley-01
python3 research/tools/check_long.py stanley-01-problem stanley-01-solution --sheet /tmp/sheets
```

The second command plays the film and reports notes that overlap, cover a drawing or leave the picture, and mathematics that doesn't typeset. It must say `ok`. **Then open every contact sheet and look at it**: crowded or empty scenes, lines through dots, arrows that point at nothing, wrong colours. Fix and repeat. It needs Playwright with Chromium, and Pillow.

```sh
bash research/tools/publish_long.sh stanley-01
```

This runs the checks again, commits, puts your films on top of whatever the other session has pushed, rebuilds the pages and pushes. Use it for every problem as soon as it is finished; don't push another way, don't force-push, and don't save up many problems. Then open the live page and see that both films play.

## The films of one minute on the overview page

Since 1 January 2027 all 89 films in `assets/films` last about a minute (50 to 70 s) and use the dark stage. They show the problem and then the solution, or what is known and what is left to do. Details belong in the long films.

```js
films.short('opac-002', ({span, C, go}) => {
  return {name: 'Title', facts: {…}, scenes: [
    [9, 'p', ['Heading with $x^2$', [4, 'A note that comes after 4 s', 'gold']], (g, s) => { … }],
  ]};
});
```

- Parts: `p` problem, `s` solution, `k` what is known, `l` what is left (partly solved), `o` still open, `d` proof proposed, `a` announced. `check_films.js` compares them with the status in `problems/register.csv`.
- The heading stands at the top, at most about 54 letters. The notes stand at the bottom, one line each: `[from, words, tone, until]`.
- `assets/films/stage.js` fits the picture into the room between them, so a picture may use any coordinates. A fourth entry after the picture, `{full: true}`, gives the whole stage of 640 × 430 units (used for the 3D queens in SS-06).
- Every number in a picture stands in `facts`, and `check_film_maths.py` or `check_play.py` works it out again.

```sh
python3 research/tools/check_short.py opac-002 --sheet /tmp/sheet.png     # plays it in a browser; then look at the sheet
node research/tools/check_films.js opac-002
python3 research/tools/check_film_maths.py opac-002
python3 research/tools/stamp_films.py                                      # after every change
```
