# How to make the long films

Each problem page has a film of the problem, and one of its solution or of its partial solution. The five-minute films are drawn live in the browser from `assets/long/<id>-problem.js`, `<id>-partial.js` and `<id>-solution.js`. As soon as such a file exists the page shows it in place of the old MP4. **`opac-001-problem.js` and `opac-001-solution.js` are the approved models. Watch them and read them first; match their pace, look and depth.**

## Who makes which

| Session | Problems | Films |
|---|---|---|
| Claude (chat) | OPAC-002 to OPAC-038 | 57 |
| Claude (chat) | Simon’s Six, SS-01 to SS-06 (all open: a problem film each) | 6 |
| Claude Duet | Stanley-01 to Stanley-25, Other-01 to Other-19 | 75 |

Order inside each share: solved or disproved first, then partly solved, then the rest. A film is needed for every kind listed in the `videos` of the problem in `assets/problems.js` (`problem`, and `partial` or `solution`). What is still to do: compare with `ls assets/long`.

Touch only your own films and their check files. Do not edit the shared files (`assets/long/kit.js`, `kit.css`, `assets/films/kit.js`, `workspace.js`, the tools) or anything of the other session. If the kit lacks something, draw it inside your film. If the kit has a bug, tell Simon.

## What a film must contain

- **4:30 to 5:45 long**, 14 to 18 scenes, 5 to 7 named chapters.
- **Problem film:** where the question comes from in mathematics and who worked on it, with years; every object built up from nothing on one small example; the exact question in notation; why it is hard or what the obvious idea misses; who posed it and when; a last scene that sums it up and says where it stands today.
- **Solution film:** the answer and who found it, when; the key idea worked through step by step on a small, real example; how it becomes a proof for every case; what is checked, refereed or not; what is still open.
- **Partial film:** what exactly is solved, each part with who and when and a worked picture of the idea; then exactly what is left, and why the method stops there.
- Real notation (KaTeX between `$…$`), and every symbol explained in words, with an arrow, when it first appears.
- Text stands inside the picture next to what it explains. Never a caption along the bottom. Notes come and go, and move, as the picture changes. Use arrows (`to`), `g.glow`, `g.halo` and `g.span` to point.
- Plain words and short sentences. The viewer is clever but new to the topic. No jargon without a picture. No hype.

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

The picture is **640 × 430** units. A scene is drawn afresh for every moment `s`, so it must depend on `s` alone. `poster` is the second shown before Play is pressed.

- `on(s, a, b)`: fades in at `a` and out at `b` (leave out `b` to stay). `go(s, a, b)`: 0 to 1 from `a` to `b`, for movement; `mix(x, y, k)` lies between.
- `g.say(k, x, y, 'words with $x^2$ and **bold**', {w, size, tone, to, bend})`: a note centred on (x, y). `w` widest (default 250), `size` default 18.5 and never under 16.5. `tone`: `''` white box, `'gold'` key point or question, `'green'` result or formula, `'blue'` definition or aside, `'red'` obstacle, `'bare'` no box, `'big'` heading. `to: [x, y]` draws an arrow to that point.
- `g.stack(s, [[from, 'words', {tone, size, until}], …], {x, top, w, gap})`: notes one under another that never overlap; when the column is full the oldest leave. The easiest way to fill the right-hand column (`x` 526, `top` 20, `w` 206 are the defaults).
- `g.glow(k, x, y, w, h, s)` pulsing frame, `g.halo(k, x, y, r, s)` pulsing ring, `g.span(k, [x, y], [x, y])` measuring bracket, `years(g, k, ['1919', …], lit)` timeline.
- Drawing: `g.box`, `g.disc`, `g.line`, `g.grow`, `g.area`, `g.arrow`, `g.hop`, `g.text`, `g.fade(k, () => …)`, and everything in `K` from `assets/films/kit.js`. The short film `assets/films/<id>.js` often has a picture worth building on.

Practice that worked:

- One idea per scene, 14 to 28 seconds. A new note every 2.5 to 4 seconds, longer after a long note or a formula. Leave at least 2 seconds after the last note.
- Picture on the left (x under 395), notes on the right (centre x about 515, `w` about 220), or a heading at y 40 with the picture under it. Three lines of note are about 88 units high.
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
