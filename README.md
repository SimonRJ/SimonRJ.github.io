# Combinatorics Library · OPAC and Stanley problems

[Overview](https://simonrj.github.io/) · [Catalogue](https://simonrj.github.io/problems/) · [Lean projects](https://simonrj.github.io/lean/) · [Guide](https://simonrj.github.io/#guide)

GitHub Pages serves the root of main. The generated HTML and JavaScript are committed alongside their sources. To test the media locally, serve the repository over HTTP. The site uses local fonts and media.

## Research programme

There are 38 OPAC problems, 25 questions from Richard Stanley’s list, and a growing set of other problems (Other-01 and Other-02 about Miura-ori flip graphs, each with a Lean 4 check, and Other-03, Sam Hopkins’s open question on how negative or how zero a row of the character table of Sₙ can be, and Other-04, Proposition 2 of the OPAC-038 preprint stated as a conjecture, which would give rows about 63% negative; every Lean project now lives in [SimonRJ/lean-proofs](https://github.com/SimonRJ/lean-proofs), one folder per problem). Each problem page shows its full statement, a one-minute video, who posed and solved it, the Lean proof and solution paper where they exist, and how to cite it. Every paper link goes to the paper’s own host: arXiv, Zenodo, a journal or the author’s page.

The [research folders](research/README.md) give every problem its own working folder: `research/opac/opac-001/` to `opac-038/` and `research/stanley/stanley-01/` to `stanley-25/`. Each folder has a status card, plus a `project/` folder once work exists.

* [OPAC-038](https://simonrj.github.io/#opac-038) links the [archived paper on Zenodo](https://doi.org/10.5281/zenodo.25224583), the [slides](research/opac/opac-038/project/explainer/slides.pdf), the narrated lecture and Theorem A in Lean 4. The lecture discusses later work beyond the 15 December archive.
* [Stanley-22](https://simonrj.github.io/#stanley-22) links the solution papers by Prajapati and by Matherne and Morales, an [illustrated note](research/stanley/stanley-22/project/paper/main.pdf) and a Lean formalisation of their examples.
* [Stanley-20](https://simonrj.github.io/#stanley-20) links a [Lean formalisation](research/stanley/stanley-20/project) of John Stembridge’s ten-element counterexample to the Neggers–Stanley conjecture. Petter Brändén found the first counterexamples.
* [Stanley-05](https://simonrj.github.io/#stanley-05) links a [Lean formalisation](research/stanley/stanley-05/project) of Doolittle and Goeckner’s complex Ω₃, which is 2-fold acyclic but has no partition into rank-two Boolean intervals.

## Front page and Lean viewer

The overview, catalogue and individual records use shared navigation. The guide at /#guide retains the annotated proof demo and tours. Indexing follows /problems/<slug>.html, with legacy hash links and citation links preserved. All authors appear in the same catalogue. Recent review dates describe editorial activity rather than publication dates.

[lean/](https://simonrj.github.io/lean/) shows every Lean project being typed out step by step in a code window, with a plain-words explanation of each step, Lean’s goals where they were recorded, a zip of each project and instructions to check it. Each Lean tile on a problem page opens `lean/#<id>`, with the GitHub source as a second link.

* The list of projects is `research/tools/lean_projects.json`. Every project of ours lives in a folder of [SimonRJ/lean-proofs](https://github.com/SimonRJ/lean-proofs). To add one (for example a new `other-03` folder there), add an entry with `repo` SimonRJ/lean-proofs, `clone` lean-proofs, its `folder`, its Lean `root` inside the clone, main file (`headline`), axiom-check file (`check`) and status (`full`, `conditional`, `progress` or `external`), clone lean-proofs (and any external repository) into one folder and run `python3 research/tools/build_lean_viewer.py <that folder>`. It copies the `.lean` files exactly into `lean/src/<id>/`, writes `lean/zips/<id>-<commit>.zip`, `assets/lean/catalog.js` and `assets/lean/projects/<id>.json`. Then point the problem’s `lean` entry in materials.json at `lean/#<id>` and rerun build_site.py. Projects inside this repository (`local`) are read in place.
* The plain-words tour of each project’s main theorem and the glossary of Lean words and symbols are in `assets/lean/guide.js`. Every other step is explained automatically from what kind of Lean command it is and the author’s own doc comment.
* Lean’s goals are shown only where they were recorded from a real run of Lean: Stanley-22 so far. `research/tools/lean-goals/Goals.lean` prints them for a built project (`LEAN_PATH=.lake/build/lib/lean lean --run Goals.lean File.lean > raw.jsonl`) and `filter_goals.py` keeps one entry per visible tactic, stored in `assets/lean/goals/<id>.json`.

## Read a real paper (prototype)

[read/stanley-20.html](https://simonrj.github.io/read/stanley-20.html) is an interactive reading copy of Petter Brändén’s four-page paper *Counterexamples to the Neggers–Stanley conjecture* (2004). Hovering or tapping a sentence, formula, theorem or proof draws a box round it, and a side panel (a bottom sheet on phones) explains it in plain words for a reader of about 16, with the symbols, why the step is there, and an interactive picture where one helps. Tapping again zooms out to the paragraph, proof or section around it.

* The page is plain HTML: each region is an element with `data-r="id"`. The explanations, glossary and roadmap are in `assets/papers/stanley-20.js`; numbers computed for the pictures are in `assets/papers/stanley-20-data.js`. The engine is `assets/reader.js` with `assets/reader.css`, so another paper needs only its own HTML page and data file. The two Miura-ori readers, [read/other-01.html](https://simonrj.github.io/read/other-01.html) and [read/other-02.html](https://simonrj.github.io/read/other-02.html), share their pictures in `assets/papers/miura-viz.js` and `assets/papers/miura-data.js` (exact counts computed for this site).
* The sentences are restated, not copied, because the paper’s text is under the publisher’s copyright. Formulas, numbers, labels and references follow the paper; three apparent misprints in the arXiv text are corrected and flagged in their notes.
* Before publishing a reader, run `node research/tools/check_readers.js` (it needs `npm install jsdom acorn acorn-walk` and the site served on port 8123, for example with `python3 -m http.server 8123`). It opens every region's explanation and reports maths that would not display. Two rules keep maths safe: inside `$...$` write `\lt` and `\gt`, never `<` or `>`, because the browser reads `<` followed by a letter as the start of a tag; and write explanations that contain TeX only in `` R`...` `` or `` String.raw`...` `` strings, because ordinary JavaScript quotes remove the backslashes.
* Pictures only move when Play is pressed. Reading progress is kept in the reader’s own browser.

## External results from David Anderson’s project

* [OPAC-009](https://simonrj.github.io/#opac-009) counts the [written argument](https://github.com/pseudoeffective/opac009/blob/025e6b2cf33ea457083ef755143e17dda5eef5d1/solution/opac009-solution.pdf) for White’s two-row conjecture as a solution. This is not the same as journal review or formal verification. To reproduce the finite check, run `python3 research/opac/opac-009/check-opac-009.py` with Python 3.10 or later and SciPy. The verifier checks all 2,982 products in total degrees 1 through 13.
* [OPAC-012](https://simonrj.github.io/#opac-012) links the [Hexagon preprint](https://hexagonmath.org/2609.00140v1) and the external Lean sources. The proof covers the polynomial assertion. The general matrix problem in OPAC-011 is separate.

## Reading the status labels

The [register](problems/register.csv) records the mathematical assessment, evidence links and review date alongside the separate Lean 4 project status. The older guide assessment remains in its own column. Mathematical judgments cover the question as phrased on each problem. Solved counts include disproofs and full solutions reported in the cited literature, including manuscripts and preprints. An open problem can have partial results. A proposed proof or an announced result is shown separately if the evidence for a resolution is inconclusive.

## Maintenance

Run these commands from the repository root after editing the sources.

```sh
python3 research/tools/build_site.py
python3 research/tools/check_library.py --math
python3 research/tools/verify_lean.py --check
```

The first command writes the shared data, static overview and catalogue, every individual record, sitemap and robots.txt. For sparse checkouts without the video directory, use --reuse-media to carry forward the last known media links. The second checks the generated pages, IDs and links, and typesets formulae using Node and the bundled KaTeX. Add --browser for Playwright with Chromium. The layout harness at research/tools/responsive.html checks the served pages at phone, tablet and desktop widths.

Publication records come from [publication.json](problems/publication.json). They describe cited evidence, including partial results. Problem status and dates come from the register. The viewer manifest in assets/lean/catalog.js supplies the scope of each indexed project. Other-04 refers to a conditional implication inside OPAC-038. Separately linked author supplements are labelled External files. These links do not increase the project count.

The public workflow in SimonRJ/lean-proofs checks builds on push. To refresh the evidence from the newest successful main run, use `python3 research/tools/verify_lean.py` with GitHub CLI read access. It checks project directory trees against the pinned viewer commits, including shared dependencies, before updating assets/lean/evidence.js. The verification records are dated snapshots. Review the source, regenerate the pages, run the checks above and commit the updated files. Preserve original statements and distinguish unproved hypotheses from axiom reports.

Additional source records:

* [register.csv](problems/register.csv) for status, titles, topics and Lean status.
* [history.json](problems/history.json) for who posed and solved each problem. Set `checked` to false when a name or year is not confirmed by a first source; the page then shows “Not yet confirmed”.
* [materials.json](problems/materials.json) for the Lean proof, solution paper and explained paper (`explained`, pointing to `read/<id>.html`) in the Research tab. A problem marked solved must have a `paper` entry, or the script stops.
* [citations.json](problems/citations.json) for the Cite tab: a plain reference and a BibTeX entry for the original conjecture and for each solution paper. Set `checked` to false when the details were not read on an authoritative page; the page then shows “Not yet confirmed”. A problem marked solved must have a `solution` entry.

* [statements.json](problems/statements.json) for the box at the top of each problem: the full mathematical statement (definitions and the conjecture in LaTeX, with where it was read), and for solved problems the statement of the solution in a second box. Set `checked` to false on a statement that could not be read on its source. Maths is drawn with the bundled [KaTeX](assets/katex/LICENSE) 0.16. The older `illustrated` entries are kept in the file but no longer shown.
* [problems/videos/](problems/videos/) for the one-minute videos. Each box switches between the full statement and its video: `<id>-problem.mp4` for the problem and `<id>-solution.mp4` for the solution (for example `opac-002-problem.mp4`), each with a `.jpg` poster of the same name. The build script picks them up when the file exists. They are Manim animations at 1080p, 30 frames per second, H.264, about 1.5 MB each.

The footer on every view explains how to cite the website itself and carries a short note on accuracy.

After editing any of these files, run `python3 research/tools/build_site.py` to refresh the site. The site uses assets/workspace.css and assets/workspace.js. Link every paper to its own host (arXiv, Zenodo, a journal or the author’s page), not to a copy on this site. Use a DOI only for the exact work and version it identifies. The static pages contain the question, assessment and references before the interactive script loads.

The OPAC-038 narrated lecture (opac-038/lecture.html, styled with assets/site.css and assets/theme.css) uses a local HLS playlist and 42 fragmented MP4 segments. The Download MP4 button in opac-038/lecture.html assembles the original 79,039,015 bytes on demand from eleven sequential parts. Its SHA-256 is 2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de. For a new film, update the media folder and metadata in stream.js together, including the codec, checksum and byte counts. Also update the poster, timed transcript, chapter file and subtitles.

## Credits

© 2026 Simon Watts. The paper, slides and original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [DM Sans](assets/fonts/DMSans-OFL.txt), [Fraunces](assets/fonts/Fraunces-OFL.txt), [Bricolage Grotesque](assets/fonts/BricolageGrotesque-OFL.txt), [Inter](assets/fonts/Inter-OFL.txt) and [JetBrains Mono](assets/fonts/JetBrainsMono-OFL.txt) font licences are bundled.

