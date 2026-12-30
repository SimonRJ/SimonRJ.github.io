# Combinatorics Library · OPAC and Stanley problems

[Overview](https://simonrj.github.io/) · [Problems](https://simonrj.github.io/problems/) · [Lean projects](https://simonrj.github.io/lean/) · [Explained Papers](https://simonrj.github.io/read/) · [Guide](https://simonrj.github.io/#guide)

GitHub Pages serves the root of main. The generated HTML and JavaScript are committed alongside their sources. To test the media locally, serve the repository over HTTP. The site uses local fonts and media.

## Research programme

The catalogue covers 88 distinct problems. It has 38 OPAC entries, 25 from Richard Stanley’s list, 19 in [Other problems](https://simonrj.github.io/problems/?set=other) and the six conjectures of [Simon’s Six](https://simonrj.github.io/simons-six/), which are listed as open. All contributors appear under the same criteria. Each record connects the problem statement and short film with the available research, citation data and formalisation. It gives separate assessments for the mathematical question, the formal proof and the publication record.

The [research folders](research/README.md) give every problem its own working folder: `research/opac/opac-001/` to `opac-038/`, `research/stanley/stanley-01/` to `stanley-25/` and `research/other/other-01/` to `other-19/`. Each folder has a status card, plus a `project/` folder once work exists.

* [OPAC-001](https://simonrj.github.io/#opac-001) links the [Hexagon preprint](https://hexagonmath.org/2612.06793v1), the full paper with an explanation for every passage, the solution film and a Lean 4 proof of the cycle laws for every size. The preprint has not been refereed.
* [OPAC-038](https://simonrj.github.io/#opac-038) links the [archived paper on Zenodo](https://doi.org/10.5281/zenodo.25224583), the [Hexagon preprint](https://hexagonmath.org/2612.06810v1), the [slides](research/opac/opac-038/project/explainer/slides.pdf), the narrated lecture and Theorem A in Lean 4. The lecture discusses later work beyond the 15 December archive.
* [Stanley-22](https://simonrj.github.io/#stanley-22) links the solution papers by Prajapati and by Matherne and Morales, an [illustrated note](research/stanley/stanley-22/project/paper/main.pdf) and a Lean formalisation of their examples.
* [Stanley-20](https://simonrj.github.io/#stanley-20) links a [Lean formalisation](research/stanley/stanley-20/project) of John Stembridge’s ten-element counterexample to the Neggers–Stanley conjecture. Petter Brändén found the first counterexamples.
* [Stanley-05](https://simonrj.github.io/#stanley-05) links a [Lean formalisation](research/stanley/stanley-05/project) of Doolittle and Goeckner’s complex Ω₃, which is 2-fold acyclic but has no partition into rank-two Boolean intervals.

## Front page and Lean viewer

The overview, catalogue and individual records use shared navigation. The guide at /#guide retains the annotated proof demo and tours. Problem links follow `/problems/<slug>.html`. Use `#question`, `#video`, `#research` or `#cite` to jump to a specific section. Legacy hash links still work. Review dates describe editorial activity. Searches by problem number, such as `OPAC-001` or `Stanley 5`, match the record identifier directly.

[lean/](https://simonrj.github.io/lean/) uses the list of the problem pages and shows one problem at a time: what was proved, what is complete and what is assumed, the files with a step-by-step viewer, and the build record. A problem without a Lean proof says so and links to its page. The projects that the library may only link to have no copied source. The viewer labels saved Lean goals separately from explanatory text. `lean/#<id>` opens a problem and `lean/#<id>/<file>:L<line>` a line of its proof. The Lean coverage at the top of a problem page opens `lean/#<id>`. Problem pages have no tiles for Lean projects, explained papers or the examples of Simon’s Six. Those have their own tabs. An extra Lean source with `leanPage` in materials.json is linked under Files and proof on the Lean page.

* The page is written by `library_pages.py`. `assets/workspace.js` draws the list and asks `assets/lean/page.js` what to show.
* What was proved, in maths, and what is assumed are written by hand in `research/tools/lean_summaries.py`, one entry for each problem with a Lean project. Run it after a change to an entry or to the hosted source, before build_site.py. It copies the Lean statement and its line number from the source into `assets/lean/summaries.js` and stops when a theorem is not there. No entry may claim more than the project’s record.

* The list of projects is `research/tools/lean_projects.json`. Every project of ours lives in a folder of [SimonRJ/lean-proofs](https://github.com/SimonRJ/lean-proofs). To add one (for example a new `other-03` folder there), add an entry with `repo` SimonRJ/lean-proofs, `clone` lean-proofs, its `folder`, its Lean `root` inside the clone, main file (`headline`), axiom-check file (`check`) and status (`full`, `conditional`, `progress` or `external`), clone lean-proofs (and any external repository) into one folder and run `python3 research/tools/build_lean_viewer.py <that folder>`. It copies the `.lean` files exactly into `lean/src/<id>/`, writes `lean/zips/<id>-<commit>.zip`, `assets/lean/catalog.js` and `assets/lean/projects/<id>.json`. Then add the project to `lean_summaries.py` and run it, point the problem’s `lean` entry in materials.json at `lean/#<id>` and rerun build_site.py. Projects inside this repository (`local`) are read in place.
* The plain-words tour of each project’s main theorem and the notes on Lean words and symbols are in `assets/lean/guide.js`. Every other step is explained automatically from what kind of Lean command it is and the author’s own doc comment.
* Lean’s goals are shown only where they were recorded from a real run of Lean: OPAC-001 and Stanley-22 so far. `research/tools/lean-goals/Goals.lean` prints them for a built project (`LEAN_PATH=.lake/build/lib/lean lean --run Goals.lean File.lean > raw.jsonl`) and `filter_goals.py` keeps one entry per visible tactic, stored in `assets/lean/goals/<id>.json`.

## Logo

The logo, Twenty Tilings, is a hexagon filled with twelve diamonds. There are exactly 20 ways to fill it, the plane partitions that fit in a 2 by 2 by 2 box. This is the only one of them that is totally symmetric and equal to its own complement.

* `assets/logo.svg` is the hexagon with the title. It is in the top bar of every page. The letters are outlines drawn from Outfit, which has the SIL Open Font License.
* `assets/icon.svg` is the hexagon alone for browser tabs, with lighter colours for a dark browser.
* `research/tools/logo.png` is the same logo for the pictures shown when a page is shared, which `share_cards.py` draws.

## Explained Papers

The Explained Papers tab opens the first explained paper beside the list of the problem pages. Each paper is a page of its own, `read/<id>.html`, with its old address and anchors. A problem with two papers has a choice above the paper. A problem without one has a short note at `read/#<id>`. The old Publications address leads to the same place. Every paper links its citation record in `publications/`, and research updates and the RSS feed are in the footer of every page.

* `research/tools/paper_pages.py`, which build_site.py runs, puts the top bar and the list on every paper and writes `assets/papers/list.js`. Run build_site.py after any of the paper builders below. It replaces only the parts between `<!-- library frame -->` marks and never the text of a paper.
* `assets/workspace.js` draws the list and asks `assets/papers/page.js` where each row leads. `assets/papers/page.css` styles the frame. A paper draws the top bar and the list before anything else, and the browser keeps showing the last page until they are there (`#list-drawn`). So a click in the list changes the right side only.
* `assets/papers/frame.js` switches a paper to its narrow layout below 1240px while the list is open beside it. It looks for the exact media query `(max-width:959px)` in the paper’s styles, and `reader.js` asks it for the same width.

## Annotated papers and reuse

[Rights and credits](rights/index.html) records the edition or guide for all 64 reader routes, and source and licence details for the Lean projects. The catalogue build preserves reviewed editions. To add an edition, verify the rights for that exact version and any third-party figures, include author, source, licence and change notices, and update the register. The native reader only imports reviewed arXiv versions. Otherwise publish original commentary with an ordinary source link. Do not regenerate local transcripts from unlicensed sources.

`python3 research/tools/full_editions.py` rebuilds the full-text readers listed in that file. Papers with a local transcript were converted from the published LaTeX or set from the published PDF, and every word was compared with the PDF. Their numbered notes are in `research/tools/annotations/`. Other-15 and Other-16 are ShareAlike editions, and Other-16 is limited to non-commercial use.

`python3 research/tools/opac001_text.py PATH/TO/solution/manuscript` rebuilds `read/opac-001.html`, the full text of the OPAC-001 paper, from the published LaTeX. Run LaTeX in that folder first, because the script checks numbers and page numbers against `main.aux` and `main.toc`. The notes beside the paper are in `research/tools/annotations/opac-001.txt` and its pictures in `assets/papers/opac-001-viz.js`.

Papers without an open licence get an original reader. It proves or outlines the same results in our own words, with our own examples and pictures, credits the authors and links to the paper. Each one is a text file in `research/tools/originals/` with its pictures in `assets/papers/`. `python3 research/tools/original_readers.py` rebuilds them and tests every formula and picture. The scripts in `research/tools/originals/checks/` recompute the examples. To look over a page, serve the repository and open `research/tools/originals/look.html`. `source-text.html` in the same folder lists any run of words a reader shares with its paper. Write from notes on the mathematics, never from the paper’s text.

`read/other-14.html` shows the journal version of the Other-14 paper word for word, with notes, pictures and activities beside and below it. The paper’s licence, CC BY-ND 4.0, does not allow changed versions to be shared. `assets/papers/other-14-text.html` holds the paper: never edit it, correct it or put anything of ours inside it. The notes are in `research/tools/annotations/other-14.txt` and the pictures in `assets/papers/other-14-viz.js`. `python3 research/tools/published_reader.py` rebuilds the page and stops if the paper’s text has changed. `read/other-14-paper.html` only leads to that page.

`read/other-17.html` does the same for the journal version of the Other-17 paper, from `assets/papers/other-17-text.html`. Its licence, CC BY-NC-ND, also limits it to non-commercial use. Both editions are described in `published_reader.py`.

The Lean page opens upstream sources directly for OPAC-012, Other-05, Other-09, Other-12 and Stanley-11. Their manifests contain file metadata. Do not repopulate removed source archives on rebuild. Preserve the upstream licence and notice files in rights/ alongside retained external code.

## Source notes for OPAC-009 and OPAC-012

* [OPAC-009](https://simonrj.github.io/#opac-009) counts the [written argument](https://github.com/pseudoeffective/opac009/blob/025e6b2cf33ea457083ef755143e17dda5eef5d1/solution/opac009-solution.pdf) for White’s two-row conjecture as a solution. This is not the same as journal review or formal verification. To reproduce the finite check, run `python3 research/opac/opac-009/check-opac-009.py` with Python 3.10 or later and SciPy. The verifier checks all 2,982 products in total degrees 1 through 13.
* [OPAC-012](https://simonrj.github.io/#opac-012) links the [Hexagon preprint](https://hexagonmath.org/2609.00140v1) and the external Lean sources. The proof covers the polynomial assertion. The general matrix problem in OPAC-011 is separate.

## Reading the status labels

The [register](problems/register.csv) records the mathematical assessment, evidence links and review date alongside the separate Lean 4 project status. The older guide assessment remains in its own column. Mathematical judgments cover the question as phrased on each problem. Solved counts include disproofs and full solutions reported in the cited literature, including manuscripts and preprints. **Open · partial** (shown as partly solved) means that a whole family of the cases a question asks about, or some of the exact values it asks for, has been proved since the question was posed. Bounds, computer tests and cases that the question already lists as known do not count, so a problem marked open can still have partial results in its publication record. Each partly solved problem needs an entry in [partial-results.json](problems/partial-results.json), and its overview film ends with what is left. A proposed proof or an announced result is shown separately if the evidence for a resolution is inconclusive.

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
* [problems/videos/](problems/videos/) for the one-minute videos. Each box switches between the full statement and its video: `<id>-problem.mp4` for the problem, `<id>-partial.mp4` for what is solved and still open in a partly solved problem, and `<id>-solution.mp4` for the solution (for example `opac-002-problem.mp4`), each with a `.jpg` poster of the same name. The build script picks them up when the file exists. The original Manim films and the newer Cairo animations use 1080p H.264 video at 30 frames per second. The [film sources](research/tools/films/) include instructions for rebuilding Other-05 through Other-19 and exporting their timed captions.
* [film-captions.json](problems/film-captions.json) supplies the optional text view below each of these films. Use the time buttons to play from the corresponding line.

The footer on every view explains how to cite the website itself and carries a short note on accuracy.

After editing any of these files, run `python3 research/tools/build_site.py` to refresh the site. The site uses assets/workspace.css and assets/workspace.js. Link every paper to its own host (arXiv, Zenodo, a journal or the author’s page), not to a copy on this site. Use a DOI only for the exact work and version it identifies. The static pages contain the question, assessment and references before the interactive script loads.

The OPAC-038 narrated lecture (opac-038/lecture.html, styled with assets/site.css and assets/theme.css) uses a local HLS playlist and 42 fragmented MP4 segments. The Download MP4 button in opac-038/lecture.html assembles the original 79,039,015 bytes on demand from eleven sequential parts. Its SHA-256 is 2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de. For a new film, update the media folder and metadata in stream.js together, including the codec, checksum and byte counts. Also update the poster, timed transcript, chapter file and subtitles.

## Credits

© 2026 Simon Watts. The paper, slides and original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [DM Sans](assets/fonts/DMSans-OFL.txt), [Fraunces](assets/fonts/Fraunces-OFL.txt), [Bricolage Grotesque](assets/fonts/BricolageGrotesque-OFL.txt), [Inter](assets/fonts/Inter-OFL.txt) and [JetBrains Mono](assets/fonts/JetBrainsMono-OFL.txt) font licences are bundled.


### Publications and search reporting

The site build also runs discovery.py and share_cards.py. Install Pillow and the DejaVu Sans Bold and DejaVu Serif fonts before regenerating previews. Checked solution citations with the same source URL share one publication record. The OPAC-038 PDF is mirrored beside its citation page for Scholar. Keep the Google verification file in the repository root.

[Search traffic report](https://simonrj.github.io/search-report.html) processes a Search Console Pages.csv export locally. It does not collect individual visits or upload the export. [Research updates](https://simonrj.github.io/updates/) and [RSS](https://simonrj.github.io/feed.xml) follow catalogue review dates.

### Long films

`assets/long/` holds the five-minute films on the problem pages. They are drawn live in the browser, with notes, arrows and mathematics inside the picture. How to make, check and publish one, and who makes which: [research/LONG_FILMS.md](research/LONG_FILMS.md).

### Simon’s Six

[Simon’s Six](https://simonrj.github.io/simons-six/) has its own index and literature review. Its problems count towards the 88 in the catalogue and are listed there as open, but they are not in problems/register.csv. Update research/tools/six_text.py and simons-six/lab.js, then run the following from the repository root with Python 3 and Node.js.

```sh
node research/tools/test_six.js
python3 research/tools/simons_six.py
python3 research/tools/build_site.py
```

The second command renders static examples and rebuilds the experiment archive from simons-six/experiments. The third refreshes the sitemap and versioned links to shared navigation assets. Keep the priority notes and experiment limitations alongside the claims.

Each problem page has a Cite section, built by the same script along with simons-six/simons-six.bib. Do not reuse a problem number for a different problem, because published papers may cite it. If a statement changes, add a dated note and keep the earlier wording available.

## Films on the overview page

A film shows a problem and then its solution. For a partly solved problem it shows what is known and what is left to do, and for an open one it says that there is no solution yet. The films are drawn live from calculated numbers, so there are no video files.

- `assets/films/kit.js` holds the drawing kit and the player. `list.js` is the list of all films, written by `stamp_films.py`. Every other file in `assets/films/` is one film, named after its problem.
- The overview page shows the film on the left and the problems to choose from on the right, or below it on a phone. There is a tab for each collection, and a numbered circle for every film. Green means solved or disproved, orange partly solved, no colour open, and a dashed edge a proof that is not yet confirmed. The dots in the problem list (`.s-…` in `assets/workspace.css`) use the same four looks, so change both together. It loads a film only when it is chosen. OPAC-001 opens first and starts to play by itself. The films follow each other until a visitor uses a control, and they wait for a press on Play when the visitor’s device asks for reduced motion. `assets/play.js` does this, and `assets/play.css` holds the styles.
- Simon’s Six are `ss-01.js` to `ss-06.js`. They are not in the register, so `stamp_films.py` takes their pages from `six_text.py` and lists them as open. If one is solved, change its status there and in `check_films.js`.
- To open the overview page on one film, add its problem to the address, as in `?play=opac-006`. Add `&t=12` to stop it at 12 seconds.
- The problem pages do not show the films yet. `FILMS_ON_PROBLEM_PAGES` in `research/tools/library_pages.py` turns that on.
- After adding or changing a film, run `python3 research/tools/stamp_films.py`. It writes the same tags as a full build.
- `node research/tools/check_films.js` plays every film from start to end, draws every moment of it, and tests that its parts match the problem’s status in the register.
- `python3 research/tools/check_film_maths.py` and `check_play.py` work out the mathematics separately and compare it with the films.
- `node research/tools/check_folds.js` tests that every fold shown, in the film and in the Other-01 reader, folds flat at each corner.

## Pictures and activities in the readers

Every page in `read/` shows its pictures beside the passage they explain. A passage without a picture of its own gets only its explanation.

- `assets/papers/labs.js` holds the shared activities. Their numbers are calculated live.
- `assets/papers/labs-plan.js` says which activities belong to each reader, why, and where.
- `assets/papers/inline.js` places the pictures and builds the list at the top of the page.
- After changing any of these files, raise `V` in `research/tools/add_pictures.py` and run it.
