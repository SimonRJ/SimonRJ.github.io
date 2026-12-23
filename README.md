# Combinatorics Library · OPAC and Stanley problems

[Overview](https://simonrj.github.io/) · [Catalogue](https://simonrj.github.io/problems/) · [Lean projects](https://simonrj.github.io/lean/) · [Guide](https://simonrj.github.io/#guide)

GitHub Pages serves the root of main. The generated HTML and JavaScript are committed alongside their sources. To test the media locally, serve the repository over HTTP. The site uses local fonts and media.

## Research programme

The catalogue covers 82 distinct problems. It has 38 OPAC entries, 25 from Richard Stanley’s list and 19 in [Other problems](https://simonrj.github.io/problems/?set=other). All contributors appear under the same criteria. Each record connects the problem statement and short film with the available research, citation data and formalisation. It gives separate assessments for the mathematical question, the formal proof and the publication record.

The [research folders](research/README.md) give every problem its own working folder: `research/opac/opac-001/` to `opac-038/`, `research/stanley/stanley-01/` to `stanley-25/` and `research/other/other-01/` to `other-19/`. Each folder has a status card, plus a `project/` folder once work exists.

* [OPAC-038](https://simonrj.github.io/#opac-038) links the [archived paper on Zenodo](https://doi.org/10.5281/zenodo.25224583), the [slides](research/opac/opac-038/project/explainer/slides.pdf), the narrated lecture and Theorem A in Lean 4. The lecture discusses later work beyond the 15 December archive.
* [Stanley-22](https://simonrj.github.io/#stanley-22) links the solution papers by Prajapati and by Matherne and Morales, an [illustrated note](research/stanley/stanley-22/project/paper/main.pdf) and a Lean formalisation of their examples.
* [Stanley-20](https://simonrj.github.io/#stanley-20) links a [Lean formalisation](research/stanley/stanley-20/project) of John Stembridge’s ten-element counterexample to the Neggers–Stanley conjecture. Petter Brändén found the first counterexamples.
* [Stanley-05](https://simonrj.github.io/#stanley-05) links a [Lean formalisation](research/stanley/stanley-05/project) of Doolittle and Goeckner’s complex Ω₃, which is 2-fold acyclic but has no partition into rank-two Boolean intervals.

## Front page and Lean viewer

The overview, catalogue and individual records use shared navigation. The guide at /#guide retains the annotated proof demo and tours. Problem links follow `/problems/<slug>.html`. Use `#question`, `#video`, `#research` or `#cite` to jump to a specific section. Legacy hash links still work. Review dates describe editorial activity. Searches by problem number, such as `OPAC-001` or `Stanley 5`, match the record identifier directly.

[lean/](https://simonrj.github.io/lean/) lists 18 projects. The 17 hosted projects provide source snapshots, a step-by-step viewer and instructions for reproducing the build. The external project links to its maintainers’ materials. The viewer labels saved Lean goals separately from explanatory text. Each Lean tile on a problem page opens `lean/#<id>`, with the GitHub source as a second link.

* The list of projects is `research/tools/lean_projects.json`. Every project of ours lives in a folder of [SimonRJ/lean-proofs](https://github.com/SimonRJ/lean-proofs). To add one (for example a new `other-03` folder there), add an entry with `repo` SimonRJ/lean-proofs, `clone` lean-proofs, its `folder`, its Lean `root` inside the clone, main file (`headline`), axiom-check file (`check`) and status (`full`, `conditional`, `progress` or `external`), clone lean-proofs (and any external repository) into one folder and run `python3 research/tools/build_lean_viewer.py <that folder>`. It copies the `.lean` files exactly into `lean/src/<id>/`, writes `lean/zips/<id>-<commit>.zip`, `assets/lean/catalog.js` and `assets/lean/projects/<id>.json`. Then point the problem’s `lean` entry in materials.json at `lean/#<id>` and rerun build_site.py. Projects inside this repository (`local`) are read in place.
* The plain-words tour of each project’s main theorem and the glossary of Lean words and symbols are in `assets/lean/guide.js`. Every other step is explained automatically from what kind of Lean command it is and the author’s own doc comment.
* Lean’s goals are shown only where they were recorded from a real run of Lean: Stanley-22 so far. `research/tools/lean-goals/Goals.lean` prints them for a built project (`LEAN_PATH=.lake/build/lib/lean lean --run Goals.lean File.lean > raw.jsonl`) and `filter_goals.py` keeps one entry per visible tactic, stored in `assets/lean/goals/<id>.json`.

## Annotated papers

[Other-05 through Other-19](https://simonrj.github.io/problems/?set=other&resource=explained) have three research tiles each. The Lean tile opens the external development or archive and identifies the particular result covered. These links do not add projects to the local verification series. The source tile gives the original paper, with separate labels for a proposal, reduction or partial result. The main reading surface displays the original PDF pages. Hover over a section, sentence, equation or diagram for a preview. Click or tap it to select it, then tap again to move out to its section. The sidebar holds all commentary and animations. On a phone the same panel slides up from below. Page numbers follow the PDF and may differ from journal pagination.

The site serves [Mozilla PDF.js](assets/pdfjs/LICENSE) with its standard fonts. Other-05 uses an [unchanged CC BY 4.0 PDF](assets/papers/originals/credit.txt). Other readers load the linked original from its host. Other-18 uses the browser’s PDF viewer because its host does not allow a cross-origin script to read the file. Its nine printed pages are annotated, and the original file also contains a trailing blank page. On devices with limited PDF support, open the linked file and use **Open local PDF** to choose the same edition. The reader checks the file’s SHA-256 fingerprint on the device.

Edit the explanations in `problems/guides/<slug>.json`, the illustrations in `assets/papers/<slug>-viz.js` and the live exercise in `assets/papers/<slug>-demo.js`. The `text` and `say` fields are sidebar notes. Each entry in `problems/coordinates/<slug>.json` maps an annotation ID to one or more rectangles in PDF points measured from the top left. The order of the regions on each page determines the order of the walkthrough. Update the page geometry, regions and checksum together when changing editions. Keep the source aligned with `problems/materials.json` and test the published PDF on a desktop and a phone. Run `python3 research/tools/build_site.py --reuse-media` to regenerate the readers and `python3 research/tools/check_library.py --math` to verify page coverage, reachable highlights, bookmarks, formulae and animation frames.

[read/stanley-20.html](https://simonrj.github.io/read/stanley-20.html) is an interactive reading copy of Petter Brändén’s four-page paper *Counterexamples to the Neggers–Stanley conjecture* (2004). Hovering or tapping a sentence, formula, theorem or proof draws a box round it, and a side panel (a bottom sheet on phones) explains it in plain words for a reader of about 16, with the symbols, why the step is there, and an interactive picture where one helps. Tapping again zooms out to the paragraph, proof or section around it.

* The page is plain HTML: each region is an element with `data-r="id"`. The explanations, glossary and roadmap are in `assets/papers/stanley-20.js`; numbers computed for the pictures are in `assets/papers/stanley-20-data.js`. The engine is `assets/reader.js` with `assets/reader.css`, so another paper needs only its own HTML page and data file. The two Miura-ori readers, [read/other-01.html](https://simonrj.github.io/read/other-01.html) and [read/other-02.html](https://simonrj.github.io/read/other-02.html), share their pictures in `assets/papers/miura-viz.js` and `assets/papers/miura-data.js` (exact counts computed for this site).
* The sentences are restated, not copied, because the paper’s text is under the publisher’s copyright. Formulas, numbers, labels and references follow the paper; three apparent misprints in the arXiv text are corrected and flagged in their notes.
* Before publishing a reader, run `node research/tools/check_readers.js` (it needs `npm install jsdom acorn acorn-walk` and the site served on port 8123, for example with `python3 -m http.server 8123`). It opens every region's explanation and reports maths that would not display. Two rules keep maths safe: inside `$...$` write `\lt` and `\gt`, never `<` or `>`, because the browser reads `<` followed by a letter as the start of a tag; and write explanations that contain TeX only in `` R`...` `` or `` String.raw`...` `` strings, because ordinary JavaScript quotes remove the backslashes.
* Pictures only move when Play is pressed. Reading progress is kept in the reader’s own browser.

## Source notes for OPAC-009 and OPAC-012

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
* [problems/videos/](problems/videos/) for the one-minute videos. Each box switches between the full statement and its video: `<id>-problem.mp4` for the problem and `<id>-solution.mp4` for the solution (for example `opac-002-problem.mp4`), each with a `.jpg` poster of the same name. The build script picks them up when the file exists. The original Manim films and the newer Cairo animations use 1080p H.264 video at 30 frames per second. The [film sources](research/tools/films/) include instructions for rebuilding Other-05 through Other-19 and exporting their timed captions.
* [film-captions.json](problems/film-captions.json) supplies the optional text view below each of these films. Use the time buttons to play from the corresponding line.

The footer on every view explains how to cite the website itself and carries a short note on accuracy.

After editing any of these files, run `python3 research/tools/build_site.py` to refresh the site. The site uses assets/workspace.css and assets/workspace.js. Link every paper to its own host (arXiv, Zenodo, a journal or the author’s page), not to a copy on this site. Use a DOI only for the exact work and version it identifies. The static pages contain the question, assessment and references before the interactive script loads.

The OPAC-038 narrated lecture (opac-038/lecture.html, styled with assets/site.css and assets/theme.css) uses a local HLS playlist and 42 fragmented MP4 segments. The Download MP4 button in opac-038/lecture.html assembles the original 79,039,015 bytes on demand from eleven sequential parts. Its SHA-256 is 2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de. For a new film, update the media folder and metadata in stream.js together, including the codec, checksum and byte counts. Also update the poster, timed transcript, chapter file and subtitles.

## Credits

© 2026 Simon Watts. The paper, slides and original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [DM Sans](assets/fonts/DMSans-OFL.txt), [Fraunces](assets/fonts/Fraunces-OFL.txt), [Bricolage Grotesque](assets/fonts/BricolageGrotesque-OFL.txt), [Inter](assets/fonts/Inter-OFL.txt) and [JetBrains Mono](assets/fonts/JetBrainsMono-OFL.txt) font licences are bundled.


### Publications and search reporting

The site build also runs discovery.py and share_cards.py. Install Pillow and the DejaVu Sans Bold and DejaVu Serif fonts before regenerating previews. Checked solution citations with the same source URL share one publication record. The OPAC-038 PDF is mirrored beside its citation page for Scholar. Keep the Google verification file in the repository root.

[Search traffic report](https://simonrj.github.io/search-report.html) processes a Search Console Pages.csv export locally. It does not collect individual visits or upload the export. [Research updates](https://simonrj.github.io/updates/) and [RSS](https://simonrj.github.io/feed.xml) follow catalogue review dates.

### Simon’s Six

[Simon’s Six](https://simonrj.github.io/simons-six/) has its own index and literature review. It is separate from the 82-problem register. Update research/tools/six_text.py and simons-six/lab.js, then run the following from the repository root with Python 3 and Node.js.

```sh
node research/tools/test_six.js
python3 research/tools/simons_six.py
python3 research/tools/build_site.py
```

The second command renders static examples and rebuilds the experiment archive from simons-six/experiments. The third refreshes the sitemap and versioned links to shared navigation assets. Keep the priority notes and experiment limitations alongside the claims.
