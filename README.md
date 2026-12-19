# Algebraic combinatorics · Simon Watts

[Browse 63 problems](https://simonrj.github.io/) · [OPAC-038 dossier](https://simonrj.github.io/#opac-038) · [OPAC-038 lecture](https://simonrj.github.io/opac-038/lecture.html)

GitHub Pages serves the root of main. There is no build step. To test the media locally, serve the repository over HTTP. The site uses local fonts and media.

## Research programme

There are 38 OPAC problems and 25 questions from Richard Stanley’s list. Each page links to its original question, film and worked example. The With Lean filter includes local proof files and linked external proofs. The directory identifies external work separately. Historical field guide assessments describe the literature at that earlier date.

The [research folders](research/README.md) give every problem its own working folder: `research/opac/opac-001/` to `opac-038/` and `research/stanley/stanley-01/` to `stanley-25/`. Each folder has a status card generated from the register, plus a `project/` folder once work exists. Run `python3 research/tools/build.py` after editing the register.

* [OPAC-038](problems/opac-038.html) includes the [archived paper](https://doi.org/10.5281/zenodo.25224583), slides, a character table, a silent film and Theorem A in Lean 4. The later narrated lecture has its own URL and discusses subsequent work beyond the 15 December archive.
* [Stanley-22](problems/stanley-22.html) includes a colouring experiment, signed terms, a note, films and a Lean formalisation of the examples discovered by Prajapati and independently by Matherne and Morales. Claude rechecked it independently on 18 December 2026.
* [Stanley-20](problems/stanley-20.html) includes a Lean formalisation of John Stembridge’s ten-element counterexample to the Neggers–Stanley conjecture. Petter Brändén found the first counterexamples. Claude wrote the formalisation.
* [Stanley-05](problems/stanley-05.html) includes a Lean formalisation of Doolittle and Goeckner’s complex Ω₃, which is 2-fold acyclic but has no partition into rank-two Boolean intervals. Claude wrote the formalisation.

## External results from David Anderson’s project

* [OPAC-009](problems/opac-009.html#status) counts the [written argument](https://github.com/pseudoeffective/opac009/blob/025e6b2cf33ea457083ef755143e17dda5eef5d1/solution/opac009-solution.pdf) for White’s two-row conjecture as a solution. The page distinguishes this assessment from journal review and formal verification. To reproduce the finite check, run `python3 problems/check-opac-009.py` with Python 3.10 or later and SciPy. The verifier checks all 2,982 products in total degrees 1 through 13.
* [OPAC-012](problems/opac-012.html#proof) links the [Hexagon preprint](https://hexagonmath.org/2609.00140v1), external Lean sources and the build that compiled those sources. The proof covers the polynomial assertion. The general matrix problem in OPAC-011 is separate.

## Reading the status labels

The [register](problems/register.csv) records the mathematical assessment, evidence links and review date alongside the separate Lean 4 project status. The older guide assessment remains in its own column. Mathematical judgments cover the question as phrased on each page. Solved counts include disproofs and full solutions reported in the cited literature, including manuscripts and preprints. An open problem can have partial results. A proposed proof or an announced result is shown separately if the evidence for a resolution is inconclusive.

Select any status in either directory to open the sources. The [open list](https://simonrj.github.io/problems/?status=open) and [solved list](https://simonrj.github.io/problems/?status=resolved) include all topics. Filters, query and page are encoded in the URL. The register keeps the local Lean plan separate from external work. External proof links belong in the status sources column. In both directories, use `data-proof="1" data-proof-source="external"` for a directly linked external formalisation.

## Maintenance

The home page, titled OPAC and Stanley Problems, lists every problem in order: OPAC-001 to OPAC-038, then Stanley-01 to Stanley-25. On wide screens a sidebar repeats the list with a search box. Each problem opens at `#opac-038`, `#stanley-22` and so on, with tabs for Research and Cite (`#opac-038/cite`). The Research tab shows the Lean proof and the solution paper, only where they exist. Each problem also shows who first posed it and who solved it, with years.

The home page reads `assets/problems.js`, which `python3 research/tools/build_site.py` builds from five files:

* [register.csv](problems/register.csv) for status, titles, topics and Lean status.
* [history.json](problems/history.json) for who posed and solved each problem. Set `checked` to false when a name or year is not confirmed by a first source; the page then shows “Not yet confirmed”.
* [materials.json](problems/materials.json) for the Lean proof and solution paper in the Research tab. A problem marked solved must have a `paper` entry, or the script stops.
* [citations.json](problems/citations.json) for the Cite tab: a plain reference and a BibTeX entry for the original conjecture and for each solution paper. Set `checked` to false when the details were not read on an authoritative page; the page then shows “Not yet confirmed”. A problem marked solved must have a `solution` entry.

* [statements.json](problems/statements.json) for the box at the top of each problem: the full mathematical statement (definitions and the conjecture in LaTeX, with where it was read), and for solved problems the statement of the solution in a second box. Set `checked` to false on a statement that could not be read on its source. Maths is drawn with the bundled [KaTeX](assets/katex/LICENSE) 0.16. The older `illustrated` entries are kept in the file but no longer shown.
* [problems/videos/](problems/videos/) for the one-minute videos. Each box switches between the full statement and its video: `<id>-problem.mp4` for the problem and `<id>-solution.mp4` for the solution (for example `opac-002-problem.mp4`), each with a `.jpg` poster of the same name. The build script picks them up when the file exists. They are Manim animations at 1080p, 30 frames per second, H.264, about 1.5 MB each.

The footer on every view explains how to cite the website itself and carries a short note on accuracy.

Update the individual page, the list in problems/index.html and the register together, then run `python3 research/tools/build.py` to refresh the research cards and `python3 research/tools/build_site.py` to refresh the home page. Keep previous links stable. The home page uses assets/workspace.css and assets/workspace.js; the individual problem pages use assets/site.css with assets/theme.css on top, which gives them the same fonts, colours and footer as the home page. Citation metadata lives in catalogue.js. Use a DOI only for the exact work and version it identifies.

The lecture uses a local HLS playlist and 42 fragmented MP4 segments. The Download MP4 button in opac-038/lecture.html assembles the original 79,039,015 bytes on demand from eleven sequential parts. Its SHA-256 is 2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de. For a new film, update the media folder and metadata in stream.js together, including the codec, checksum and byte counts. Also update the poster, timed transcript, chapter file and subtitles.

## Credits

© 2026 Simon Watts. The paper, slides and original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code uses the [MIT licence](opac-038/MIT.txt). The introductions include diagrams adapted from the October 2026 field guide. See [About](https://simonrj.github.io/#about) for authorship and AI assistance. The [DM Sans](assets/fonts/DMSans-OFL.txt), [Fraunces](assets/fonts/Fraunces-OFL.txt), [Bricolage Grotesque](assets/fonts/BricolageGrotesque-OFL.txt), [Inter](assets/fonts/Inter-OFL.txt) and [JetBrains Mono](assets/fonts/JetBrainsMono-OFL.txt) font licences are bundled.

