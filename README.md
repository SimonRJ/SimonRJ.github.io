# Algebraic combinatorics · Simon Watts

[Browse 63 problems](https://simonrj.github.io/#directory) · [Research library](https://simonrj.github.io/#library) · [OPAC-038 lecture](https://simonrj.github.io/opac-038/lecture.html)

GitHub Pages serves the root of main. There is no build step. To test the media locally, serve the repository over HTTP. The site uses local fonts and media.

## Research programme

There are 38 OPAC problems and 25 questions from Richard Stanley’s list. Each page links to its original question, film and worked example. A Lean badge indicates the availability of formal proof files in this project. Historical field guide assessments describe the literature at that earlier date.

* [OPAC-038](problems/opac-038.html) includes the [archived paper](https://doi.org/10.5281/zenodo.25224583), slides, a character table, a silent film and Theorem A in Lean 4. The later narrated lecture has its own URL and discusses subsequent work beyond the 15 December archive.
* [Stanley-22](problems/stanley-22.html) includes a colouring experiment, signed terms, a note, films and a Lean formalisation of the examples discovered by Prajapati and independently by Matherne and Morales.

## Reading the status labels

The [register](problems/register.csv) records the mathematical assessment, evidence links and review date alongside the separate Lean 4 project status. The older guide assessment remains in its own column. Mathematical judgments cover the question as phrased on each page. Solved counts include disproofs and full solutions reported in the cited literature, including preprints. An open problem can have partial results. A proposed proof or an announced result is shown separately if the evidence for a resolution is inconclusive.

Select any status in either directory to open the sources. The [open list](https://simonrj.github.io/problems/?status=open) and [solved list](https://simonrj.github.io/problems/?status=resolved) include all topics. Filters, query and page are encoded in the URL. The two project repositories that include Lean proof files are linked independently of external formalisations.

## Maintenance

Update the individual page, the two lists in index.html and problems/index.html, and [register.csv](problems/register.csv) together. Keep previous links stable. The main list shows the two projects with proof files first. Search and topic filters are handled by assets/site.js. Citation metadata lives in catalogue.js. Use a DOI only for the exact work and version it identifies.

The lecture uses a local HLS playlist and 42 fragmented MP4 segments. The Download MP4 button in opac-038/lecture.html assembles the original 79,039,015 bytes on demand from eleven sequential parts. Its SHA-256 is 2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de. For a new film, update the media folder and metadata in stream.js together, including the codec, checksum and byte counts. Also update the poster, timed transcript, chapter file and subtitles.

## Credits

© 2026 Simon Watts. The paper, slides and original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code uses the [MIT licence](opac-038/MIT.txt). The introductions include diagrams adapted from the October 2026 field guide. See [About](https://simonrj.github.io/#about) for authorship and AI assistance. The [DM Sans](assets/fonts/DMSans-OFL.txt) and [Fraunces](assets/fonts/Fraunces-OFL.txt) font licences are bundled.

