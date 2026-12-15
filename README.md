# OPAC Research · Simon Watts

Static GitHub Pages portfolio for Open Problems in Algebraic Combinatorics. The site serves the root of `main` without a build step. Open `index.html` locally to preview. All fonts, downloads and the silent film are local. The optional YouTube player contacts YouTube only after the viewer chooses to watch a video with a configured ID.

## Maintain the library

Edit [catalogue.js](catalogue.js) on GitHub, preview the diff and commit to `main`. Each work has a title, download and optional DOI. The first project supplies the featured panel. The current paper, slides, video and Lean proof can be cited in text, BibTeX or RIS.

1. Put each new problem in its own public repository with `paper/`, `lean/`, `explainer/`, rights notices and a root `CITATION.cff`. Keep each Lean manifest and toolchain in that problem’s `lean/`.
2. Copy the intended public files to a new problem directory here. Duplicate the project object in the catalogue and change its ID, title, date, summary, illustration, description and works. Each featured project needs a paper. Omit absent resources. Leave `guide` empty until a matching section exists in `index.html`. The worked example is specific to OPAC-038. Update the static fallback in the HTML if changing the featured project.
3. To embed an existing public or unlisted YouTube video, enter its eleven-character ID in the corresponding `youtube` field. Retain the local MP4 for downloads. Leave the ID blank for local playback.
4. After publication on Zenodo, paste each **version DOI** into the matching `doi` field without a URL prefix. A blank value leaves the identifier off citations. The site never infers a DOI from a file name, a reservation or a GitHub tag. Change the version query on the style and script URLs in the homepage whenever those files change. Check the links and cite dialog after Pages finishes deploying.

## Archiving and credits

The [version 1.0.0 preprint](https://doi.org/10.5281/zenodo.25224583) includes the paper and supplements from the [problem repository](https://github.com/SimonRJ/opac-038). The site links to this DOI on the paper and identifies the other materials as supplements. Only create a new GitHub release when a new version is ready to archive.

## Research programme

The [problem index](problems/index.html) covers 38 OPAC problems and 25 from Richard Stanley’s 1999 list. Each page includes an introduction, a film and a route back to the original question. Guide assessments are historical. The Lean status describes only this project. To record a new proof, update its HTML page and index entry, the counts and the research register. The 62 introductory videos use diagrams adapted from the October 2026 field guide. The introductions were prepared with ChatGPT.

The Lean code is [MIT licensed](opac-038/MIT.txt). The paper, slide deck, visual explanations and accompanying materials are © 2026 Simon Watts, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original research software package retains its internal file checksums. Bundled fonts retain their [DM Sans](assets/fonts/DMSans-OFL.txt) and [Fraunces](assets/fonts/Fraunces-OFL.txt) licences. See the About section for AI disclosure.

## Reading on phones and tablets

The catalogue uses same-tab links to native HTML pages for [the manuscript](opac-038/paper.html), [slides](opac-038/slides.html) and [film](opac-038/watch.html). The two readers support native page enlargement and include links to the original PDFs. The film page has a built-in player and a transcript. These pages and the static homepage links work without JavaScript. Search, citation export and filtering are optional enhancements.

When replacing a paper or slide deck, refresh the page images under `opac-038/pages`, the reader HTML, contents links and source PDF together. Keep the initial links in `index.html` in sync with `catalogue.js`. The optional `reader` URL opens first. The original `file` remains directly accessible.
