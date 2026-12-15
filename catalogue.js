// The first project is featured. Each work has its own published DOI, if available.
// Use a bare DOI (10.5281/zenodo.…), never an access token or a draft number.
window.OPAC = [
  {
    id: "opac-038",
    date: "2026-12-15",
    title: "A disproof of OPAC-038 by blocks of equal parts",
    summary: "Can another row beat the sign row? In every sufficiently large symmetric group, a new construction gives at least 55.9% negative entries.",
    art: "assets/blocks.svg",
    alt: "An illustrative partition with three rows of eight cells, two of five, two of three and a single orange cell.",
    guide: "guide-038",
    works: [
      {kind: "paper", label: "Research paper", info: "35 pages", file: "opac-038/paper.pdf", reader: "opac-038/paper.html", source: "opac-038/latex.zip", doi: "10.5281/zenodo.25224583"},
      {kind: "video", label: "Video explainer", title: "OPAC-038 in motion: Counting negative entries", info: "1 min 16 sec · Silent", file: "opac-038/explainer.mp4", reader: "opac-038/watch.html", poster: "opac-038/poster.jpg", transcript: "opac-038/transcript.txt", youtube: "", doi: ""},
      {kind: "slides", label: "Illustrated slides", title: "Can another row beat the sign row? An illustrated guide to OPAC-038", info: "8 slides", file: "opac-038/slides.pdf", reader: "opac-038/slides.html", source: "opac-038/slides.tex", doi: ""},
      {kind: "lean", label: "Lean 4 proof", title: "OPAC-038: A disproof by blocks of equal parts in Lean 4", info: "726 modules", file: "opac-038/lean.zip", report: "opac-038/replay.txt", repo: "https://github.com/SimonRJ/opac-038", doi: ""}
    ]
  },
  {
    id: "stanley-22",
    date: "2026-12-15",
    title: "Two negative Schur coefficients for claw-free graphs",
    guide: "problems/stanley-22.html",
    works: [
      {kind: "paper", label: "Illustrated note", info: "4 pages", file: "problems/stanley22/note.pdf", reader: "problems/stanley-22.html", source: "problems/stanley22/note.tex", doi: ""},
      {kind: "video", label: "Video explainer", title: "How can counting give −64?", info: "1 min 38 sec · Silent", file: "problems/stanley22/explainer.mp4", reader: "problems/stanley-22.html#film", transcript: "problems/stanley22/transcript.txt", doi: ""},
      {kind: "lean", label: "Lean 4 proof", title: "Stanley-22 in Lean 4: Two claw-free counterexamples", info: "9 modules", file: "problems/stanley22/lean.zip", repo: "https://github.com/SimonRJ/stanley-22", report: "problems/stanley22/replay.txt", doi: ""}
    ]
  }
];
