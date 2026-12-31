# Other problems · one-minute films

These 18 silent films use the same title, caption strip, diagram colours and closing question format as the earlier collection. Each has 1,800 frames of 1920 × 1080 H.264 video at 30 fps. The solution films use a green title.

## Rendering

Use Python 3 with PyAV (libx264 enabled), cairocffi, NumPy and fonttools. The renderer also needs Cairo, FFmpeg, fontconfig, Inter, Latin Modern Math and DejaVu Sans. Run the following from the repository root.

```sh
# Preview a contact sheet and a frame before rendering a replacement.
python3 research/tools/films/film.py --preview 5
python3 research/tools/films/film.py --frame 5 24.5

# Render just the selected films. Add 100 to a problem number for its solution.
python3 research/tools/films/film.py 5 6 106

# Export the complete transcript collection, then regenerate and test the site.
python3 research/tools/films/film.py --captions
python3 research/tools/build_site.py
python3 research/tools/check_library.py --math
```

Previews go to the temporary directory. The full render writes to `problems/videos/` and replaces the selected MP4 and JPEG. To rebuild the entire set, use IDs 5 through 19, plus 106, 112 and 113. The ordinary site build uses the committed files and requires no video libraries.

## Sources

| File | Problems | Solution |
| --- | --- | --- |
| group_a.py | Other-05 to Other-08 | Dittert |
| group_b.py | Other-09 to Other-12 | Squares in progressions |
| group_c.py | Other-13 to Other-15 | Sunflowers |
| group_d.py | Other-16 to Other-19 | |

Each entry in `scripts` has a title, a list of caption times in seconds and a drawing function. The drawing function uses the helpers in `film.py` with coordinates measured from the top left. The caption band starts at y = 900. The title occupies the first 3.2 seconds. Captions in the video and the expandable text view come from the same list. After editing a caption, render that film again and export the captions before rebuilding the site.


## Partial solution films

`partial.py` renders one film of 60 seconds for each problem with the status Partial. Each one ends with the same board: Solved so far, and Still open. The scenes are in `partial_a.py`, `partial_b.py` and `partial_c.py`, and the files are named `<id>-partial.mp4`. `film.py --captions` exports the captions and also writes the boards to `problems/partial-results.json`, which the problem pages show as text. `partial_check.py` recalculates the examples and numbers. When a result changes, edit its board and captions, render that film again and export.

```sh
python3 research/tools/films/partial.py --preview other-08
python3 research/tools/films/partial.py other-08
python3 research/tools/films/film.py --captions
```

## OPAC-001 solution

`opac001.py` draws the OPAC-001 solution film with the same helpers. Run it without options to render, or with `--preview`. `--ending OLD.mp4` repaints the last scene of the question film. `film.py --captions` keeps its caption list. The film is two minutes long: the three constructions, the general theory, its uses and what is still open. `opac001_check.py` recalculates the numbers it shows and needs only Python.
