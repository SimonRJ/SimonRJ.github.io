# How to explain a paper

Every page `read/<slug>.html` shows a paper on the left. Tap a sentence, a formula or a heading, and a panel explains it. The page must teach the whole paper to a clever reader who is new to the topic.

**Look first at the models:** `read/opac-038.html` (Simon's minimum standard), `read/opac-001.html` (the fullest one), `read/opac-012.html` and `read/stanley-20.html` (normal size). Tap many parts in each before you write anything.

## Still to do (31)

Tick a paper here when it is published and you have seen it live.

Text is in this repository, can start at once:

- [x] opac-017b
- [x] opac-031
- [x] stanley-01
- [x] stanley-11b
- [x] stanley-05
- [x] stanley-18
- [x] stanley-17
- [x] other-07
- [x] other-17
- [x] other-13
- [ ] other-05 (about 2,600 sentences: publish it in parts; parts 1 and 2 of 5, up to the end of Section 6, are live)
- [ ] stanley-22, other-01, other-02 (these three have their own page scripts; read those first)

The page fetches the text from arXiv, so the workspace must be able to reach `arxiv.org`:

- [ ] opac-002, opac-005, opac-008, opac-017, opac-020, opac-030
- [ ] opac-021 and opac-022 (the same paper, two pages)
- [ ] stanley-01b, stanley-04
- [ ] other-06, other-08, other-09, other-11, other-12, other-15, other-16

If arXiv is blocked, do not look for a way round it. Do the first group and tell Simon to allow `arxiv.org`.

## What good means

1. **Every** sentence, displayed formula and heading has a note about *that* sentence. No generic lines ("this is an important step"), no repeated notes.
2. The note says it in plain words, then why it is true or why it is there. Add a second paragraph (`+`) where the step is hard, and a small calculation with real numbers (`>`) wherever numbers help.
3. Every symbol is explained with the meaning it has *in that section*. If a letter changes its meaning, give it a new `@s` or `@l` line with the entry number from which it holds.
4. Nearly every note opens a film or an activity that shows this very step, not just the general topic. New moving pictures for each paper, in the style of the solution films. At least 8 to 12 for a normal paper, with several that the reader can change.
5. Adult, university level. Short sentences, simple language.
6. **No quizzes.** The paper column holds only the paper. Pictures and activities stand in the panel on the right.

## Truth and rights

- Never change the text of a paper. Never edit `assets/papers/other-14-text.html` or `other-17-text.html`. A paper without a free licence stays in our own words. Quote nothing from it.
- Check every number and every example by computing it. Put the check in `research/tools/originals/checks/<slug>.js` (see `opac_001_tools.js`).
- If you do not understand a step, work it out or say plainly what the paper uses there. Never guess. If the paper seems to contain a mistake, do not hide it: tell Simon.
- Say preprint, announced or not refereed where that is true. An open problem never gets a solution.

## How to work

Tools are in `research/tools/sentence_kit/` (they need Python with Playwright and Pillow). Working files go to `/tmp/explained`, or to the folder in `EP_WORK`. Do one paper at a time.

1. `python3 research/tools/sentence_kit/list.py <slug>` loads the page and numbers its parts.
2. `show.py <slug> 0 200` prints the numbered parts. Read the whole paper before writing.
3. Make the pictures: `assets/papers/<slug>-viz.js`, linked in `read/<slug>.html` like in `read/opac-012.html`. Copy the way of working of `opac-012-viz.js`. For films in scenes see `clips.js` and `opac-001-films9.js`.
4. `pics.py <slug> <picture> …` draws them on one sheet (for films in scenes: `clips.py <slug> <film>`). **Look at the sheet.** Fix overlaps, cut words and wrong pictures.
5. Write `/tmp/explained/n/<slug>.txt`, one line for each number:

       @s \lambda | a partition
       12 | Short heading | The explanation with $maths$. | Why it is here | picture

   Use `-` if there is no picture, and leave no stray `|`. Then `imp.py <slug>`. It must report 0 missing.
6. Second pass in `/tmp/explained/m/<slug>.txt`: `12+ more text`, `12> $3+4=7$ | reason` (the step must stand in dollar signs, or the page shows raw code), `12~ another-picture`. Then `more.py <slug>`. Run it once only; it adds the lines each time.
7. `python3 research/tools/sentence_notes.py <slug>`, then `scan.py <slug>`. It must show: nothing missing, no stray bars, no errors, `withoutPicture` close to 0. The median should be about 20 words or more. Its numbers are a floor, not the aim.
8. `shot.py <slug> 10 80 150 …` clicks parts on a phone and on a wide screen. Look at both pictures.
9. `research/tools/sentence_kit/publish.sh "<slug>: every part explained"`. Wait two minutes, open the live page, tap five parts in different sections, then tick the paper above.

The format of the finished notes is described at the top of `research/tools/sentence_notes.py`.

## Working beside other sessions

- Pull before you start and before every push (`publish.sh` pulls). Never force-push and never rewrite history.
- Change only the files of the paper you are working on. The shared scripts (`native.js`, `sentences.js`, `study.js`, `written.js`, `clips.js`, `reader.js`, `formula.js`) serve every page. If one has a bug, tell Simon.
- Leave alone: everything of OPAC-001, the films in `assets/long`, and unpublished research (Phase VI).
