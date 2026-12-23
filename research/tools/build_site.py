#!/usr/bin/env python3
"""Build assets/problems.js, the data behind the home page.

Reads problems/register.csv (status, titles, topics), problems/history.json
(who posed and who solved each problem), problems/materials.json (the Lean proof
and solution paper for the research area), problems/citations.json (how to cite the original
conjecture and the solution) and problems/statements.json (the full
statement of each problem and its solution). The one-minute videos in
problems/videos/ (<id>-problem.mp4 and <id>-solution.mp4, each with a .jpg poster) are
picked up automatically. Run it after editing any of them:

    python3 research/tools/build_site.py
"""
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REGISTER = ROOT / "problems" / "register.csv"
HISTORY = ROOT / "problems" / "history.json"
MATERIALS = ROOT / "problems" / "materials.json"
CITATIONS = ROOT / "problems" / "citations.json"
STATEMENTS = ROOT / "problems" / "statements.json"
VIDEOS = ROOT / "problems" / "videos"
OUT = ROOT / "assets" / "problems.js"

STATUS = {
    "Solved": ("solved", "Solved"),
    "Disproved": ("disproved", "Disproved"),
    "Open": ("open", "Open"),
    "Open · partial": ("partial", "Partial"),
    "Announced": ("pending", "Announced"),
    "Proof proposed": ("pending", "Proposed"),
}


def slot(kind, data, default):
    item = dict(default)
    item.update(data or {})
    item["kind"] = kind
    item.setdefault("also", [])
    item.setdefault("state", "available")
    return item


def main():
    rows = list(csv.DictReader(REGISTER.open(encoding="utf-8")))
    history = json.loads(HISTORY.read_text(encoding="utf-8"))
    materials = json.loads(MATERIALS.read_text(encoding="utf-8"))
    citations = json.loads(CITATIONS.read_text(encoding="utf-8"))
    statements = json.loads(STATEMENTS.read_text(encoding="utf-8"))
    problems = []
    for row in rows:
        pid = row["Problem"]
        key, label = STATUS[row["Mathematical status"]]
        page = "#" + pid.lower()
        m = materials.get(pid, {})
        solved = key not in ("open", "partial")
        slots = [
            slot("lean", m.get("lean"), {
                "title": "No Lean proof yet", "meta": "A formal proof is planned for this problem",
                "href": "", "state": "planned"}),
            slot("paper", m.get("paper"), {
                "title": "No solution yet", "meta": "This slot fills in when someone solves it",
                "href": "", "state": "none"}),
        ]
        if row["Lean 4 status in this project"] != "Planned" and not m.get("lean"):
            # A Lean project recorded in the register but not yet in materials.json.
            slots[0] = slot("lean", {"title": "Lean 4 formalisation", "meta": row["Lean 4 status in this project"],
                                     "href": row["Proof repository"], "state": "available"}, {})
        if solved and not m.get("paper"):
            raise SystemExit(pid + " is marked solved but has no paper in problems/materials.json")
        # The research area shows only what exists: a Lean proof and a solution paper.
        slots = [s for s in slots if s.get("href")]
        # Every solved problem gets an explained-paper tile: an interactive reading of the
        # solution paper (read/<id>.html). Until one is written the tile shows as planned.
        if solved or m.get("explained"):
            slots.append(slot("explained", m.get("explained"), {
                "title": "Explained paper coming", "meta": "A click-along reading of the solution paper, with every step explained",
                "href": "", "state": "planned"}))
        cite = citations[pid]
        if solved and not cite.get("solution"):
            raise SystemExit(pid + " is marked solved but has no solution citation in problems/citations.json")
        h = history[pid]
        st = statements[pid]
        statement = {"formal": st["formal"]}
        if st.get("solution"):
            statement["solution"] = {"formal": st["solution"]["formal"]}
        videos = {}
        for kind in ("problem", "solution"):
            name = pid.lower() + "-" + kind
            if (VIDEOS / (name + ".mp4")).exists():
                videos[kind] = {"src": "problems/videos/" + name + ".mp4",
                                "poster": "problems/videos/" + name + ".jpg"}
        problems.append({
            "id": pid,
            "set": "opac" if pid.startswith("OPAC") else "stanley" if pid.startswith("Stanley") else "other",
            "num": pid.split("-")[1],
            "title": row["Guide title"],
            "topic": row["Subject"],
            "status": key,
            "label": label,
            "explain": row["Status explanation"],
            "reviewed": row["Review date"],
            # A conditional formalisation gets its Lean tile but not the "Lean 4 proof" badge.
            "lean": row["Lean 4 status in this project"] != "Planned"
                    and "conditional" not in row["Lean 4 status in this project"].lower(),
            "page": page,
            "original": row["Original question"],
            "history": h,
            "slots": slots,
            "statement": statement,
            "videos": videos,
            "cite": {
                "original": cite["original"],
                "solutions": [cite[k] for k in ("solution", "solution2") if cite.get(k)],
            },
        })
    OUT.write_text(
        "// Generated by research/tools/build_site.py. Edit the register, history or materials and rerun.\n"
        "window.PROBLEMS = " + json.dumps(problems, ensure_ascii=False, indent=0) + ";\n",
        encoding="utf-8")
    print("Wrote", OUT.relative_to(ROOT), "with", len(problems), "problems")


if __name__ == "__main__":
    main()
