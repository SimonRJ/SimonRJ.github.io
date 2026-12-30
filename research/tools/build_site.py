#!/usr/bin/env python3
"""Build the library, individual pages, catalogue and sitemap.

Reads problems/register.csv (status, titles, topics), problems/history.json
(who posed and who solved each problem), problems/materials.json (the Lean proof
and solution paper for the research area), problems/citations.json (how to cite the original
conjecture and the solution) and problems/statements.json (the full
statement of each problem and its solution). The one-minute videos in
problems/videos/ (<id>-problem.mp4 and <id>-solution.mp4, each with a .jpg poster) are
picked up automatically. Run it after editing any of them:

    python3 research/tools/build_site.py
"""
import argparse
import csv
import library_pages
import long_films
import six_text
import paper_guides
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
    "Solved, with a gap in the proof": ("solved", "Solved, with a gap in the proof"),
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
    parser = argparse.ArgumentParser()
    parser.add_argument('--reuse-media', action='store_true', help='Sparse checkout only: preserve media links from the last complete build')
    sparse = parser.parse_args().reuse_media
    def load_js(path):
        return {r["id"]:r for r in json.loads(path.read_text(encoding="utf-8").split(" = ",1)[1].strip().rstrip(";"))}
    previous = load_js(OUT) if sparse else {}
    projects = load_js(ROOT / "assets/lean/catalog.js")
    pub = json.loads((ROOT/"problems/publication.json").read_text(encoding="utf-8"))
    rows = list(csv.DictReader(REGISTER.open(encoding="utf-8")))
    history = json.loads(HISTORY.read_text(encoding="utf-8"))
    materials = json.loads(MATERIALS.read_text(encoding="utf-8"))
    citations = json.loads(CITATIONS.read_text(encoding="utf-8"))
    statements = json.loads(STATEMENTS.read_text(encoding="utf-8"))
    cues = json.loads((ROOT / 'problems/film-captions.json').read_text(encoding='utf-8'))
    boards = json.loads((ROOT / 'problems/partial-results.json').read_text(encoding='utf-8'))
    problems = []
    other_views = []

    def films(pid):
        found = dict(previous.get(pid, {}).get("videos", {}))
        for kind in ("problem", "partial", "solution"):
            name = pid.lower() + "-" + kind
            src, poster = VIDEOS / (name + ".mp4"), VIDEOS / (name + ".jpg")
            if src.is_file():
                if not poster.is_file():
                    raise SystemExit("Missing poster for " + name)
                found[kind] = {"src": "problems/videos/" + src.name,
                               "poster": "problems/videos/" + poster.name}
            elif kind not in found and long_films.entry(name):   # drawn live only: there has never been a video
                found[kind] = {}
            if kind in found:
                found[kind] = {k: v for k, v in found[kind].items() if k not in ('captions', 'long')}
                if long_films.entry(name):   # a long film, drawn live, takes the video's place
                    found[kind]['long'] = long_films.entry(name)
                if name in cues:
                    found[kind]['captions'] = cues.pop(name)
        if "problem" not in found:
            raise SystemExit("No question film for "+pid+". In a sparse checkout use --reuse-media.")
        return found

    for row in rows:
        pid = row["Problem"]
        key, label = STATUS[row["Mathematical status"]]
        page = "/problems/" + pid.lower() + ".html"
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
        supplement = row["Proof repository"] if row["Lean 4 status in this project"] == "External source linked with the paper" else ""
        if solved and not m.get("paper"):
            raise SystemExit(pid + " is marked solved but has no paper in problems/materials.json")
        # A contributor's source can have its own entry without a local viewer snapshot.
        linked = bool(supplement and m.get("lean", {}).get("href"))
        if linked and m["lean"]["href"] != supplement:
            raise SystemExit(pid + " has conflicting external Lean links")
        slots = [s for s in slots if s.get("href")]
        # Every solved problem gets an entry for its explained paper: an interactive reading of the
        # solution paper (read/<id>.html). Until one is written the entry is planned. The Explained Papers
        # and Lean pages use these entries. The problem page has a tile for the paper itself only.
        if solved or m.get("explained"):
            slots.append(slot("explained", m.get("explained"), {
                "title": "Explained paper coming", "meta": "A click-along reading of the solution paper, with every step explained",
                "href": "", "state": "planned"}))
        project = projects.get(pid)
        shared = pid == 'Other-04'
        coverage = "conditional" if shared else project["status"] if project else "external" if linked else "none"
        lean = next((s for s in slots if s["kind"] == "lean"), None)
        if project and project.get("archiveOnly") and not lean:
            lean=slot("lean",dict(title=project["headline"].split("/")[-1],meta=project["lead"],badge="External Lean",href="lean/#"+project["slug"]),{})
            slots.insert(0,lean)
        if bool(lean) != (coverage != "none"):
            raise SystemExit(pid+" has conflicting Lean records")
        if project and coverage=="external" and project.get("headline"):
            lean["href"]="lean/#"+project["slug"]
        if pid=="Other-05":
            lean.update(title="Balanced pairs in Lean",meta=project["lead"],badge="Conditional")
            lean["also"].insert(0,dict(title="Source archive on GitHub",href=project["browse"]))
            lean["also"].append(dict(title="Separate Aguilera supplement",href=supplement))
            supplement=project["browse"]
        if shared:
            lean["href"] = "lean/#other-04"
        elif project and coverage != "external":
            lean["meta"] = str(project["fileCount"]) + " Lean files · " + library_pages.LEAN[coverage]
            if project["fileCount"] == 1:
                lean["meta"] = lean["meta"].replace("1 Lean files", "1 Lean file")
            if project.get("dependsOn"):
                lean["meta"] += " · Uses " + project["dependsOn"]
        cite = citations[pid]
        if solved and not cite.get("solution"):
            raise SystemExit(pid + " is marked solved but has no solution citation in problems/citations.json")
        h = history[pid]
        st = statements[pid]
        statement = {"formal": st["formal"]}
        if st.get("solution"):
            statement["solution"] = {"formal": st["solution"]["formal"]}
        if st.get("comparison"):   # two solutions side by side
            statement["comparison"] = st["comparison"]
        if pid.lower() in boards:
            if key != "partial":
                raise SystemExit("Partial results listed for "+pid+", which is "+label)
            statement["partial"] = boards.pop(pid.lower())
        videos = films(pid)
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
            "lean": coverage == "full",
            "leanStatus": coverage,
            "leanLabel": "External files" if supplement else library_pages.LEAN[coverage],
            "leanSupplement": supplement,
            "publication": pub[pid],
            "sources": [u.strip() for u in row['Status sources'].split('|') if u.strip().startswith('https://')],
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
        alt = m.get("alternate")
        if alt:
            # A second film can appear in another collection without duplicating
            # the history, sources, status or mathematical question in the register.
            primary = problems[-1]
            aid = alt["id"]
            if not aid.startswith("Other-") or aid in pub or any(p["id"] == aid for p in other_views):
                raise SystemExit("Invalid or duplicate cross-listing: " + aid)
            secondary = dict(primary, id=aid, set="other", num=aid.split("-")[1],
                             title=alt["title"], page="/problems/"+aid.lower()+".html",
                             videos=films(aid), crossListOf=pid)
            for record, peer in ((primary,secondary),(secondary,primary)):
                record["relatedFilm"] = {"id":peer["id"], "href":peer["page"],
                                         "text":alt["description"] if record is primary else alt["original"]}
            other_views.append(secondary)
    if set(pub) != {p["id"] for p in problems}:
        raise SystemExit("Missing or unknown publication records")
    if cues:
        raise SystemExit("No matching film for " + ", ".join(cues))
    problems.extend(other_views)
    paper_guides.build(problems)
    # Simon's Six come first. They are kept in six_text.py, with no entry in the register.
    problems = six_text.catalogue() + problems
    OUT.write_text(
        "// Generated by research/tools/build_site.py. Edit the register, history or materials and rerun.\n"
        "window.PROBLEMS = " + json.dumps(problems, ensure_ascii=False, indent=0) + ";\n",
        encoding="utf-8")
    library_pages.build(problems)
    print("Wrote", OUT.relative_to(ROOT), "with", len(rows), "problems in", len(problems), "listings")


if __name__ == "__main__":
    main()
