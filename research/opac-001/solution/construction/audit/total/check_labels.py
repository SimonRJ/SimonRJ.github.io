from pathlib import Path
import csv,re,sys
src=Path(__file__).resolve().parents[2]
aux=Path(sys.argv[1]).read_text()
ids={a:(b,c) for a,b,c in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}',aux)}
rows=list(csv.DictReader((src/'claims.tsv').open(),delimiter='\t'))
for r in rows:
    assert ids[r['label']]==(r['number'],r['page']),r
    assert (src/'anc'/('' if r['project']=='strip' else r['project'])/r['source']).is_file(),r
print(len(rows),'claim rows match TeX numbers and pages and have a source file')
