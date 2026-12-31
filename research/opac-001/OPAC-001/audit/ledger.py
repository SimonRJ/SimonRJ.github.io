import csv,sys,collections
rows=list(csv.DictReader(open(sys.argv[1]),delimiter='\t'))
assert all(d["status"] in ("kernel","pending") for d in rows)
ids={int(d['address']) for d in rows}
assert len(ids)==len(rows)==10283 and ids<=set(range(10423))
pending=[d for d in rows if d['status']=='pending']
print('Earlier entries outside current.tsv',10423-len(rows))
print('Ledger statuses',collections.Counter(d['status'] for d in rows))
print('Kernel checked including earlier entries',10423-len(pending))
print('Pending',len(pending))
for d in pending:print('pending',d['address'],d['n'],d['residue'],d['vertex'],d['input_port'])
if pending:sys.exit(2)
