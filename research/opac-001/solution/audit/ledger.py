import csv,sys,collections
rows=list(csv.DictReader(open(sys.argv[1]),delimiter='\t'))
assert [int(d['address']) for d in rows]==list(range(10423))
assert all(d['status']=='kernel' for d in rows)
print('Kernel checked',len(rows),dict(collections.Counter(d['n'] for d in rows)),'pending 0')
