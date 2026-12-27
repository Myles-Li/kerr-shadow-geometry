"""Audit the Lean build traces, source hashes and coverage of public theorems."""
from pathlib import Path
from collections import Counter
import hashlib, re, sys
topic=Path(__file__).resolve().parent.parent
if not __debug__:
    raise SystemExit("Run with assertions enabled")
trace=Path(sys.argv[1]).read_text('utf-8-sig')
digests=dict((name,h) for h,name in re.findall(r'^([a-f0-9]{64})  (\S+)$',trace,re.M))
ax=re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$",trace,re.M)
reported={n for n,a in ax}
assert len(reported)==len(ax)
assert all(set(a.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for _,a in ax)
sources=sorted((topic/'lean/Kerr').glob("*.lean"))
replayed=set(re.findall(r'^replaying (Kerr\.\w+)$',trace,re.M))
assert replayed=={'Kerr.'+p.stem for p in sources}
public=set()
for p in sources:
    s=p.read_text('utf-8')
    ns=re.search(r'(?m)^namespace (Kerr[^\n]*)',s)[1].strip()
    public.update(ns+'.'+x for x in re.findall(r'(?m)^(?:theorem|lemma) ([^ :({]+)',s))
assert public <= reported,public-reported
for name,d in digests.items():
    p=topic/'lean'/name
    assert hashlib.sha256(p.read_bytes()).hexdigest()==d,p
assert len(digests)==len(sources)+5,len(digests)
assert 'Source checks and sequential kernel replay passed.' in trace
assert not re.search(r'\bsorryAx\b|\bofReduce(Bool|Nat)\b|error:|warning:|^panic',trace,re.M)
print('Lean files with proofs or definitions',len(sources))
print('Public theorem dependencies checked',len(public))
print('Additional Lean declarations audited',len(reported-public))
print('Replay targets',len(replayed))
print('File hashes checked',len(digests))
print('Axioms',dict(Counter(a for n,a in ax)))
print('Project replay, declaration coverage and source consistency passed.')
if 'Fresh kernel replay including imported declarations passed.' in trace:
    print('Additional replay from empty kernel passed.')
