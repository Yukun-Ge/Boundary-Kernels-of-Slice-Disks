"""Re-emit the Section 6 proof terms from the archived JSON word.
All predictions for group products are checked separately by Lean.
Run from checks/ with Python 3.10+ and compare stdout to ../BoundaryKernels/Leaves.lean.
"""
from itertools import permutations
import json
from pathlib import Path
data=json.loads(Path(__file__).with_name('a5_word.json').read_text())
L=[p for p in permutations(range(5)) if sum(y<x for i,x in enumerate(p) for y in p[i+1:])%2==0]
e=L[0]
def mul(a,b):return tuple(a[x] for x in b)
def inv(a):return tuple(a.index(i) for i in range(5))
def conj(a,b):return mul(mul(a,b),inv(a))
def idx(a):return 'g%02d'%L.index(a)
A=(1,0,3,2,4)
B=(2,1,4,3,0)
M=mul(inv(B),A)
N=mul(A,inv(B))
u=mul(N,inv(M))
v=conj(M,u)
def value(s):
 ret=e
 for c in s:
  ret=mul(ret,{'u':u,'v':v}[c])
 return ret
def vec(s):
 return '['+','.join({'u':'false','v':'true'}[c] for c in s)+']'
def arr(xs):
 return '['+','.join(map(idx,xs))+']'

print("""import BoundaryKernels.Tree

/-! Explicit tree from checks/a5_word.json. No external data are loaded by Lean. -/
namespace BK.Square.Tree
open Triangle
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000
""")
seq=data['Y_times_inverse_of']
extra=data['five_extra_copies_of']
assert [value(w) for w in seq] == L[1:] and value(extra)==M
layer=[]
for i,w in enumerate(seq+[extra]*5):
 t=f'w0_{i}'
 a=value(w)
 if i<59:
  b=inv(a)
  print(f'def {t} := leaf {vec(w)}\ntheorem c{t} : Cert {t} 1 {idx(b)} [{idx(a)}] :=\n  single _ _ _ (by decide +kernel) (by decide +kernel)')
  layer.append((t,b,[a]))
 else:
  print(f'def {t} := lit {vec(w)}\ntheorem c{t} : Cert {t} 1 {idx(a)} [] := extra _ _ (by decide +kernel)')
  layer.append((t,a,[]))
for d,words in enumerate(data['right_conjugators'],1):
 assert len(layer)==len(words)*2
 rows=[]
 for i,w in enumerate(words):
  t=f'w{d}_{i}'
  (l,a,A0),(r,b,B0)=layer[2*i:2*i+2]
  h=conj(value(w),b)
  x=mul(conj(a,h),inv(h))
  assert x!=e
  print(f'def {t} := fork {vec(w)} {l} {r}\ntheorem c{t} : Cert {t} {d+1} {idx(x)} {arr(A0+B0)} :=\n  pair_cert {vec(w)} c{l} c{r} {idx(h)} {idx(x)} (by decide +kernel) (by decide +kernel)')
  rows.append((t,x,A0+B0))
 layer=rows
[(root,h,targets)]=layer
g=data['final_conjugator']
r=conj(value(g),h)
assert mul(r,M)!=mul(M,r)
print(f'''def explicit := conjugate {vec(g)} {root}
theorem all_leaves : Cert explicit 7 {idx(r)} {arr(targets)} :=
  move {vec(g)} c{root} {idx(r)} (by decide +kernel)

theorem explicit_result :
    Blocked (boundary explicit) S ∧ Function.Bijective (Derived.induce 7 (inc explicit)) ∧
    (boundary explicit).ker = old.ker := by
  have h := check all_leaves rfl (by decide +kernel)
  exact ⟨h.1,h.2,same_kernel _⟩
end BK.Square.Tree''')
