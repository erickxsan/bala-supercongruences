"""Generate row witnesses; Lean checks each one against the defining binomial sums."""
from math import comb
from pathlib import Path

out = ["""import AperyPacking
namespace AperyCases
open AperyPacking AperyTables AperyDiagonal AperyInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
"""]
def array(name, values):
    chunks = []
    for off in range(0,len(values),16):
        nm = f"{name}chunk{off//16}"
        out.append(f"private def {nm} := (#" + str(values[off:off+16]) + " : Array ℕ)")
        chunks.append(f"  | {off//16} => ({nm}[i%16]?).getD 0")
    out.append(f"private def {name} (i : ℕ) : ℕ :=\n  match i/16 with\n"+"\n".join(chunks)+"\n  | _ => 0")

def leaf_tree(name, pred, lo, length):
    nm = f"{name}_{lo}_{length}"
    if length <= 4:
        proof = "by unfold block; decide +kernel"
    else:
        left = length//2
        l = leaf_tree(name,pred,lo,left)
        r = leaf_tree(name,pred,lo+left,length-left)
        proof = f"appendBlock (a := {left}) (b := {length-left}) {l} {r}"
    out.append(f"private theorem {nm} : block {pred} {lo} {length} := {proof}")
    return nm

bs = [sum(comb(i,j)**2 * comb(i+j,j) for j in range(i+1)) for i in range(344)]
array("bt",bs)
def decpred(name, expr):
    out.append(f"private def {name} (k : ℕ) : Prop := {expr}")
    out.append(f"private instance (k : ℕ) : Decidable ({name} k) := inferInstanceAs (Decidable (_ = _))")

decpred("brow","(k+2)^2*bt (k+2) = (11*(k+1)*(k+2)+3)*bt (k+1)+(k+1)^2*bt k")
bcheck = leaf_tree("bcheck","brow",0,342)
out.append(f"""private theorem bcert : ∀ k ≤ 343, B k = (bt k : ℚ) :=
  checkB 342 bt (by decide) (by decide) (fun k => by simpa only [Nat.zero_add, brow] using {bcheck} k)""")
for plus in [True,False]:
    b = str(plus).lower()
    col = [sum(comb(k,j)*comb(k-1,j)*comb(k+j-int(plus),j)
               for j in range(k+1)) for k in range(1,344)]
    array(f"c{b}",col)
    expr = f"5*c{b} k = bt (k+1)+2*bt k" if plus else f"5*c{b} k+bt k = 2*bt (k+1)"
    decpred(f"input{b}",expr)
    icheck = leaf_tree("icheck"+b,"input"+b,0,343)
    out.append(f"""private theorem h{b} : ∀ k : Fin 343, input {b} (k.val+1) = c{b} k.val :=
  checkInput {b} bt c{b} 343 bcert (fun k => by simpa only [Nat.zero_add, input{b}, Bool.false_eq_true, ↓reduceIte] using {icheck} k)""")
    val = {}
    for n in [1,7,49,343]:
        a = [1]
        for k in range(n):
            q,r = divmod(sum(n*col[i]*a[k-i] for i in range(k+1)),k+1)
            assert r == 0
            a.append(q)
        val[n] = a[-1]
        nm = f'a{b}{n}'
        array(nm,a)
        U,V = n*max(col[:n]), max(a[:n])
        width = max(n*U*V, max((k+1)*a[k+1] for k in range(n))).bit_length()
        base = 1<<width
        def pack(numbers):
            return sum(v << (width*k) for k,v in enumerate(numbers))
        assert (pack([n*c for c in col[:n]])*pack(a[:n])-pack([(i+1)*a[i+1] for i in range(n)]))%(base**n)==0
        pred = f"bound{b}{n}"
        out.append(f"private def {pred} (k : ℕ) : Prop := {n}*c{b} k ≤ {U} ∧ {nm} k ≤ {V} ∧ {nm} (k+1)*(k+1) < {base}")
        out.append(f"private instance (k : ℕ) : Decidable ({pred} k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))")
        root = leaf_tree("safe"+nm,pred,0,n)
        out.append(f"""private theorem value{b}{n} : u {b} {n} = {a[-1]} := by
  exact diagonal {b} {n} {base} {U} {V} {nm} c{b} (by decide)
    (fun k => h{b} ⟨k.val, by have := k.isLt; omega⟩)
    (fun k => by simpa only [Nat.zero_add,{pred}] using {root} k)
    (by decide +kernel) (by decide +kernel)""")
    for r in [1,2,3]:
        n = 7**r
        w,m = divmod(val[n]-val[n//7],7**(3*r))
        assert not m
        out.append(f'''theorem height{r}_{b}_seven_index_one :
    ∃ z : ℤ, u {b} {n} - u {b} {n//7} = (7 : ℚ)^{3*r} * z := by
  refine ⟨{w}, ?_⟩
  rw [value{b}{n}, value{b}{n//7}]
  norm_num
#print axioms height{r}_{b}_seven_index_one''')
out.append('end AperyCases')
Path(__file__).resolve().parent.parent.joinpath('AperyCases.lean').write_text('\n\n'.join(out)+'\n',encoding='utf-8')

