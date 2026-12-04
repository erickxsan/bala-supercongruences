import AperyTowerPromotion
import AperyRank

namespace AperyTowerMatrix.Seven
open Matrix Finset Polynomial AperyRank AperyExpTransport AperyBernoulli OeisA363986Part23

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Entry := Fin 2 × Fin 2
abbrev Col := Entry × Fin 5

def node (i : Fin 20) : ℕ :=
  if i.val<16 then (if i.val/2<7 then i.val/2+1 else 14) else i.val-15

def weight (i : Fin 20) (e : Entry) : ZMod 7 :=
  let n := node i
  if i.val<16 then
    if e.1.val=i.val%2 then (bv (if e.2=0 then n else n-1) : ZMod 7) else 0
  else if e.1=0 then (if e.2=0 then 0 else -((n:ZMod 7)+1)^2)
       else if e.2=0 then -(n:ZMod 7)^2 else 11*(n:ZMod 7)*((n:ZMod 7)+1)+3

private def rows : Matrix (Fin 20) Col (ZMod 7) :=
  fun i j => (node i : ZMod 7)^j.2.val * weight i j.1

/-- Rows of a left inverse encoded in base seven, least significant
digit first; the matrix identity below is checked by the kernel. -/
private def inverseRows : Matrix Col (Fin 20) (ZMod 7) := fun j i =>
  let a := #[3474163087451,45042965158802512,934605830160382,1396489583703727,48047348359681884,
    4124703585898,47582060497032937,29739780762339006,47813333457559171,47580661973379146,
    24319141612157,7546074384235001,450744335300418,1231343656086562,5747311641304521,
    28872925101286,6334015685742026,9202876663992948,5336184839882412,6324904243120689]
  (((a[j.1.1.val*10+j.1.2.val*5+j.2.val]?.getD 0)/7^i.val%7 : ℕ) : ZMod 7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rank : inverseRows*rows=1 := by
  apply Matrix.ext
  rintro ⟨⟨i,j⟩,d⟩ ⟨⟨k,l⟩,t⟩
  revert i j d k l t
  decide +kernel

theorem rep_int (z : ℤ) : represents 7 (z:ℚ) (z:ZMod 7) :=
  ⟨z,1,by simp,by simp,by simp⟩

theorem zero_rep {q : ℚ} (h : pDvdRat 7 1 q) : represents 7 q 0 := by
  obtain ⟨a,b,_,hc,h⟩ := h
  refine ⟨7*a,b,fun e => (Nat.prime_seven.coprime_iff_not_dvd.mp hc) ((ZMod.natCast_eq_zero_iff ..).mp e),?_,?_⟩
  · simpa using h
  · simp only [Int.cast_mul,Int.cast_ofNat,show (7:ZMod 7)=0 by decide,zero_mul]

theorem transfer_rep {q v : ℚ} {w : ZMod 7} (h : pDvdRat 7 1 (q-v)) (r : represents 7 v w) :
    represents 7 q w := by simpa using rep_add (zero_rep h) r

set_option maxHeartbeats 1500000 in
private theorem lift_rows (Y : Matrix (Fin 20) Col ℚ)
    (hY : ∀ i j, represents 7 (Y i j) (rows i j))
    (N : ℕ) (x : Col → ℤ) (h : ∀ i, pDvdRat 7 N (∑ j, Y i j*(x j:ℚ))) :
    ∀ j, (7:ℤ)^N ∣ x j := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have vanish : rows *ᵥ (fun j => (x j:ZMod 7))=0 := by
      funext i
      change ∑ j, rows i j*(x j:ZMod 7)=0
      exact rep_unique (p:=7) (q:=∑ j, Y i j*(x j:ℚ)) (rep_sum univ (fun j _ => rep_mul (hY i j) (rep_int (x j))))
        (zero_rep (pDvdRat_mono (by omega) (h i)))
    have ker := congrArg (fun v => inverseRows *ᵥ v) vanish
    simp only [Matrix.mulVec_mulVec,rank,Matrix.one_mulVec,Matrix.mulVec_zero] at ker
    have dvd (j : Col) : (7:ℤ) ∣ x j := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun ker j)
    choose v hv using dvd
    have step (i : Fin 20) : pDvdRat 7 N (∑ j, Y i j*(v j:ℚ)) := by
      have div := pDvdRat_div_nat Nat.prime_seven (d:=7) (by decide)
        (E:=1) (by simp) (by omega : 1≤N+1) (h i)
      rw [Nat.add_sub_cancel] at div
      convert div using 1
      simp only [hv,Int.cast_mul,Int.cast_ofNat,sum_div]
      apply sum_congr rfl
      intro j _
      ring
    intro j
    rw [pow_succ',hv]
    exact mul_dvd_mul_left _ (ih v step j)

/-- Eight orbit evaluations with both rows and four determinant
evaluations detect both matrix rows at precision 7^5. -/
theorem detect (P : Entry → ℤ[X]) (W : Fin 20 → Entry → ℚ)
    (rep : ∀ i e, represents 7 (W i e) (weight i e))
    (test : ∀ i, pDvdRat 7 5 (∑ e, W i e*((P e).eval (7*(node i:ℤ)):ℤ))) :
    ∀ e d, (7:ℤ)^5 ∣ (P e).coeff d*7^d := by
  let x := fun j : Col => (P j.1).coeff j.2.val*7^j.2.val
  let Y := fun (i : Fin 20) (j : Col) => (node i:ℚ)^j.2.val*W i j.1
  have hy (i j) : represents 7 (Y i j) (rows i j) :=
    rep_mul (rep_nat_pow (p:=7) (node i) j.2.val) (rep i j.1)
  have eqn (i : Fin 20) : pDvdRat 7 5 (∑ j, Y i j*(x j:ℚ)) := by
    have tail (e : Entry) := pDvdRat_mul (rep_integral (rep i e))
      (pDvdRat_of_int _ (eval_tail (p:=7) (P e) (node i:ℤ)))
    have cut := pDvdRat_sub (test i) (pDvdRat_sum (s:=univ) (fun e _ => tail e))
    convert cut using 1
    rw [←sum_sub_distrib,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro e _
    simp only [x,Y,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat]
    rw [mul_sub,sub_sub_cancel, mul_sum,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  intro e d
  by_cases hd : d<5
  · exact lift_rows Y hy 5 x eqn (e,⟨d,hd⟩)
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

#print axioms detect
end AperyTowerMatrix.Seven
