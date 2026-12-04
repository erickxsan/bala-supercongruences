import AperyTowerBlocks

namespace AperyTowerPair
open Finset OeisA363986Part23

def relativeBlock (s : Bool) (p a b d : ℕ) :=
  (p:ℚ)^2*blockSum s (p^(a+1)) b d-blockSum s (p^a) b d

def edge (s : Bool) (P p b d i : ℕ) :=
  if i=0 then 0 else kernel s (P*(p*b+i)) (P*(p*d+(p-i)))

/-- Exact subdivision of one block into p open children and its p-1
interior boundaries. The children are numbered in opposite order in the two slots. -/
theorem block_subdivision (s : Bool) (P p b d : ℕ) (pos : 0 < P) :
    blockSum s (P*p) b d =
    ∑ t ∈ range p, (blockSum s P (p*b+t) (p*d+(p-1-t))+edge s P p b d t) := by
  unfold blockSum
  rw [AperyLucas.rectangles]
  apply sum_congr rfl
  intro t ht
  have lt := mem_range.mp ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  conv_lhs => rw [hn,sum_range_succ',←hn]
  conv_rhs => arg 1; rw [hn,sum_range_succ',←hn]
  simp only [if_true,add_zero]
  have left (i : ℕ) : P*p*b+(P*t+i)=P*(p*b+t)+i := by ring
  have bound : P*t≤P*p := Nat.mul_le_mul_left _ lt.le
  have adj : P*p=P*t+P*(p-1-t)+P := by
    rw [←Nat.mul_add,←Nat.mul_succ,show (t+(p-1-t)).succ=p by omega]
  have trans (i : ℕ) (hi : i≤P) :
      P*p*d+(P*p-(P*t+i))=P*(p*d+(p-1-t))+(P-i) := by
    rw [Nat.mul_add,Nat.mul_assoc]; omega
  congr 1
  · apply sum_congr rfl
    intro i hi
    have le : i+1≤P := by have := mem_range.mp hi; omega
    simp only [if_neg (by omega : P*t+(i+1)≠0),if_neg (Nat.succ_ne_zero i),left,trans _ le]
  · by_cases z : t=0
    · simp [z,edge]
    · have h : p-t=(p-1-t)+1 := by omega
      simp only [edge,if_neg z,if_neg (Nat.mul_ne_zero pos.ne' z),h,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
      congr 1
      omega

/-- The correction from a shared child boundary is a jump of the input product. -/
private theorem edge_difference {p : ℕ} (pos : 0 < p) (s : Bool) (a b d i : ℕ) :
    (p:ℚ)^2*edge s (p^(a+1)) p b d i-edge s (p^a) p b d i =
      if i=0 then 0 else jump p s (p^a*(p*b+i)) (p^a*(p*d+(p-i))) := by
  by_cases z : i=0
  · simp [edge,z]
  simp only [edge,if_neg z,pow_succ' p a,Nat.mul_assoc,kernel,jump,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  have np : (p:ℚ)≠0 := by exact_mod_cast pos.ne'
  field_simp [np]

theorem relative_subdivision {p : ℕ} [Fact p.Prime] (s : Bool) (a b d : ℕ) :
    relativeBlock s p (a+1) b d =
      ∑ i ∈ range p, (relativeBlock s p a (p*b+i) (p*d+(p-1-i)) +
        if i=0 then 0 else jump p s (p^a*(p*b+i)) (p^a*(p*d+(p-i)))) := by
  unfold relativeBlock
  rw [pow_succ p (a+1),block_subdivision _ _ _ _ _ (pow_pos (Fact.out : p.Prime).pos _)]
  conv_lhs => rhs; rw [pow_succ p a,block_subdivision _ _ _ _ _ (pow_pos (Fact.out : p.Prime).pos _)]
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←edge_difference (Fact.out : p.Prime).pos]
  ring

/-- Each child-boundary jump has the penultimate required digit. No restriction
on b or d is necessary. -/
theorem boundary_jump {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (a b d i : ℕ)
    (hi : 0 < i) (lt : i < p) :
    pDvdRat p (a+3) (jump p s (p^a*(p*b+i)) (p^a*(p*d+(p-i)))) := by
  let j := p^a*(p*b+i)
  let l := p^a*(p*d+(p-i))
  have val (k h : ℕ) (hk : 0 < k) (lk : k < p) :
      padicValNat p (p^a*(p*h+k))=a := by
    have notdvd : ¬p∣p*h+k := fun e => Nat.not_dvd_of_pos_of_lt hk lk
      ((Nat.dvd_add_iff_right (dvd_mul_right p h)).mpr e)
    have nz : p*h+k ≠ 0 := by omega
    rw [padicValNat.mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) nz,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd notdvd,Nat.add_zero]
  have jv : padicValNat p j=a := val i b hi lt
  have lv : padicValNat p l=a := val (p-i) d (by omega) (by omega)
  have jp : 0 < j := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
  have lp : 0 < l := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
  have term (u v : ℕ) (vu : padicValNat p u=a) (vv : padicValNat p v=a) (pv : 0 < v)
      (w : ℚ) (hw : pDvdRat p 0 w) : pDvdRat p (a+3) (w*(slope p s u/v)) := by
    have z := slope_bound hp s u
    rw [vu] at z
    have t := pDvdRat_div_nat (Fact.out : p.Prime) pv vv.le (show a≤3+2*a by omega) z
    simpa only [zero_add,show 3+2*a-a=a+3 by omega] using pDvdRat_mul hw t
  have h := pDvdRat_add (term j l jv lv lp _ (c_integral (p:=p) s (p*l)))
    (term l j lv jv jp _ (c_integral (p:=p) s j))
  change pDvdRat p _ (jump p s j l)
  convert h using 1
  unfold jump slope
  ring

#print axioms relative_subdivision
#print axioms boundary_jump
end AperyTowerPair
