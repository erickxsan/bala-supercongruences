import AperyTransportTwo
namespace AperyResidueTwo
open OeisA363986Part23 AperyReflection Finset
variable {p : ℕ} [Fact p.Prime]

def Rep (p : ℕ) (q : ℚ) (x : ModTwo p) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0<b ∧ p.Coprime b ∧ q=a/b ∧ (a:ModTwo p)=x*b

theorem int (z : ℤ) : Rep p (z:ℚ) (z:ModTwo p) := ⟨z,1,by decide,by simp,by simp,by simp⟩
theorem nat (n : ℕ) : Rep p (n:ℚ) (n:ModTwo p) := by simpa using int (p:=p) (n:ℤ)
theorem zero : Rep p 0 0 := by simpa using int (p:=p) 0

theorem add {a b : ℚ} {x y : ModTwo p} (ha : Rep p a x) (hb : Rep p b y) :
    Rep p (a+b) (x+y) := by
  obtain ⟨c,d,hd,hd',rfl,hc⟩ := ha
  obtain ⟨s,t,ht,ht',rfl,hs⟩ := hb
  refine ⟨c*t+s*d,d*t,Nat.mul_pos hd ht,hd'.mul_right ht',?_,?_⟩
  · push_cast; field_simp
  · push_cast; rw [hc,hs]; ring

theorem mul {a b : ℚ} {x y : ModTwo p} (ha : Rep p a x) (hb : Rep p b y) :
    Rep p (a*b) (x*y) := by
  obtain ⟨c,d,hd,hd',rfl,hc⟩ := ha
  obtain ⟨s,t,ht,ht',rfl,hs⟩ := hb
  refine ⟨c*s,d*t,Nat.mul_pos hd ht,hd'.mul_right ht',?_,?_⟩
  · push_cast; ring
  · push_cast; rw [hc,hs]; ring

theorem neg {a : ℚ} {x : ModTwo p} (ha : Rep p a x) : Rep p (-a) (-x) := by
  simpa using mul (int (p:=p) (-1)) ha

theorem sub {a b : ℚ} {x y : ModTwo p} (ha : Rep p a x) (hb : Rep p b y) :
    Rep p (a-b) (x-y) := by simpa [sub_eq_add_neg] using add ha (neg hb)

theorem pow {a : ℚ} {x : ModTwo p} (h : Rep p a x) (n : ℕ) : Rep p (a^n) (x^n) := by
  induction n with
  | zero => simpa using int (p:=p) 1
  | succ n ih => rw [pow_succ,pow_succ]; exact mul ih h

theorem inv (n : ℕ) (hn : ¬p∣n) : Rep p (n:ℚ)⁻¹ (n:ModTwo p)⁻¹ := by
  have h := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  have hu := (ZMod.isUnit_iff_coprime n (p^2)).mpr (h.symm.pow_right 2)
  exact ⟨1,n,Nat.pos_of_ne_zero (fun e => hn (e ▸ dvd_zero _)),h,by simp,
    by rw [mul_comm,ZMod.mul_inv_of_unit _ hu]; simp⟩

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℚ} {g : ι → ModTwo p}
    (h : ∀ i ∈ S, Rep p (f i) (g i)) : Rep p (∑ i ∈ S,f i) (∑ i ∈ S,g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (p:=p))
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact add (h i (by simp)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem from_zero {a : ℚ} (h : Rep p a 0) : pDvdRat p 2 a := by
  obtain ⟨c,d,hd,hc,rfl,h⟩ := h
  rw [zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,d,hd,hc,?_⟩
  rw [hz]; push_cast; ring

theorem integer_congr {a b : ℤ} (eq : (a:ModTwo p)=(b:ModTwo p)) :
    pDvdRat p 2 ((a:ℚ)-b) := from_zero (by simpa [eq] using sub (int (p:=p) a) (int b))

theorem by_equality {a b : ℚ} {x y : ModTwo p} (h : Rep p a x) (g : Rep p b y) (e : x=y) :
    pDvdRat p 2 (a-b) := from_zero (by simpa [e] using sub h g)

#print axioms by_equality
end AperyResidueTwo

