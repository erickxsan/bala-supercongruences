import AperyVariation
import AperyLastDigit
import AperyEndpointSum
import Mathlib.Data.Nat.Prime.Factorial

namespace AperyEndpoint
open AperyVariation PowerSeries
open scoped PowerSeries

variable {F R : Type*} [Field F] [CommRing R]

theorem rising_succ {S : Type*} [CommRing S] (x : S) (k : ℕ) :
    rising x (k+1) = rising x k * (x+k) := Finset.prod_range_succ _ _

theorem rising_head {S : Type*} [CommRing S] (x : S) (k : ℕ) :
    rising x (k+1) = x*rising (1+x) k := by
  simp only [rising,Finset.prod_range_succ',Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intros
  ring

theorem rising_map {S : Type*} [CommRing S] (f : S →+* R) (x : S) (k : ℕ) :
    f (rising x k) = rising (f x) k := by simp [rising]

variable (f : F⟦X⟧ →+* R)
variable {p : ℕ} [Fact p.Prime] [CharP F p]

def den {S : Type*} [CommRing S] (d e : S) (k : ℕ) :=
  rising (1+d) k*rising (1+e) k

noncomputable def invD (d e : F⟦X⟧) (k : ℕ) : R := f (den d e k)⁻¹

def hterm (a b : R) (I : ℕ → R) (k : ℕ) := rising a k*rising b k*I k

def tterm (a b : R) (I : ℕ → R) (k : ℕ) := rising a k*rising b k*I (k+1)

theorem den_succ {S : Type*} [CommRing S] (d e : S) (i : ℕ) :
    den d e (i+1) = den d e i * ((i+1+d)*(i+1+e)) := by
  simp only [den,rising_succ]
  ring

theorem const_rising (d : F⟦X⟧) (h : d.constantCoeff = 0) (k : ℕ) :
    (rising (1+d) k).constantCoeff = k.factorial := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising_succ,map_mul,ih,Nat.factorial_succ]
    push_cast
    simp only [map_add,map_one,map_natCast,h,add_zero]
    ring

theorem den_unit (d e : F⟦X⟧) (hd : d.constantCoeff = 0) (he : e.constantCoeff = 0)
    {k : ℕ} (hk : k < p) : (den d e k).constantCoeff ≠ 0 := by
  have h : (k.factorial : F) ≠ 0 := fun eq =>
    (Nat.not_le.mpr hk) ((Fact.out : p.Prime).dvd_factorial.mp ((CharP.cast_eq_zero_iff F p _).mp eq))
  simpa [den, const_rising d hd,const_rising e he] using mul_ne_zero h h

theorem den_invD (d e : F⟦X⟧) (hd : d.constantCoeff = 0) (he : e.constantCoeff = 0)
    {k : ℕ} (hk : k < p) : den (f d) (f e) k * invD f d e k = 1 := by
  have h := congrArg f (PowerSeries.mul_inv_cancel (den d e k) (den_unit d e hd he hk))
  simpa only [den,invD,map_mul,map_one,rising_map,map_add] using h

theorem hterm_step (a b d e : R) (I : ℕ → R) {k : ℕ}
    (h1 : den d e k*I k=1) (h2 : den d e (k+1)*I (k+1)=1) :
    (k+1+d)*(k+1+e)*tterm a b I k = hterm a b I k ∧
    (k+a)*(k+b)*tterm a b I k = hterm a b I (k+1) := by
  rw [den_succ] at h2
  constructor
  · dsimp [tterm,hterm]
    linear_combination (norm := ring)
      -((k+1+d)*(k+1+e)*rising a k*rising b k*I (k+1))*h1 + (rising a k*rising b k*I k)*h2
  · simp only [hterm,tterm,rising_succ]
    ring

theorem block_product (hp : 7 ≤ p) (z : F⟦X⟧) (hz : z.constantCoeff = 0)
    (hs : (f X)^5=0) : rising (1+f z) (p-1) = -1 := by
  obtain ⟨c,hc⟩ := (PowerSeries.X_dvd_iff.mpr hz)
  have hn : (f z)^(p-1)=0 := by
    rw [hc,map_mul,mul_pow]
    have eqn : p-1=5+(p-6) := by omega
    rw [eqn,pow_add,hs,zero_mul,zero_mul]
  letI : CharP F⟦X⟧ p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff F p n]
    constructor
    · intro h
      simpa only [map_natCast,map_zero] using congrArg (constantCoeff (R:=F)) h
    · intro h
      simpa only [map_natCast,map_zero] using congrArg (C (R:=F)) h⟩
  have hu := congrArg f (AperyResidues.unit_product (p:=p) z)
  rw [map_sub,map_pow,map_one,hn,zero_sub,map_prod] at hu
  rw [← hu]
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  simp only [map_add,map_one,map_natCast]
  ring

#print axioms block_product
end AperyEndpoint
