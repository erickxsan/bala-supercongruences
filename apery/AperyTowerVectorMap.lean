import AperyTowerR13Vector

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyLiftDeformation OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem triangularVector_map (f : localRat p →+* R) (h : R →+* S) (a : ℕ) (A B D E : R)
    (raw : ∀ x : localRat p, IsUnit (triangularDen D E (f x)))
    (pre : ∀ x : localRat p, IsUnit (triangularDen (A-D) (B-E) (f x))) :
    let V := triangularVector f a A B D E
    (h V.1,h V.2)=triangularVector (h.comp f) a (h A) (h B) (h D) (h E) := by
  intro V
  let g := h.comp f
  have pp (c : R) : h (properProduct f a c)=properProduct g a (h c) := by
    simp only [properProduct,map_prod,map_add,map_one,map_mul,RingHom.comp_apply,g]
  have unit : IsUnit (properProduct f a (A-D)*properProduct f a (B-E)) := by
    simp only [properProduct,←prod_mul_distrib]
    apply prod_induction _ IsUnit (fun _ _ u v => u.mul v) isUnit_one
    exact fun i _ => pre (argument p a i)
  have pref : h (rationalPrefactor f a A B D E)=rationalPrefactor g a (h A) (h B) (h D) (h E) := by
    simp only [rationalPrefactor,map_mul,map_inverse h unit,pp,map_sub]
  have term (x : localRat p) : h (Ring.inverse (triangularDen D E (f x)))=
      Ring.inverse (triangularDen (h D) (h E) (g x)) := by
    rw [map_inverse h (raw x)]
    simp [triangularDen,g]
  have rh (x : localRat p) : h (triangularRatio A B D E (f x))=triangularRatio (h A) (h B) (h D) (h E) (g x) := by
    simp only [triangularRatio,triangularNum,map_mul,map_sub,map_one,map_add,term,g,RingHom.comp_apply]
  have ph (x : localRat p) : h (triangularPlus A B D E (f x))=triangularPlus (h A) (h B) (h D) (h E) (g x) := by
    simp only [triangularPlus,map_mul,map_neg,map_one,map_add,term,g,RingHom.comp_apply]
  have mh (x : localRat p) : h (triangularMinus A B D E (f x))=triangularMinus (h A) (h B) (h D) (h E) (g x) := by
    simp only [triangularMinus,map_mul,map_sub,map_one,map_add,map_pow,term,g,RingHom.comp_apply]
  have ed : IsUnit ((1+(A-D))*(1+(B-E))) := by simpa only [triangularDen,map_one,one_mul] using pre 1
  dsimp only [V,triangularVector]
  simp only [map_mul,map_neg,map_add,map_one,pref,map_inverse h ed,map_sub,scaleSum,map_sum,map_prod,rh,ph,mh,g]

/-- The vector over any coefficient algebra whose relevant denominators
are units has coordinatewise cubic congruences. Apply the first-digit
law in the quotient by the desired cubic power. -/
theorem triangularVector_cubic (f : localRat p →+* R) (hp : 7≤p) (a : ℕ) (A B D E : R)
    (ur : IsUnit (ratioLinear A B D E)) (raw : ∀ x : localRat p, IsUnit (triangularDen D E (f x)))
    (pre : ∀ x : localRat p, IsUnit (triangularDen (A-D) (B-E) (f x))) :
    let H := triangularVector f (a+1) A B D E
    let L := triangularVector f a A B D E
    (p:R)^(3*(a+1))∣H.1-L.1 ∧ (p:R)^(3*(a+1))∣H.2-L.2 := by
  intro H L
  let k := 3*(a+1)
  let I : Ideal R := Ideal.span {(p:R)^k}
  let T := R ⧸ I
  let h : R →+* T := Ideal.Quotient.mk I
  have vanish : (p:T)^k=0 := by
    rw [←map_natCast h,←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have prec : (p:T)^(3*(a+1)+1)=0 := by rw [pow_succ,vanish,zero_mul]
  have ur' : IsUnit (ratioLinear (h A) (h B) (h D) (h E)) := by
    simpa only [ratioLinear,map_neg,map_one,map_add,map_sub] using ur.map h
  have base : (p:localRat p)^3∣prefactorDigit hp 0 := by
    apply local_dvd
    change pDvdRat p 3 (-((p:ℚ)^(2*(0+1)+0)*units p 2 p)/2)
    have u := units_vanish (p:=p) 2 p (by decide) (by omega) (dvd_refl _)
    have two := OeisA363986Part23.pDvdRat_inv_nat (p:=p) (by decide : 0<2)
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    simpa only [div_eq_mul_inv,Nat.cast_ofNat] using OeisA363986Part23.pDvdRat_mul
      (OeisA363986Part23.pDvdRat_neg (OeisA363986Part23.pDvdRat_mul (AperyBernoulli.prime_power (p:=p) 2) u)) two
  obtain ⟨v,ev⟩ := base
  obtain ⟨c,d,digit⟩ := triangular_vector_digit (h.comp f) hp (h A) (h B) (h D) (h E) ur'
  have eqn := digit a prec
  dsimp only at eqn
  rw [ev,map_mul,map_pow,map_natCast,←mul_assoc,←pow_add,show 3*a+3=k by dsimp [k]; omega,
    vanish,zero_mul,zero_mul,zero_mul,sub_eq_zero,sub_eq_zero] at eqn
  have hi := triangularVector_map f h (a+1) A B D E raw pre
  have lo := triangularVector_map f h a A B D E raw pre
  change (h H.1,h H.2)=_ at hi
  change (h L.1,h L.2)=_ at lo
  rw [←hi,←lo] at eqn
  have take {x y : R} (e : h x=h y) : (p:R)^k∣x-y := by
    apply Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (show h (x-y)=0 from by rw [map_sub,e,sub_self]))
  exact ⟨take eqn.1,take eqn.2⟩

#print axioms triangularVector_map
#print axioms triangularVector_cubic
end AperyTowerHarmonic

