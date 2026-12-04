import AperyBilateralRec

namespace AperyTowerEndpoint
open AperyReflection

/-- Reflect about an arbitrary positive or zero modulus. The factorial
clears exactly the reverse recurrence divisions, so the precision can
later be increased with the offset held fixed. -/
theorem factorial_reflection (N j : ℕ) :
    (N:ℤ)∣(j.factorial:ℤ)^2*(bilateral ((N:ℤ)-1-j)-
      bilateral (-1-(j:ℤ))*bilateral ((N:ℤ)-1)) := by
  let B := fun z : ℤ => (bilateral z : ZMod N)
  let G := fun k : ℕ => B ((N:ℤ)-k)-B (-(k:ℤ))*B ((N:ℤ)-1)
  have coeff (v : ℤ) (zero : (v:ZMod N)=0) (k : ℕ) :
      ((k:ZMod N)+1)^2*B (v-(k+2:ℕ))=(k:ZMod N)^2*B (v-k)-
        (11*(k:ZMod N)*((k:ZMod N)+1)+3)*B (v-(k+1:ℕ)) := by
    have h := congrArg (Int.cast : ℤ → ZMod N) (bilateral_rec (v-(k+2:ℕ)))
    have eq₂ : v-(k+2:ℕ)+2=v-k := by omega
    have eq₁ : v-(k+2:ℕ)+1=v-(k+1:ℕ) := by omega
    simp only [eq₂,eq₁] at h
    push_cast at h
    simp only [zero,zero_sub] at h
    dsimp only [B]
    push_cast
    linear_combination (norm := ring) -h
  have recG (k : ℕ) : ((k:ZMod N)+1)^2*G (k+2)=(k:ZMod N)^2*G k-
      (11*(k:ZMod N)*((k:ZMod N)+1)+3)*G (k+1) := by
    have high := coeff (N:ℤ) (by simp) k
    have low := coeff 0 (by simp) k
    simp only [zero_sub] at low
    dsimp only [G]
    linear_combination (norm := ring) high-B ((N:ℤ)-1)*low
  have init : G 1=0 := by
    have e : bilateral (-1)=1 := by decide +kernel
    simp [G,B,e]
  have pair (k : ℕ) :
      (k.factorial:ZMod N)^2*(k:ZMod N)^2*G k=0 ∧ (k.factorial:ZMod N)^2*G (k+1)=0 := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      obtain ⟨h₀,h₁⟩ := ih
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      constructor
      · linear_combination (norm := ring) ((k:ZMod N)+1)^4*h₁
      · linear_combination (norm := ring) (k.factorial:ZMod N)^2*recG k+
          h₀-(11*(k:ZMod N)*((k:ZMod N)+1)+3)*h₁
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  push_cast
  have h := (pair j).2
  dsimp only [G,B] at h
  simpa only [Nat.cast_succ,sub_add_eq_sub_sub,neg_add_rev,sub_eq_add_neg,add_assoc,add_comm,
    add_left_comm] using h

/-- Arbitrary precision for a fixed reflected offset, by choosing a
sufficiently high pure-power origin. -/
theorem far_reflection {p : ℕ} [Fact p.Prime] (E j K : ℕ)
    (large : E+padicValNat p (j.factorial^2) ≤ K) :
    let N := (p:ℤ)^K
    (p:ℤ)^E ∣ bilateral (N-1-j)-bilateral (-1-(j:ℤ))*bilateral (N-1) := by
  intro N
  let e := bilateral (N-1-j)-bilateral (-1-(j:ℤ))*bilateral (N-1)
  have h := factorial_reflection (p^K) j
  push_cast at h
  change (p:ℤ)^K ∣ (j.factorial:ℤ)^2*e at h
  have bound := OeisA363986Part23.pDvdRat_of_int _ h
  have den := OeisA363986Part23.pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos (Nat.factorial_pos j) 2)
    (le_refl (padicValNat p (j.factorial^2))) (by omega : padicValNat p (j.factorial^2) ≤ K) bound
  change (p:ℤ)^E∣e
  apply OeisA363986Part23.int_dvd_of_pDvdRat
  have v := OeisA363986Part23.pDvdRat_mono (by omega : E ≤ K-padicValNat p (j.factorial^2)) den
  convert v using 1
  push_cast
  field_simp [show (j.factorial:ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero j]

#print axioms far_reflection
#print axioms factorial_reflection
end AperyTowerEndpoint

