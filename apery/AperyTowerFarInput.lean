import AperyTowerFarReflection
import AperyTowerBilateral

namespace AperyTowerEndpoint
open AperyReflection AperyDiagonal AperyInputs OeisA363986Part23

private theorem linear_positive (k : ℕ) :
    (5:ℤ)*(input true (k+1):ℤ)=(BN (k+1):ℤ)+2*BN k := by
  have h := linear_input k true
  have eqn (n : ℕ) : B n=(BN n:ℚ) := by simp [B,BN]
  simp only [if_true,one_mul,eqn] at h
  exact_mod_cast h

private theorem linear_negative (k : ℕ) :
    (5:ℤ)*(input false (k+1):ℤ)=2*(BN (k+1):ℤ)-BN k := by
  have h := linear_input k false
  have eqn (n : ℕ) : B n=(BN n:ℚ) := by simp [B,BN]
  simp only [Bool.false_eq_true,if_false,eqn] at h
  exact_mod_cast (show (5:ℚ)*(input false (k+1):ℚ)=2*(BN (k+1):ℚ)-BN k by linarith)

private theorem at_negative (j : ℕ) : bilateral (-1-(j:ℤ))=(-1:ℤ)^j*BN j := by
  rw [show -1-(j:ℤ)=Int.negSucc j by omega]
  rfl

/-- At a fixed positive offset, the positive input reflected around a
distant pure power equals the negative input with the parity factor
and the common boundary multiplier, at any prescribed precision. -/
theorem reflected_positive {p : ℕ} [Fact p.Prime] (hp : 7≤p) (E j K : ℕ)
    (near : j+1 < p^K) (large₀ : E+padicValNat p (j.factorial^2)≤K)
    (large₁ : E+padicValNat p ((j+1).factorial^2)≤K) :
    let N := p^K
    (p:ℤ)^E ∣ (input true (N-(j+1)):ℤ)-
      (-1:ℤ)^(j+1)*(input false (j+1):ℤ)*(BN (N-1):ℤ) := by
  intro N
  let h := N-(j+2)
  have eqn : h+1=N-(j+1) := by dsimp only [h,N]; omega
  have n₀ : (p:ℤ)^K-1-(j:ℤ)=((h+1:ℕ):ℤ) := by
    rw [←Nat.cast_pow]; change (N:ℤ)-1-j=_; dsimp only [h]; omega
  have n₁ : (p:ℤ)^K-1-((j+1:ℕ):ℤ)=(h:ℤ) := by
    rw [←Nat.cast_pow]; change (N:ℤ)-1-_=(_ : ℤ); dsimp only [h]; omega
  have last : (p:ℤ)^K-1=((N-1:ℕ):ℤ) := by rw [←Nat.cast_pow]; change (N:ℤ)-1=_; omega
  have h₀ := far_reflection E j K large₀
  have h₁ := far_reflection E (j+1) K large₁
  dsimp only at h₀ h₁
  rw [n₀,at_negative,last,bilateral_nat,bilateral_nat] at h₀
  rw [n₁,at_negative,last,bilateral_nat,bilateral_nat] at h₁
  let e := (input true (h+1):ℤ)-(-1:ℤ)^(j+1)*(input false (j+1):ℤ)*(BN (N-1):ℤ)
  have five : (p:ℤ)^E∣5*e := by
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    refine ⟨u+2*v,?_⟩
    dsimp only [e]
    rw [pow_succ (-1:ℤ)] at hv ⊢
    linear_combination (norm := ring) hu+2*hv+linear_positive h+
      (-1:ℤ)^j*(BN (N-1):ℤ)*linear_negative j
  have unit := pDvdRat_inv_nat (p:=p) (d:=5) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)))
  have prod := pDvdRat_mul (pDvdRat_of_int _ five) unit
  rw [←eqn]
  change (p:ℤ)^E∣e
  apply int_dvd_of_pDvdRat
  simpa only [Nat.add_zero,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat,show (5:ℚ)*e*(5:ℚ)⁻¹=(e:ℚ) by ring] using prod

#print axioms reflected_positive
end AperyTowerEndpoint

