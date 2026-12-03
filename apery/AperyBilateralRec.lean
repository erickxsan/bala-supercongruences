import AperyInputDigit

namespace AperyReflection
open AperySigned OeisA363986Part23

def bilateral : ℤ → ℤ
  | .ofNat n => BN n
  | .negSucc n => (-1)^n*(BN n:ℤ)

@[simp] theorem bilateral_nat (n : ℕ) : bilateral n=(BN n:ℤ) := rfl

private theorem integer_rec (k : ℕ) : (k+2:ℤ)^2*BN (k+2)=
    (11*(k+1:ℤ)*(k+2)+3)*BN (k+1)+(k+1:ℤ)^2*BN k := by
  have h := AperyRecurrence.recurrence k
  have b (i : ℕ) : AperyInputs.B i=(BN i:ℚ) := by simp [AperyInputs.B,BN]
  simp only [b] at h
  exact_mod_cast h

theorem bilateral_rec (z : ℤ) : (z+2)^2*bilateral (z+2)=
    (11*(z+1)*(z+2)+3)*bilateral (z+1)+(z+1)^2*bilateral z := by
  cases z with
  | ofNat k => exact integer_rec k
  | negSucc k =>
    cases k with
    | zero => decide +kernel
    | succ k =>
      cases k with
      | zero => decide +kernel
      | succ k =>
        have a : Int.negSucc (k+2)+2=Int.negSucc k := by omega
        have b : Int.negSucc (k+2)+1=Int.negSucc (k+1) := by omega
        rw [a,b]
        simp only [bilateral,Int.negSucc_eq,pow_succ (-1:ℤ),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        linear_combination -(-1:ℤ)^k*integer_rec k

theorem bilateral_total (z : ℤ) : total z z.natAbs=bilateral z := by
  cases z with
  | ofNat k => exact positive_total k
  | negSucc k => exact negative_total k

variable {p : ℕ} [Fact p.Prime]

theorem bilateral_scale (hp : 7≤p) (z : ℤ) :
    (bilateral ((p:ℤ)*z):ZMod (p^2))=(bilateral z:ZMod (p^2)) := by
  have h := cubic_scale hp z z.natAbs 0 (by simp) (by simp)

  have h' : pDvdRat p 2 (((bilateral ((p:ℤ)*z)-bilateral z):ℤ):ℚ) := by
    rw [Int.cast_sub,mul_comm (p:ℤ),←bilateral_total,←bilateral_total]
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm p z.natAbs] using
      pDvdRat_mono (by decide : 2≤3+3*0) h
  have dv := int_dvd_of_pDvdRat h'
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (bilateral ((p:ℤ)*z)-bilateral z) (p^2)).mpr
    (by simpa using dv)
  simpa [sub_eq_zero] using q

#print axioms bilateral_rec
#print axioms bilateral_scale
end AperyReflection

