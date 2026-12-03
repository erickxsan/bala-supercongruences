import AperyLogBlocks

namespace AperyLogBlocks
open Finset PowerSeries AperyReflection AperyDiagonal AperyExpTransport AperyBernoulli OeisA363986Part23 AperySecondScalar
variable {p : ℕ} [Fact p.Prime]

private theorem conv_cast (k : ℕ) : (convZ k:ZMod p)=AperySecondScalar.convolution p k := by
  simp [convZ,AperySecondScalar.convolution,AperyReflection.b]

theorem height_two_of_lift (hp : 7≤p)
    (lift : pDvdRat p 2 (3*liftedT p+5*(p:ℚ)*bernoulli (p-3))) (s : Bool) (n : ℕ) :
    ∃ z : ℤ, u s (n*p^2)-u s (n*p)=(p:ℚ)^6*z := by
  apply height_two_of_log_square hp s _ n
  intro h
  let E := convZ (p*h)
  let l := liftScalar p s h
  have castEq : ((sign s*E-l:ℤ):ZMod p)=0 := by
    cases s <;> simp [E,l,sign,liftScalar,conv_cast,convolution_lucas hp]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castEq
  have cut := pDvdRat_of_int (sign s*E-l) (show (p:ℤ)^1∣sign s*E-l by simpa using dv)
  have hβ := bernoulli_integral (k:=p-3) (by omega : p-3+1<p)
  have lift1 := pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 1) hβ) cut
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<5) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have square := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p 3) inv) (square_blocks hp s h)
  have adjust := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (sign s*E)) inv) lift
  convert pDvdRat_add (pDvdRat_sub square adjust) lift1 using 1
  dsimp only [E,l]; push_cast; ring

theorem height_two_dvd_of_lift (hp : 7≤p)
    (lift : pDvdRat p 2 (3*liftedT p+5*(p:ℚ)*bernoulli (p-3))) (s : Bool) (n : ℕ) :
    (p:ℤ)^6 ∣ (u s (n*p^2)).num-(u s (n*p)).num := by
  obtain ⟨z,h⟩ := height_two_of_lift hp lift s n
  refine ⟨z,?_⟩
  apply (Int.cast_injective (α:=ℚ))
  rw [Int.cast_sub,u_integer,u_integer,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]

#print axioms height_two_of_lift
#print axioms height_two_dvd_of_lift
end AperyLogBlocks

