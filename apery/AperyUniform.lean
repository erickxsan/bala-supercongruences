import AperyGauss
import AperySignedInputs

namespace AperyDiagonal
open PowerSeries OeisA363986Part23 AperyExpTransport

theorem denominator_one (s : Bool) (M n : ℕ) : (coeff n (series s M)).den = 1 := by
  let x := coeff n (series s M)
  change x.den=1
  by_contra ne
  let p := x.den.minFac
  have hp : p.Prime := Nat.minFac_prime ne
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,_,hc,he⟩ := integral_at_prime (p:=p) s M (AperyGauss.gauss_input s) n
  change x = _ at he
  simp only [pow_zero,one_mul] at he
  have hd := Rat.den_dvd a (b:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,← he] at hd
  have hd' : x.den∣b := by exact_mod_cast hd
  exact (hp.coprime_iff_not_dvd.mp hc) ((Nat.minFac_dvd x.den).trans hd')

theorem u_integer (s : Bool) (n : ℕ) : ((u s n).num : ℚ) = u s n := by
  have h := Rat.num_div_den (u s n)
  simpa [show (u s n).den=1 from denominator_one s n n] using h

theorem height_one_dvd {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (n : ℕ) :
    (p : ℤ)^3 ∣ (u s (n*p)).num - (u s n).num := by
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sub,u_integer,u_integer,Nat.mul_comm n p]
  exact AperySigned.height_one hp s n

theorem height_one_integer {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (n : ℕ) :
    ∃ z : ℤ, u s (n*p) - u s n = (p : ℚ)^3*z := by
  obtain ⟨z,h⟩ := height_one_dvd hp s n
  refine ⟨z,?_⟩
  rw [← u_integer s (n*p),← u_integer s n,← Int.cast_sub,h]
  push_cast
  rfl

#print axioms denominator_one
#print axioms u_integer
#print axioms height_one_dvd
#print axioms height_one_integer
end AperyDiagonal

