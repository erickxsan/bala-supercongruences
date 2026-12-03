import AperyHarmonicLift

namespace AperyBernoulli
open Finset OeisA363986Part23 AperyExpTransport
variable {p : ℕ} [Fact p.Prime]

private theorem same_rep_sub {a b : ℚ} {x : ZMod p}
    (h : represents p a x) (g : represents p b x) : pDvdRat p 1 (a-b) := by
  have hneg : represents p (-1) (-1) := ⟨-1,1,by simp,by simp,by simp⟩
  have hh := rep_add h (rep_mul hneg g)
  exact rep_to_zero (by simpa [sub_eq_add_neg] using hh)

theorem double_bernoulli (hp : 7≤p) : pDvdRat p 1 (doubleSum p-bernoulli (p-3)) :=
  same_rep_sub (harmonic_double hp) (B_repr _ (by omega))

theorem triple_zero (hp : 7≤p) : pDvdRat p 1 (tripleSum (p-1)) := by
  let m := p-1
  have h1 := harmonic_vanish (p:=p) 1 (by decide) (by omega)
  have h2 := harmonic_vanish (p:=p) 2 (by decide) (by omega)
  have h3 := harmonic_vanish (p:=p) 3 (by decide) (by omega)
  have u := pDvdRat_mono (show 1≤3*1 by decide) (pDvdRat_pow h1 3)
  have v := pDvdRat_mul (pDvdRat_of_int_zero p 3) (pDvdRat_mono (show 1≤1+1 by decide) (pDvdRat_mul h1 h2))
  have w := pDvdRat_mul (pDvdRat_of_int_zero p 2) h3
  have n := pDvdRat_add (pDvdRat_sub u v) w
  have h : pDvdRat p 1 (6*tripleSum m) := by
    rw [newton_three]; convert n using 1 <;> push_cast <;> ring
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<6) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  convert pDvdRat_mul inv h using 1
  dsimp only [m]; norm_num <;> ring

theorem inverse_square_bernoulli (hp : 7≤p) :
    pDvdRat p 2 (3*powerSum 2 (p-1)-2*(p:ℚ)*bernoulli (p-3)) := by
  let m := p-1
  have r := reflect_one hp
  have b := harmonic_binomial_lift hp
  have h1 := harmonic_vanish (p:=p) 1 (by decide) (by omega)
  have pe := prime_power (p:=p) 1
  have pe2 := prime_power (p:=p) 2
  have hA := pDvdRat_mul (pDvdRat_of_int_zero p 2) (pDvdRat_add r b)
  have hB := pDvdRat_mul pe (pDvdRat_pow h1 2)
  have hC := pDvdRat_mul (pDvdRat_of_int_zero p 2) (pDvdRat_mul pe2 (triple_zero hp))
  have hD := pDvdRat_mul (pDvdRat_of_int_zero p 2) (pDvdRat_mul pe2 (double_bernoulli hp))
  have all := pDvdRat_add (pDvdRat_add (pDvdRat_sub hA hB) hC) hD
  let x := 3*powerSum 2 m-2*(p:ℚ)*bernoulli (p-3)
  have px : pDvdRat p 3 ((p:ℚ)*x) := by
    convert all using 1
    dsimp [x,m]
    push_cast
    linear_combination -(p:ℚ)*newton_two (p-1)
  have pd := pDvdRat_div_nat (Fact.out : p.Prime) (Fact.out : p.Prime).pos (le_of_eq (padicValNat_self (p:=p)))
    (by decide : 1≤3) px
  have pn : (p:ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simpa [pn] using pd

#print axioms double_bernoulli
#print axioms inverse_square_bernoulli
end AperyBernoulli

