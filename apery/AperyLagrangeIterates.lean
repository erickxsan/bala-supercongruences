import AperyLagrange
import AperyIterate

namespace AperyIterate
open PowerSeries AperyDiagonal AperyExpTransport AperyLagrange
open scoped PowerSeries

/-- The coefficient of degree zero is zero by rational division at zero. -/
noncomputable def logInput (a : ℕ → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => a k / k

/-- Bala's recursion, initialized with the Apéry input. -/
noncomputable def recursive (s : Bool) : ℕ → ℕ → ℚ
  | 0, k => input s k
  | i+1, n => coeff n (E (logInput (recursive s i)) ^ n)

private theorem baseLog (s : Bool) :
    logInput (recursive s 0) = exponent s 1 := by
  ext n
  simp [logInput,recursive,exponent]

private theorem scaled (s : Bool) (M : ℕ) :
    B (exponent s 1) M = series s M := by
  change E _ = E _
  congr 1
  ext k
  rw [coeff_C_mul]
  simp only [exponent,coeff_mk,Nat.cast_one,one_mul]
  ring

private theorem closed_step (s : Bool) (i : ℕ) :
    (logInput (recursive s i)).subst (coord (exponent s 1) i) = exponent s 1 ∧
    ∀ n, 0 < n → ((i:ℚ)+1) * recursive s (i+1) n =
      coeff n (series s ((i+1)*n)) := by
  let H := exponent s 1
  have h : H.constantCoeff = 0 := by simp [H,exponent]
  have hs : (logInput (recursive s i)).subst (coord H i) = H := by
    induction i with
    | zero => simp [baseLog,coord,B_zero,H]
    | succ i ih =>
      have ident : logInput (recursive s (i+1)) = inverseLog H h (i+1) := by
        ext n
        cases n with
        | zero =>
          simp [coeff_zero_eq_constantCoeff_apply,logInput,inverseLog_origin]
        | succ k =>
          have hn : 0 < k+1 := Nat.succ_pos _
          have d := step_coeff H h i _ (by simp [logInput]) ih hn
          have l := inverseLog_coeff H h ((i:ℚ)+1) hn
          change ((i:ℚ)+1) * recursive s (i+1) (k+1) = _ at d
          rw [logInput,coeff_mk, div_eq_iff (by exact_mod_cast hn.ne' : ((k+1:ℕ):ℚ) ≠ 0)]
          apply mul_left_cancel₀ (by positivity : (i:ℚ)+1 ≠ 0)
          linear_combination d - l
      rw [Nat.cast_succ,ident,inverseLog_subst]
  refine ⟨hs, fun n hn => ?_⟩
  have step := step_coeff H h i _ (by simp [logInput]) hs hn
  rw [← scaled]
  simpa only [recursive, Nat.cast_mul, Nat.cast_succ] using step

theorem recursive_eq_c (s : Bool) {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    recursive s i n = c s i n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [c,eq_div_iff (by positivity)]
  simpa [mul_comm (recursive s (j+1) n)] using (closed_step s j).2 n hn

theorem recursive_coefficient_formula (s : Bool) {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    recursive s i n = coeff n (series s 1 ^ (i*n)) / i := by
  rw [recursive_eq_c s hi hn, coefficient_formula]

theorem recursive_integer (s : Bool) {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    ((recursive s i n).num : ℚ) = recursive s i n := by
  rw [recursive_eq_c s hi hn, c_integer s hi hn]

theorem tower_dvd_recursive {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (s : Bool)
    (m n r : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p:ℤ)^(3*r) ∣ (recursive s m (n*p^r)).num - (recursive s m (n*p^(r-1))).num := by
  have pp := (Fact.out : p.Prime).pos
  rw [recursive_eq_c s hm (by positivity),recursive_eq_c s hm (by positivity)]
  exact tower_dvd_iterate hp s m n r hm hn hr

#print axioms recursive_eq_c
#print axioms recursive_coefficient_formula
#print axioms recursive_integer
#print axioms tower_dvd_recursive

end AperyIterate
