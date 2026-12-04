import Special
namespace TheoremB
open PowerSeries
noncomputable section

private theorem coeff_mul_small (F H : S) (i : ℕ) :
    coeff i (F*H)=∑ j ∈ Finset.range (i+1), coeff j F*coeff (i-j) H := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem a_initial : (a 2 1 0, a 2 1 1, a 2 1 2, a 2 1 3) = (1,4,40,487) := by
  let F : S := G 2
  have he : F=1+X*(2*F+F*F) := by
    change (G 2:S)=_; have h := G_equation 2; rw [map_ofNat] at h; linear_combination h
  have h0 := congrArg (coeff 0) he
  simp at h0
  have hrec (i : ℕ) : coeff (i+1) F = 2*coeff i F +
      ∑ j ∈ Finset.range (i+1), coeff j F * coeff (i-j) F := by
    have h := congrArg (coeff (i+1)) he
    rw [map_add,coeff_succ_X_mul] at h
    simpa only [map_add,coeff_one, Nat.add_one_ne_zero,if_false,zero_add,
      two_mul,map_add,coeff_mul_small] using h
  have f0 : coeff 0 F=1 := (coeff_zero_eq_constantCoeff_apply _).trans h0
  have f1 : coeff 1 F=3 := by simpa [Finset.sum_range_succ,f0,h0] using hrec 0
  have f2 : coeff 2 F=12 := by specialize hrec 1; norm_num [Finset.sum_range_succ,f0,h0,f1] at hrec; exact hrec
  have f3 : coeff 3 F=57 := by specialize hrec 2; norm_num [Finset.sum_range_succ,f0,h0,f1,f2] at hrec; exact hrec
  have val (N : ℕ) : a 2 1 N=∑ j ∈ Finset.range (N+1), coeff j (F^N) := by simp [a,F]
  norm_num [val,pow_succ,coeff_mul_small,Finset.sum_range_succ,f0,h0,f1,f2,f3]

end
end TheoremB



