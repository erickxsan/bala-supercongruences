import Assembly

namespace TheoremB
open PowerSeries

theorem main (c : ℤ) (hc : -1≤c ∧ c≤3) (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (r : ℕ) (hr : 1≤r) (n : ℕ) (t : ℤ) :
    (p:ℤ)^(3*r) ∣ coeff (n*p^r) (K c*((R c^(t*p^r):Sˣ):S)) -
      coeff (n*p^(r-1)) (K c*((R c^(t*p^(r-1)):Sˣ):S)) := by
  by_cases h : c = -1
  · subst c
    simp [K_neg_one]
  · let : Fact p.Prime := ⟨hp⟩
    have ha : 0≤c ∧ c≤3 := by omega
    exact main_of_pure c ha p hp5 (Dilog.family_pure c ha hp5) r hr n t

theorem taylor (c : ℤ) (hc : -1≤c ∧ c≤3) (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (r : ℕ) (hr : 1≤r) (n : ℕ) (m : ℤ) :
    (p:ℤ)^(3*r) ∣ a c m (n*p^r)-a c m (n*p^(r-1)) := by
  rw [repr_taylor,repr_taylor]
  push_cast
  simpa only [mul_assoc] using main c hc p hp hp5 r hr n ((m+1)*n)

end TheoremB
