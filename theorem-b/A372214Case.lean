import Branch
noncomputable def TheoremB.sumA (G : PowerSeries ℤ) (N : ℕ) : ℤ := ∑ j ∈ Finset.range (N+1), PowerSeries.coeff j (G^N)
-- B3Main

open PowerSeries A372214.B3 A372214.Framing in
theorem TheoremB.a372214 : ∀ G : PowerSeries ℤ, G = 1 + 2 * X * G + X * G ^ 2 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (p : ℤ) ^ (3*k) ∣ TheoremB.sumA G (n*p^k) - TheoremB.sumA G (n*p^(k-1)) := by
  intro G hG p hprime hp n k hn hk
  letI : Fact p.Prime := ⟨hprime⟩
  let g := PowerSeries.map (Int.castRingHom ℤ_[p]) G
  have hg : g=1+2*X*g+X*g^2 := by
    simpa only [g,map_add,map_mul,map_pow,map_ofNat,map_one,map_X] using
      congrArg (PowerSeries.map (Int.castRingHom ℤ_[p])) hG
  have val (N : ℕ) : ((TheoremB.sumA G N : ℤ) : ℤ_[p])=coeff N (((plus*Z hp:(PowerSeries ℤ_[p])ˣ):PowerSeries ℤ_[p])^N) := by
    rw [←bridge hp g hg,TheoremB.sumA,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [g,←map_pow,coeff_map]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  let M := n*p^r
  have hM : 0<M := Nat.mul_pos hn (pow_pos hprime.pos _)
  have hN : n*p^(r+1)=p*M := by dsimp [M]; ring
  let δ := TheoremB.sumA G (n*p^(r+1))-TheoremB.sumA G M
  have hd : ((p*M:ℕ):ℤ_[p])^3 ∣ (δ:ℤ_[p]) := by
    rw [show (δ:ℤ_[p])=_ from Int.cast_sub ..,val,val,hN]
    exact cubic hp M hM
  let e := 3*(r+1)
  have he : (p:ℤ_[p])^e ∣ (δ:ℤ_[p]) := by
    apply dvd_trans _ hd
    refine ⟨(n:ℤ_[p])^3,?_⟩
    simp only [M,Nat.cast_mul,Nat.cast_pow,e]
    rw [Nat.mul_comm 3, pow_mul,pow_succ]
    ring
  have hz : PadicInt.toZModPow (p:=p) e (δ:ℤ_[p])=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact he
  rw [map_intCast] at hz
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd δ (p^e)).mp hz
  simpa only [Nat.succ_sub_one,Nat.cast_pow,M,e] using hdvd
