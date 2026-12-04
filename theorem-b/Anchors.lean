import Representation
namespace TheoremB
open PowerSeries A372214.Framing A372214.Cyclotomic
noncomputable section

def factor (a : ℕ) (ha : 0<a) : Sˣ := unitOne (1-X^a) (by simp [zero_pow ha.ne'])
theorem factor_ld (a : ℕ) (ha : 0<a) : HasLD (factor a ha : (PowerSeries ℤ)ˣ) (mk fun k => if 0<k ∧ a∣k then -(a:ℤ) else 0) := by
  let b : (PowerSeries ℤ) := mk fun k => if 0<k ∧ a∣k then -(a:ℤ) else 0
  have hb : HasLD (factor a ha) b := by
    change theta (1-X^a)=b*(1-X^a)
    ext k
    rw [coeff_theta,map_sub,mul_sub b,mul_one,map_sub,coeff_mul_X_pow']
    simp only [b,coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : a≤k
    · rw [if_pos h]
      have hk : 0<k := by omega
      have div : a∣k-a ↔ a∣k := Nat.dvd_sub_iff_left h dvd_rfl
      by_cases he : k=a
      · subst k; simp [ha,ha.ne']
      · have hk' : 0<k-a := by omega
        simp [hk, hk.ne', hk',he, div]
    · have hka : k≠a := by omega
      by_cases hk : k=0
      · simp [hk,ha.ne']
      · have hn : ¬a∣k := fun h' => h (Nat.le_of_dvd (by omega) h')
        simp [hk,hn,h,hka]
  exact hb


def factors (a b d : ℕ) (ha : 0<a) (hb : 0<b) (hd : 0<d) (i j k : ℕ) : Sˣ :=
  factor a ha^i*(factor b hb^j*factor d hd^k)⁻¹

private theorem factorization (c : ℤ) (u v : Sˣ)
    (h : (1+C (c-1)*X+X^2)*(v:S)=(u:S)*(1-X)) : phi c=u*v⁻¹ := by
  apply mul_right_cancel (b:=v)
  rw [mul_assoc,inv_mul_cancel,mul_one]
  apply Units.ext
  apply den.isUnit.mul_right_cancel
  change ((phi c:S)*(v:S))*(1-X)=(u:S)*(1-X)
  rw [mul_right_comm,phi_spec]; exact h

theorem phi_factors (c : ℤ) (hc : 0≤c ∧ c≤3) :
    phi c = match c with
      | 0 => factors 6 3 2 (by decide) (by decide) (by decide) 1 1 1
      | 1 => factors 4 2 1 (by decide) (by decide) (by decide) 1 1 1
      | 2 => factors 3 1 1 (by decide) (by decide) (by decide) 1 1 1
      | _ => factors 2 1 1 (by decide) (by decide) (by decide) 2 2 1 := by
  obtain ⟨h₁,h₂⟩ := hc
  interval_cases c <;> apply factorization <;> norm_num [factor] <;> ring

def Stable (p : ℕ) (U : Sˣ) : Prop := ∀ n, coeff (p*n) (ld U)=coeff n (ld U)

private theorem stable_factor (p a : ℕ) (ha : 0<a) (h : a.Coprime p) (hp : 0<p) :
    Stable p (factor a ha) := by
  intro n
  rw [←ld_unique_value _ (factor_ld a ha)]
  simp only [coeff_mk, h.dvd_mul_left]
  simp [Nat.mul_pos_iff_of_pos_left hp]

private theorem stable_factors (p a b d i j k : ℕ) (ha hb hd)
    (hpa : a.Coprime p) (hpb : b.Coprime p) (hpd : d.Coprime p) (hp : 0<p) :
    Stable p (factors a b d ha hb hd i j k) := by
  let u := factor a ha
  let v := factor b hb
  let w := factor d hd
  have hh := ((has_ld u).pow i).mul ((((has_ld v).pow j).mul ((has_ld w).pow k)).inv)
  intro n
  change coeff _ (ld (u^i*(v^j*w^k)⁻¹))=coeff n (ld (u^i*(v^j*w^k)⁻¹))
  rw [←ld_unique_value _ hh]
  have sc (l : ℕ) (F : S) : (l:S)*F=C (l:ℤ)*F := by simp
  simp only [map_add,map_neg,sc,coeff_C_mul,stable_factor p a ha hpa hp n,stable_factor p b hb hpb hp n,
    stable_factor p d hd hpd hp n,u,v,w]

theorem minus_anchor (c : ℤ) (hc : 0≤c ∧ c≤3) (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) (n : ℕ) :
    coeff (p*n) (K c) = coeff n (K c) := by
  have sm (k : ℕ) (hk : 0<k) (hkp : k<p) : k.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hh => (Nat.not_le_of_gt hkp) (Nat.le_of_dvd hk hh))).symm
  have h6 : Nat.Coprime 6 p := by
    change Nat.Coprime (2*3) p
    exact Nat.Coprime.mul_left (sm 2 (by decide) (by omega)) (sm 3 (by decide) (by omega))
  have h : Stable p (phi c) := by
    rw [phi_factors c hc]
    obtain ⟨hl,hu⟩ := hc
    interval_cases c <;> apply stable_factors <;> first | exact hp.pos | exact h6 | apply sm <;> omega
  simp only [K,map_sub,h n,coeff_one]
  simp [hp.ne_zero]

end
end TheoremB
