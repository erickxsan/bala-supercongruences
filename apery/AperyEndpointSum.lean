import AperyEndpointJet
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AperyEndpoint
open AperyVariation

variable {R : Type*} [CommRing R]

/-- h(k) and h(k+1) share the same denominator-cleared factor t(k). -/
theorem telescope (a b d e : R) (h t : ℕ → R) (m : ℕ)
    (hd : ∀ i < m, (i+1+d)*(i+1+e)*t i = h i)
    (hn : ∀ i < m, (i+a)*(i+b)*t i = h (i+1)) :
    K a b d e * Q a b d e * (∑ i ∈ Finset.range m, (i+2 : R)*t i) =
    A a b d e * (∑ i ∈ Finset.range m, h i) +
    B a b d e * (h m-h 0) + T a b d e * m * h m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => hd i (by omega)) (fun i hi => hn i (by omega))
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    have step := congrArg (fun x : R => x*t m) (partial_fractions a b d e (m : R))
    change K a b d e * Q a b d e * ((m : R)+2) * t m = _ at step
    linear_combination (norm := ring) prev + step +
      (A a b d e - B a b d e - T a b d e*m) * hd m (by omega) +
      (B a b d e + T a b d e*(m+1)) * hn m (by omega)

/-- Summing the rational certificate and eliminating both endpoint denominators. -/
theorem endpoint_eval (a b d e Y₁ Y₂ : R) (h t : ℕ → R) (m : ℕ)
    (idx : (m : R) = -1) (h0 : h 0 = 1)
    (hd : ∀ i < m, (i+1+d)*(i+1+e)*t i = h i)
    (hn : ∀ i < m, (i+a)*(i+b)*t i = h (i+1))
    (endh : E a b * h m = a*b)
    (end₁ : Y₁ = ∑ i ∈ Finset.range (m+1), h i)
    (end₂ : E a b * Y₂ = -K a b d e - E a b*K a b d e*(∑ i ∈ Finset.range m, (i+2 : R)*t i)) :
    E a b * Q a b d e * (3*Y₁+Y₂) =
      E a b * (3*Q a b d e-A a b d e)*(Y₁-1) +
      E a b * (3*Q a b d e-A a b d e+B a b d e) - Q a b d e*K a b d e +
      (A a b d e-B a b d e+T a b d e)*a*b := by
  have hs := telescope a b d e h t m hd hn
  rw [idx,h0] at hs
  rw [Finset.sum_range_succ] at end₁
  linear_combination (norm := ring) E a b*A a b d e*end₁ + Q a b d e*end₂ -
    E a b*hs + (A a b d e-B a b d e+T a b d e)*endh

theorem endpoint_jet (w s Y₁ Y₂ : R) (hw : phi w = 0) (hs : s^5 = 0)
    (h₃ : ∃ v, Y₁-1 = s^3*v) (h t : ℕ → R) (m : ℕ)
    (idx : (m : R) = -1) (h0 : h 0 = 1) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    (∀ i < m, (i+1+d)*(i+1+e)*t i = h i) →
    (∀ i < m, (i+a)*(i+b)*t i = h (i+1)) →
    E a b * h m = a*b →
    Y₁ = ∑ i ∈ Finset.range (m+1), h i →
    E a b * Y₂ = -K a b d e - E a b*K a b d e*(∑ i ∈ Finset.range m, (i+2 : R)*t i) →
    E a b*Q a b d e*(3*Y₁+Y₂-jet w s) = 0 := by
  intro a b d e hd hn endh end₁ end₂
  obtain ⟨u,hu⟩ := second_order w s hw
  obtain ⟨v,hv⟩ := h₃
  obtain ⟨g,hg⟩ := fourth_order w s hw
  change 3*Q a b d e-A a b d e = s^2*u at hu
  rw [hs,zero_mul] at hg
  have hx := endpoint_eval a b d e Y₁ Y₂ h t m idx h0 hd hn endh end₁ end₂
  have hz : E a b*(3*Q a b d e-A a b d e)*(Y₁-1)=0 := by
    rw [hu,hv,show E a b*(s^2*u)*(s^3*v) = s^5*(E a b*u*v) by ring,hs,zero_mul]
  rw [hz,zero_add] at hx
  dsimp only [a,b,d,e] at hx ⊢
  linear_combination (norm := ring) hx + hg

#print axioms endpoint_jet
end AperyEndpoint
