import AperySignedInputs
namespace AperyGauss
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

private theorem compose {r : ℕ} {a b c : ℚ} (h : Rel p r a b) (g : Rel p r b c) : Rel p r a c := by
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨v,hv,hc⟩ := g
  exact ⟨u+v+u*v,pDvdRat_add (pDvdRat_add hu hv) (pDvdRat_mono (by omega) (pDvdRat_mul hu hv)),
    by rw [eq,hc]; ring⟩

theorem step (x : ℤ) (k : ℕ) (hk : 0<k) :
    ((P x k:ℤ):ℚ) = (1+x/k)*((P x (k-1):ℤ):ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (P_step x hk)
  push_cast at h
  have hh : (k:ℚ)≠0 := by positivity
  field_simp
  linear_combination (norm := ring) h

private theorem omitted (x : ℤ) (r t j : ℕ) (hx : (p:ℤ)^r ∣ x) (hj : j<p) :
    Rel p r ((P x (p*t+j):ℤ):ℚ) ((P x (p*t):ℤ):ℚ) := by
  induction j with
  | zero => simpa using Rel.refl p r ((P x (p*t):ℤ):ℚ)
  | succ j ih =>
    have hi : 0<p*t+(j+1) := by omega
    have hpnd : ¬p∣p*t+(j+1) := by
      intro h
      have hh : p∣j+1 := (Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr h
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hj) hh
    apply compose _ (ih (by omega))
    refine ⟨(x:ℚ)/(p*t+(j+1):ℕ),?_,?_⟩
    · simpa only [div_eq_mul_inv,Nat.add_zero] using pDvdRat_mul (pDvdRat_of_int x hx)
        (pDvdRat_inv_nat hi ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpnd))
    · rw [step x _ hi,show p*t+(j+1)-1=p*t+j by omega,mul_comm]

theorem positive_factor (x : ℤ) (r : ℕ) (hx : (p:ℤ)^r ∣ x*p) (k : ℕ) :
    Rel p r ((P (x*p) (p*k):ℤ):ℚ) ((P x k:ℤ):ℚ) ∧
    (0<k → Rel p r ((P (x*p) (p*k-1):ℤ):ℚ) ((P x (k-1):ℤ):ℚ)) := by
  have pp := (Fact.out : p.Prime).pos
  induction k with
  | zero => simp [P,Rel.refl]
  | succ k ih =>
    have hbefore : Rel p r ((P (x*p) (p*(k+1)-1):ℤ):ℚ) ((P x k:ℤ):ℚ) := by
      have hh := omitted (x*p) r k (p-1) hx (by omega)
      rw [show p*(k+1)-1=p*k+(p-1) by rw [Nat.mul_succ]; omega]
      exact compose hh ih.1
    refine ⟨?_,fun _ => hbefore⟩
    rw [step (x*p) (p*(k+1)) (Nat.mul_pos pp (by omega)),step x (k+1) (by omega)]
    have rate : ((x*p:ℤ):ℚ)/(p*(k+1):ℕ) = (x:ℚ)/(k+1:ℕ) := by
      have pn : (p:ℚ)≠0 := by positivity
      push_cast
      field_simp
    rw [rate]
    exact hbefore.smul _

def row (s : Bool) (N j : ℕ) := N.choose j*(N-1).choose j*(if s then N+j-1 else N+j).choose j

theorem row_rat (s : Bool) (N j : ℕ) (hn : 0<N) (hj : 0<j) :
    (row s N j : ℚ) = -((N:ℚ)/j)*((P (-(N:ℤ)) (j-1):ℤ):ℚ)*((P (-(N:ℤ)) j:ℤ):ℚ)*
      (if s then (N:ℚ)/j*((P (N:ℤ) (j-1):ℤ):ℚ) else ((P (N:ℤ) j:ℤ):ℚ)) := by
  have e := congrArg (Int.cast : ℤ → ℚ) (E_mass_identity (N:ℤ) hj)
  simp only [E,Ring.choose_natCast,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at e
  have bid : (P (-(N:ℤ)) j:ℤ)=(-1)^j*((N-1).choose j:ℤ) := by
    rw [P,show -(N:ℤ)+j= -((N:ℤ)-j) by ring,Ring.choose_neg]
    change ((Int.negOnePow j : ℤˣ):ℤ)*Ring.choose _ j=_
    rw [Int.coe_negOnePow_natCast,show (N:ℤ)-j+j-1=↑(N-1:ℕ) by rw [Nat.cast_sub hn]; push_cast; ring,Ring.choose_natCast]
  have pos : (P (N:ℤ) j:ℤ)=(N+j).choose j := by rw [P,← Nat.cast_add,Ring.choose_natCast]
  have wt : (N:ℚ)*((P (N:ℤ) (j-1):ℤ):ℚ) = (j:ℚ)*((N+j-1).choose j:ℚ) := by
    have g := Nat.choose_succ_right_eq (N+j-1) (j-1)
    rw [Nat.sub_add_cancel hj,show N+j-1-(j-1)=N by omega] at g
    rw [P,← Nat.cast_add,Ring.choose_natCast,show N+(j-1)=N+j-1 by omega]
    exact_mod_cast (by simpa only [mul_comm] using g.symm : N*(N+j-1).choose (j-1)=j*(N+j-1).choose j)
  have jj : (j:ℚ)≠0 := by positivity
  have ss : ((-1:ℚ)^j)^2=1 := by rw [← pow_mul,pow_mul',neg_one_sq,one_pow]
  have hbase : -((N:ℚ)/j)*((P (-(N:ℤ)) (j-1):ℤ):ℚ)*((P (-(N:ℤ)) j:ℤ):ℚ) =
      (N.choose j:ℚ)*((N-1).choose j:ℚ) := by
    rw [bid]; push_cast; field_simp
    linear_combination (norm := ring) (-1:ℚ)^j*((N-1).choose j:ℚ)*(-e)+
      (j:ℚ)*(N.choose j:ℚ)*((N-1).choose j:ℚ)*ss
  rw [hbase]; cases s
  · simp [row,pos]
  · simp only [row,if_true,Nat.cast_mul]
    rw [show (N:ℚ)/j*((P (N:ℤ) (j-1):ℤ):ℚ)=((N+j-1).choose j:ℚ) by field_simp; linear_combination wt]

#print axioms positive_factor
end AperyGauss
