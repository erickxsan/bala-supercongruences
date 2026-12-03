import AperyJet
import Mathlib.Tactic

namespace AperyPolynomialCheck

structure Degree where
  n : ℕ
  k : ℕ
  w : ℕ
  s : ℕ
  deriving DecidableEq, Repr

abbrev Term := Degree × ℤ
abbrev Poly := List Term

variable {R : Type*} [CommRing R]

def mon (n k w s : R) (d : Degree) := n^d.n*k^d.k*w^d.w*s^d.s
def ev (n k w s : R) (p : Poly) := (p.map fun t => (t.2 : R)*mon n k w s t.1).sum

@[simp] theorem ev_nil (n k w s : R) : ev n k w s [] = 0 := rfl
theorem ev_cons (n k w s : R) (t : Term) (p : Poly) :
    ev n k w s (t::p) = (t.2 : R)*mon n k w s t.1 + ev n k w s p := rfl
theorem ev_add (n k w s : R) (p q : Poly) : ev n k w s (p++q) = ev n k w s p + ev n k w s q := by
  simp [ev,List.sum_append]

def neg (p : Poly) : Poly := p.map fun t => (t.1,-t.2)

theorem ev_neg (n k w s : R) (p : Poly) : ev n k w s (neg p) = -ev n k w s p := by
  induction p with
  | nil => simp [neg]
  | cons t p ih => simp only [neg,List.map_cons,ev_cons,Int.cast_neg,neg_mul,← ih,neg_add]

def single (i j u v : ℕ) (z : ℤ) : Poly := [(⟨i,j,u,v⟩,z)]

def reduced (i j u v : ℕ) (z : ℤ) : Poly :=
  if v ≥ 5 then [] else if u%5=4 then
    [(⟨i,j,0,v⟩,-z),(⟨i,j,1,v⟩,-z),(⟨i,j,2,v⟩,-z),(⟨i,j,3,v⟩,-z)]
  else single i j (u%5) v z

theorem ev_reduced (n k w s : R) (hw : AperyVariation.phi w=0) (hs : s^5=0) (i j u v : ℕ) (z : ℤ) :
    ev n k w s (reduced i j u v z) = (z : R)*n^i*k^j*w^u*s^v := by
  dsimp only [AperyVariation.phi] at hw
  have hw5 : w^5=1 := by linear_combination (w-1)*hw
  have hr : w^u=w^(u%5) := by
    calc
      _ = w^(u%5+5*(u/5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hw5,one_pow,mul_one]
  rw [hr]
  unfold reduced
  split_ifs with hv hu
  · rw [show v=5+(v-5) by omega,pow_add,hs,zero_mul,mul_zero,ev_nil]
  · rw [hu]
    simp only [ev_cons,ev_nil,mon,Int.cast_neg,pow_zero,pow_one]
    linear_combination (norm := ring) -((z : R)*n^i*k^j*s^v)*hw
  · simp [single,ev_cons,mon]
    ring

def termMul (a b : Term) := reduced (a.1.n+b.1.n) (a.1.k+b.1.k)
  (a.1.w+b.1.w) (a.1.s+b.1.s) (a.2*b.2)
def mul (p q : Poly) : Poly := p.flatMap fun t => q.flatMap fun u => termMul t u

theorem ev_mul (n k w s : R) (hw : AperyVariation.phi w=0) (hs : s^5=0) (p q : Poly) :
    ev n k w s (mul p q) = ev n k w s p * ev n k w s q := by
  have one (t : Term) (q : Poly) : ev n k w s (q.flatMap fun u => termMul t u) =
      ((t.2 : R)*mon n k w s t.1)*ev n k w s q := by
    induction q with
    | nil => simp
    | cons u q ih =>
      rw [List.flatMap_cons,ev_add,ih,ev_cons]
      simp only [termMul,ev_reduced n k w s hw hs,Int.cast_mul,pow_add,mon]
      ring
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    change ev n k w s ((q.flatMap fun u => termMul t u) ++ mul p q) = _
    rw [ev_add,one,ih,ev_cons,add_mul]

def insert (t : Term) : Poly → Poly
  | [] => [t]
  | u::p => if t.1=u.1 then (u.1,t.2+u.2)::p else u::insert t p

theorem ev_insert (n k w s : R) (t : Term) (p : Poly) :
    ev n k w s (insert t p) = (t.2 : R)*mon n k w s t.1 + ev n k w s p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    simp only [insert]
    split_ifs with h
    · simp only [ev_cons,Int.cast_add,h]; ring
    · rw [ev_cons,ev_cons,ih]; ring

def compress (p : Poly) := p.foldr insert []

theorem ev_compress (n k w s : R) (p : Poly) : ev n k w s (compress p) = ev n k w s p := by
  induction p with
  | nil => rfl
  | cons t p ih => change ev n k w s (insert t (compress p)) = _; rw [ev_insert,ih,ev_cons]

theorem zero_list (n k w s : R) (p : Poly) (h : p.all (fun t => t.2 == 0) = true) :
    ev n k w s p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [ev_cons,h.1,Int.cast_zero,zero_mul,ih h.2,zero_add]

private def key (t : Term) := ((t.1.n*32+t.1.k)*8+t.1.w)*8+t.1.s

private def scan (t : Term) : Poly → Bool
  | [] => t.2 == 0
  | u::l => if t.1=u.1 then scan (u.1,t.2+u.2) l else (t.2==0 && scan u l)

private theorem scan_sound (n k w s : R) (p : Poly) (t : Term) (h : scan t p = true) :
    ev n k w s (t::p)=0 := by
  induction p generalizing t with
  | nil =>
    have z : t.2=0 := beq_iff_eq.mp h
    rw [ev_cons,z,Int.cast_zero,zero_mul,ev_nil,zero_add]
  | cons u l ih =>
    simp only [scan] at h
    split_ifs at h with he
    · have g := ih (u.1,t.2+u.2) h
      simp only [ev_cons,Int.cast_add] at g ⊢
      rw [he]
      linear_combination g
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [ev_cons,h.1,Int.cast_zero,zero_mul,zero_add]
      exact ih _ h.2

private def buckets : ℕ → Poly → Bool
  | 0,l => scan (⟨0,0,0,0⟩,0) l
  | j+1,l => match l with
    | [] => true
    | _::_ => buckets j (l.filter fun t => (key t).testBit j) &&
        buckets j (l.filter fun t => !(key t).testBit j)

private theorem split_value (n k w s : R) (l : Poly) (f : Term → Bool) :
    ev n k w s l = ev n k w s (l.filter f)+ev n k w s (l.filter fun t => !(f t)) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    cases h : f t <;> simp [List.filter_cons,h,ev_cons,ih,add_assoc,add_left_comm,add_comm]

private theorem buckets_sound (n k w s : R) (j : ℕ) (l : Poly) (h : buckets j l=true) :
    ev n k w s l=0 := by
  induction j generalizing l with
  | zero =>
    have hh := scan_sound n k w s l _ h
    simpa only [ev_cons,Int.cast_zero,zero_mul,zero_add] using hh
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons t l =>
      simp only [buckets,Bool.and_eq_true] at h
      rw [split_value _ _ _ _ _ (fun t => (key t).testBit j),ih _ h.1,ih _ h.2,zero_add]

def check (p q : Poly) : Bool := buckets 17 (p++neg q)

theorem checked (p q : Poly) (h : check p q = true) (n k w s : R) :
    ev n k w s p = ev n k w s q := by
  have hz := buckets_sound n k w s _ _ h
  rw [ev_add,ev_neg] at hz
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz)

theorem checked_add (x y z : Poly) (h : check (x++y) z = true) (n k w s : R) :
    ev n k w s x + ev n k w s y = ev n k w s z :=
  (ev_add n k w s x y).symm.trans (checked _ _ h n k w s)

theorem checked_sub (x y z : Poly) (h : check (x++neg y) z = true) (n k w s : R) :
    ev n k w s x - ev n k w s y = ev n k w s z := by
  rw [sub_eq_add_neg,← ev_neg,← ev_add]
  exact checked _ _ h _ _ _ _

theorem checked_mul (x y z : Poly) (h : check (mul x y) z = true) (n k w s : R)
    (hw : AperyVariation.phi w = 0) (hs : s^5=0) :
    ev n k w s x * ev n k w s y = ev n k w s z :=
  (ev_mul n k w s hw hs x y).symm.trans (checked _ _ h n k w s)

theorem ev_without_k (p : Poly) (h : p.all (fun t => t.1.k == 0) = true) (n k w s : R) :
    ev n 0 w s p = ev n k w s p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp only [ev_cons,mon,h.1,pow_zero,ih h.2]

#print axioms checked
end AperyPolynomialCheck
