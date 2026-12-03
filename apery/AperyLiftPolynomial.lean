import AperyPolynomialCheck

namespace AperyLiftPolynomial
open AperyVariation

structure Degree where
  m : ℕ := 0
  s : ℕ := 0
  w : ℕ := 0
  h : ℕ := 0
  g : ℕ := 0
  z : ℕ := 0
  deriving DecidableEq, Repr

abbrev Term := Degree × ℤ
abbrev Poly := List Term

structure Vars (R : Type*) where
  m : R
  s : R
  w : R
  h : R
  g : R
  z : R

variable {R : Type*} [CommRing R]

def basis (V : Vars R) (d : Degree) := V.m^d.m*V.s^d.s*V.w^d.w*V.h^d.h*V.g^d.g*V.z^d.z

def ev (V : Vars R) (l : Poly) := (l.map fun t => (t.2:R)*basis V t.1).sum

@[simp] theorem ev_nil (V : Vars R) : ev V []=0 := rfl
theorem ev_cons (V : Vars R) (t : Term) (l : Poly) :
    ev V (t::l)=(t.2:R)*basis V t.1+ev V l := rfl
theorem ev_append (V : Vars R) (a b : Poly) : ev V (a++b)=ev V a+ev V b := by simp [ev]

def insert (t : Term) : Poly → Poly
  | [] => [t]
  | v::l => if t.1=v.1 then (v.1,t.2+v.2)::l else v::insert t l

theorem ev_insert (V : Vars R) (t : Term) (l : Poly) :
    ev V (insert t l)=(t.2:R)*basis V t.1+ev V l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [insert]
    split_ifs with h
    · simp only [ev_cons,Int.cast_add,h]; ring
    · rw [ev_cons,ev_cons,ih]; ring

def compact (l : Poly) := (l.foldr insert []).filter fun t => t.2 != 0

theorem ev_compact (V : Vars R) (l : Poly) : ev V (compact l)=ev V l := by
  have filt (a : Poly) : ev V (a.filter fun t => t.2 != 0)=ev V a := by
    induction a with
    | nil => rfl
    | cons t a ih =>
      by_cases h : t.2=0 <;> simp [h,ev_cons,ih]
  rw [compact,filt]
  induction l with
  | nil => rfl
  | cons t a ih => simp only [List.foldr_cons,ev_insert,ih,ev_cons]

def reduced (d : Degree) (c : ℤ) : Poly :=
  if 2≤d.m ∨ 5≤d.s then [] else if d.w%5=4 then
    [({d with w:=0},-c),({d with w:=1},-c),({d with w:=2},-c),({d with w:=3},-c)]
  else [({d with w:=d.w%5},c)]

structure Valid (V : Vars R) : Prop where
  m2 : V.m^2=0
  s5 : V.s^5=0
  phi : phi V.w=0

theorem ev_reduced (V : Vars R) (H : Valid V) (d : Degree) (c : ℤ) :
    ev V (reduced d c)=(c:R)*basis V d := by
  have ph := H.phi
  unfold phi at ph
  have w5 : V.w^5=1 := by linear_combination (V.w-1)*ph
  have wr : V.w^d.w = V.w^(d.w%5) := by
    calc
      _ = V.w^(d.w%5+5*(d.w/5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,w5,one_pow,mul_one]
  unfold reduced
  split_ifs with h he
  · rcases h with hm|hs
    · simp [basis,show V.m^d.m=0 from pow_eq_zero_of_le hm H.m2]
    · simp [basis,show V.s^d.s=0 from pow_eq_zero_of_le hs H.s5]
  · simp only [ev_cons,ev_nil,basis,wr,he,Int.cast_neg,pow_zero,pow_one]
    linear_combination (norm := ring) -(c:R)*V.m^d.m*V.s^d.s*V.h^d.h*V.g^d.g*V.z^d.z*ph
  · simp [ev_cons,basis,wr]

def productDegree (a b : Degree) : Degree :=
  ⟨a.m+b.m,a.s+b.s,a.w+b.w,a.h+b.h,a.g+b.g,a.z+b.z⟩

def mul (a b : Poly) := compact (a.flatMap fun t => b.flatMap fun u =>
  reduced (productDegree t.1 u.1) (t.2*u.2))

theorem ev_mul (V : Vars R) (H : Valid V) (a b : Poly) :
    ev V (mul a b)=ev V a*ev V b := by
  let row (t : Term) (b : Poly) := b.flatMap fun u => reduced (productDegree t.1 u.1) (t.2*u.2)
  have one (t : Term) (b : Poly) : ev V (row t b)=(t.2:R)*basis V t.1*ev V b := by
    induction b with
    | nil => simp [row]
    | cons u b ih =>
      change ev V (reduced _ _ ++ row t b)=_
      rw [ev_append,ev_reduced V H,ih,ev_cons]
      simp only [productDegree,basis,pow_add,Int.cast_mul]; ring
  rw [mul,ev_compact]
  change ev V (a.flatMap (fun t => row t b))=_
  induction a with
  | nil => simp
  | cons t a ih => rw [List.flatMap_cons,ev_append,one,ih,ev_cons,add_mul]

inductive Expr where
  | const (c : ℤ)
  | mon (d : Degree)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving Inhabited

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨fun a => Expr.mul (.const (-1)) a⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance (n : ℕ) : OfNat Expr n := ⟨.const n⟩
instance : Pow Expr ℕ := ⟨fun a n => Nat.rec 1 (fun _ r => a*r) n⟩

def eval (V : Vars R) : Expr → R
  | .const c => c
  | .mon d => basis V d
  | .add a b => eval V a + eval V b
  | .mul a b => eval V a * eval V b

def expand : Expr → Poly
  | .const c => [(⟨0,0,0,0,0,0⟩,c)]
  | .mon d => [(d,1)]
  | .add a b => compact (expand a ++ expand b)
  | .mul a b => mul (expand a) (expand b)

theorem expand_sound (V : Vars R) (H : Valid V) (e : Expr) :
    ev V (expand e)=eval V e := by
  induction e with
  | const c => simp [expand,eval,ev_cons,basis]
  | mon d => simp [expand,eval,ev_cons]
  | add a b ha hb => simp [expand,eval,ev_compact,ev_append,ha,hb]
  | mul a b ha hb => simp [expand,eval,ev_mul V H,ha,hb]

theorem checked (V : Vars R) (H : Valid V) (a b : Expr)
    (ok : compact (expand (a-b)) = []) : eval V a=eval V b := by
  have hz := congrArg (ev V) ok
  rw [ev_compact,expand_sound V H,ev_nil] at hz
  change eval V a+((-1:ℤ):R)*eval V b=0 at hz
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)

end AperyLiftPolynomial
