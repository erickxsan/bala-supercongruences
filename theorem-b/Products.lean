import FactorPath
import Polylog
namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "L" => laurentRing p

private theorem tail_add (hp : 5≤p) (D E : ℕ → L) :
    tail hp 1 (by decide) (D+E)=tail hp 1 (by decide) D+tail hp 1 (by decide) E := by
  apply Subtype.ext
  ext n : 1
  change coeff n (tailSeries hp 1 _ (D+E))=coeff n (tailSeries hp 1 _ D+tailSeries hp 1 _ E)
  rw [map_add]
  cases n with
  | zero => simp only [tail_coeff_lt hp 1 _ _ 0 (by decide),add_zero]
  | succ n =>
    rw [tail_coeff_add,tail_coeff_add,tail_coeff_add,Pi.add_apply,mul_add]

private theorem tail_neg (hp : 5≤p) (D : ℕ → L) :
    tail hp 1 (by decide) (-D)= -tail hp 1 (by decide) D := by
  apply Subtype.ext
  ext n : 1
  change coeff n (tailSeries hp 1 _ (-D))=coeff n (-tailSeries hp 1 _ D)
  rw [map_neg]
  cases n with
  | zero => simp only [tail_coeff_lt hp 1 _ _ 0 (by decide),neg_zero]
  | succ n =>
    rw [tail_coeff_add,tail_coeff_add,Pi.neg_apply,mul_neg]

theorem eUnit_neg (hp : 5≤p) (x : L) : eUnit hp (-x)=(eUnit hp x)⁻¹ := Units.ext rfl

/-- Values at z, w=z^p and v=w exp(px), together with logarithmic
derivatives and the first three truncated polylogarithms. -/
structure Product (hp : 5≤p) (b x : L) where
  z : Lˣ
  w : Lˣ
  v : Lˣ
  g : L
  H : L
  T : L
  D : ℕ → L
  frob : eUnit hp g*w=z^p
  path : eUnit hp (term hp 1 (by decide) D x)*w=v
  mid : rate (w:L) ((p:L)*b*D 0)
  jets : ∀ n, diff (D n)=(p:L)*b*D (n+1)
  dH : diff H=g*b
  dT : diff T=H*b

namespace Product
variable {hp : 5≤p} {b x : laurentRing p}

def mul (f k : Product hp b x) : Product hp b x where
  z := f.z*k.z
  w := f.w*k.w
  v := f.v*k.v
  g := f.g+k.g
  H := f.H+k.H
  T := f.T+k.T
  D := f.D+k.D
  frob := by rw [eUnit_add,mul_pow,←f.frob,←k.frob]; ac_rfl
  path := by unfold term; rw [tail_add,map_add,eUnit_add,←f.path,←k.path]; ac_rfl
  mid := by simpa only [Units.val_mul,Pi.add_apply,mul_add] using rate_mul f.mid k.mid
  jets n := by rw [Pi.add_apply,Pi.add_apply,map_add,f.jets,k.jets,mul_add]
  dH := by rw [map_add,f.dH,k.dH,add_mul]
  dT := by rw [map_add,f.dT,k.dT,add_mul]

omit [Fact p.Prime] in
private theorem rate_inv (w : Lˣ) (d : L) (h : rate (w:L) d) : rate (↑w⁻¹:L) (-d) := by
  have eq := congrArg diff w.mul_inv
  change diff ((w:L)*(↑w⁻¹:L))=diff 1 at eq
  rw [show diff ((w:L)*(↑w⁻¹:L))=_ from euler_mul _ _,diff_one,show euler (w:L)=_ from h] at eq
  change diff (↑w⁻¹:L)=_
  apply w.isUnit.mul_left_cancel
  change (w:L)*euler (↑w⁻¹:L)=_
  linear_combination eq

def inv (f : Product hp b x) : Product hp b x where
  z := f.z⁻¹
  w := f.w⁻¹
  v := f.v⁻¹
  g := -f.g
  H := -f.H
  T := -f.T
  D := -f.D
  frob := by rw [eUnit_neg,inv_pow,←f.frob,mul_inv_rev]; ac_rfl
  path := by unfold term; rw [tail_neg,map_neg,eUnit_neg,←f.path,mul_inv_rev]; ac_rfl
  mid := by simpa only [Pi.neg_apply,mul_neg] using rate_inv f.w _ f.mid
  jets n := by rw [Pi.neg_apply,Pi.neg_apply,map_neg,f.jets,mul_neg]
  dH := by rw [map_neg,f.dH,neg_mul]
  dT := by rw [map_neg,f.dT,neg_mul]

end Product
end
end TheoremB.Dilog
