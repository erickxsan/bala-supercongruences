import Transport
namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Cartier A372214.Primitive A372214.Framing A372214.Completion A372214.Taylor
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "L" => laurentRing p

theorem odd_input (T : Chart p) (b : PS p) (hb : theta T.z=b*T.z) :
    rescale (-1) b= -b := by
  have h := congrArg theta T.symmetry
  rw [theta_mul,←rescale_theta,hb,map_mul,theta_one] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    rescale (-1) b+b = (rescale (-1) b+b)*(rescale (-1) T.z*T.z) := by rw [T.symmetry,mul_one]
    _ = 0 := by linear_combination h

theorem odd_defect (T : Chart p) (hp : 5≤p) (b l : PS p) (hb : theta T.z=b*T.z)
    (hl : theta l=b-expand p (Fact.out : p.Prime).ne_zero b) (hz : constantCoeff l=0) :
    rescale (-1) l= -l := by
  let r := rescale (-1:ℤ_[p])
  have h : theta (r l+l)=0 := by
    rw [theta_add,←rescale_theta,hl,map_sub,rescale_expand hp,odd_input T b hb,map_neg]; ring
  have cc : constantCoeff (r l+l)=0 := by
    rw [map_add,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hz,add_zero]
  exact eq_neg_of_add_eq_zero_left (by simpa only [cc,map_zero] using theta_eq_zero h)

/-- Taking the odd part of the first primitive and the even part of the second
removes the integration constant without evaluating a Laurent constant term. -/
theorem descend (T : Chart p) (hp : 5≤p) (b l : PS p) (hb : theta T.z=b*T.z)
    (hl : theta l=b-expand p (Fact.out : p.Prime).ne_zero b) (hz : constantCoeff l=0)
    (F V : L) (hf : diff F=regular l)
    (hv : diff V=scalar (half hp)*(regular l)^2-F*(regular b-diff (regular l))) :
    ∃ A : PS p, constantCoeff A=0 ∧ theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      Integrable p (pureQ (half hp) b A) := by
  let c := half (p:=p) hp
  let P := regularPart F.property
  have hP : F=regular P := regular_of_derivative _ _ hf
  have dP : theta P=l := by apply regular_inj; rw [←euler_regular,←hP]; exact hf
  let B := expand p (Fact.out : p.Prime).ne_zero b
  let rhs := C c*l^2-P*B
  have hR : diff V=regular rhs := by
    rw [hv,show diff (regular l)=regular (theta l) from euler_regular l,hl,map_sub,sub_sub_cancel,hP]
    simp only [rhs,map_sub,map_mul,map_pow]; rfl
  let Q := regularPart V.property
  have hQ := regular_of_derivative V rhs hR
  have dQ : theta Q=rhs := by apply regular_inj; rw [←euler_regular,←hQ]; exact hR
  let r := rescale (-1:ℤ_[p])
  let A := C c*(P-r P)
  let U := C c*(Q+r Q)
  have hc : 2*C c=(1:PS p) := by simpa only [map_mul,map_ofNat,map_one] using congrArg (C (R:=ℤ_[p])) (half_spec (p:=p) hp)
  have hA : theta A=l := by
    change theta (C c*(P-r P))=l
    rw [theta_mul,theta_C,zero_mul,zero_add,theta_sub,←rescale_theta,dP,odd_defect T hp b l hb hl hz]
    linear_combination l*hc
  have rB : r B= -B := by
    change rescale (-1) (expand p _ b)=_
    rw [rescale_expand hp,odd_input T b hb,map_neg]
  have rC : r (C c)=C c := by
    ext i; simp [r,coeff_rescale,coeff_C]; split_ifs <;> simp_all
  have hU : theta U=C c*l^2-B*A := by
    change theta (C c*(Q+r Q))=_
    rw [theta_mul,theta_C,zero_mul,zero_add,theta_add,←rescale_theta,dQ]
    dsimp only [r] at rC rB
    simp only [rhs,map_sub,map_mul,map_pow,rC,rB,odd_defect T hp b l hb hl hz,A,r]
    linear_combination C c*l^2*hc
  refine ⟨A,?_,by rw [hA,hl],cut p U,?_⟩
  · change constantCoeff (C c*(P-r P))=0
    rw [map_mul,map_sub,←coeff_zero_eq_constantCoeff_apply (r P),coeff_rescale]; simp
  · unfold pureQ
    rw [hA]
    exact (second_to_cartier (Fact.out : p.Prime).ne_zero hU).symm

/-- The two differential identities required for descent, for arbitrary
cyclotomic factors. The logarithmic Taylor jet is indexed starting at zero. -/
theorem primitives (hp : 5≤p) (l b g H T : L) (D : ℕ → L)
    (hg : diff g=1-D 0*b) (hH : diff H=g*b) (hT : diff T=H*b)
    (hD : ∀ n, diff (D n)=(p:L)*b*D (n+1))
    (hpath : term hp 1 (by decide) D (-l)=g) :
    ∃ F V : L, diff F=l ∧ diff V=scalar (half hp)*l^2-F*(b-diff l) := by
  let S := term hp 2 (by decide) D (-l)
  let U := term hp 3 (by decide) D (-l)
  obtain ⟨hs,hu⟩ := tail_identities hp D l b g (half hp) (half_spec hp) hD hpath
  have two := congrArg (scalar (p:=p)) (half_spec (p:=p) hp)
  rw [map_mul,map_ofNat,map_one] at two
  have prod (x y : L) : diff (x*y)=diff x*y+x*diff y := euler_mul .. 
  refine ⟨l*g-H+S,T-l*H+scalar (half hp)*l^2*g-U,?_,?_⟩
  · simp only [S,map_add,map_sub,prod,hg,hH,hs]; ring
  · simp only [U,S,map_sub,map_add,hT,hH,hg,hu,pow_two l,prod,diff_scalar]
    linear_combination l*g*diff l*two

end
end TheoremB.Dilog
