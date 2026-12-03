import AperyContiguousCert
import AperyContiguousSum
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace AperyInterior
open AperyVariation AperyContiguous AperyContiguousCert AperyPolynomialCheck AperyEndpoint PowerSeries
open scoped PowerSeries

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
variable {R : Type*} [CommRing R]

private theorem ev_map {S : Type*} [CommRing S] (f : S →+* R) (n k w s : S) (l : Poly) :
    f (ev n k w s l) = ev (f n) (f k) (f w) (f s) l := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [ev_cons,mon,map_add,map_mul,map_pow,map_intCast,ih]

private theorem U_origin (n w : R) : U n w 0 = 5*n^3*(n+1)^4 := by
  simp [U,p3,ev,mon]; ring

theorem scalar_jet_regular (f : F⟦X⟧ →+* R) (w : F) (hw : phi w=0) (hs : (f X)^5=0)
    (m : ℕ) (reg : ∀ j, 0 < j → j ≤ m+2 → (j:F) ≠ 0) (h5 : (5:F) ≠ 0) :
    let n : F := m+1
    let h0 := 5*n^5*(n+1)^6
    let q := n^2*(n+1)^4
    let β := 11*n*(n+1)+3
    let v := w^2+w^3
    let M := (10*v-10)*(n^2+(n+1)^2)*(n+1)^2+(10-15*v)*n^2*β
    let L := (10-15*v)*n^4-5*(n+1)^4
    let C' := f.comp (C (R:=F))
    C' (q*h0)*(C' ((n+1)^2)*f (Y w (m+2))-C' β*f (Y w (m+1))-C' (n^2)*f (Y w m)) +
      (C' (q*j3 n w 0)*(f X)^3+C' (h0*M)*(f X)^4)*f (Y w (m+1)) +
      (C' (q*k3 n w 0)*(f X)^3+C' (h0*L)*(f X)^4)*f (Y w m) = 0 := by
  intro n h0 q β v M L C'
  let N := C' n
  let W' := C' w
  let x := f X
  let a := qa (C w) X
  let b := qb (C w) X
  let d := qd (C w) X
  let e := qe (C w) X
  have ma : qa W' x = f a := by simp [a,W',x,C',qa]
  have mb : qb W' x = f b := by simp [b,W',x,C',qb]
  have md : qd W' x = f d := by simp [d,W',x,C',qd,qb]
  have me : qe W' x = f e := by simp [e,W',x,C',qe,qa]
  have hphi : phi W'=0 := by simpa only [W',phi,map_add,map_pow,map_one,map_zero] using congrArg C' hw
  have idx : (m+1:R)=N := by simp [N,n,C']
  let u := U N W' x
  let vv := V N W' x
  let ww := W N W' x
  let PP := fun k : R => c0 N W' x + c1 N W' x*k+c2 N W' x*(k*k)
  have cert (k : R) := wz_identity N k W' x hphi hs
  have inv (d e : F⟦X⟧) (hd : d.constantCoeff=0) (he : e.constantCoeff=0) (k : ℕ) (hk : k≤m+2) :
      den (f d) (f e) k * invD f d e k = 1 := by
    have fac : (k.factorial:F) ≠ 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ,Nat.cast_mul]
        exact mul_ne_zero (reg (k+1) (by omega) hk) (ih (by omega))
    have u : (den d e k).constantCoeff ≠ 0 := by
      simpa [den,const_rising d hd,const_rising e he] using mul_ne_zero fac fac
    simpa only [den,invD,map_mul,map_one,rising_map,map_add] using congrArg f (PowerSeries.mul_inv_cancel (den d e k) u)
  have hI (d e : F⟦X⟧) (hd : d.constantCoeff=0) (he : e.constantCoeff=0) (k : ℕ) (hk : k<m+2) :=
    inverse_step (f d) (f e) (invD f d e) k (inv d e hd he k (by omega)) (inv d e hd he (k+1) (by omega))
  have hd : d.constantCoeff=0 := by simp [d,qd,qb]
  have he : e.constantCoeff=0 := by simp [e,qe,qa]
  have ha : a.constantCoeff=0 := by simp [a,qa]
  have hb : b.constantCoeff=0 := by simp [b,qb]
  have rawrel := normal_relation m (f a) (f b) (f d) (f e) u vv ww
    (invD f d e) (invD f (a-d) (b-e)) PP (hI d e hd he)
    (by simpa only [map_sub] using hI (a-d) (b-e) (by simp [ha,hd]) (by simp [hb,he]))
    (fun k => by simpa only [idx,ma,mb,md,me,u,vv,ww,PP] using cert k)
  have Yeq (j : ℕ) : f (Y w j) = (-1 : R)^j*den (f a) (f b) j * invD f (a-d) (b-e) j *
      rawSum (f a) (f b) (invD f d e) j := by
    rw [mapped_Y]; dsimp only [rawSum,raw,bin,a,b,d,e]; simp only [mul_assoc]
  dsimp only at rawrel
  rw [← Yeq,← Yeq,← Yeq,idx] at rawrel
  let H := u*(N+1+f a-f d)*(N+1+f b-f e)*(N+f a-f d)*(N+f b-f e)
  let B := (N+1)*vv*(N+f a-f d)*(N+f b-f e)
  let D := N*(N+1)*ww
  change H*f (Y w (m+2))+B*f (Y w (m+1))+D*f (Y w m)=0 at rawrel
  have hn : n ≠ 0 := by simpa [n] using reg (m+1) (by omega) (by omega)
  have hn' : n+1 ≠ 0 := by simpa only [n,Nat.cast_add,Nat.cast_one] using reg (m+1+1) (by omega) (by omega)
  let NN := C n
  let HH := U NN (C w) X*(NN+1+a-d)*(NN+1+b-e)*(NN+a-d)*(NN+b-e)
  have hH : IsUnit HH := by
    rw [isUnit_iff_constantCoeff]
    simp only [HH,U,ev_map,map_mul,map_add,map_sub,map_one,map_zero,NN,constantCoeff_C,
      constantCoeff_X,ha,hb,hd,he,add_zero,sub_zero]
    change IsUnit (U n w 0*(n+1)*(n+1)*n*n)
    simp [U_origin,hn,hn',h5]
  have hh : f HH = H := by
    simp only [H,HH,u,U,ev_map,map_mul,map_add,map_sub,map_one,map_zero,NN,N,W',C',x,RingHom.comp_apply]
  have hunit : IsUnit H := hh ▸ hH.map f
  have mId := middle_identity N 0 W' x hphi hs
  have lId := lower_identity N 0 W' x hphi hs
  dsimp only at mId lId
  rw [ma,mb,md,me] at mId lId
  have jmap : j3 N W' x = C' (j3 n w 0) := by
    rw [j3, j3,ev_map,map_zero]; simp [p6,ev,mon,N,W']
  have kmap : k3 N W' x = C' (k3 n w 0) := by
    rw [k3, k3,ev_map,map_zero]; simp [p7,ev,mon,N,W']
  let S := f (Y w (m+2))
  let T := f (Y w (m+1))
  let Z' := f (Y w m)
  let den' := C' q
  let h₀ := C' h0
  let Mid := C' β
  have midEq : den'*h₀*((N+1)^2*B+Mid*H) =
      H*((C' (q*j3 n w 0))*x^3+C' (h0*M)*x^4) := by
    simpa only [den',h₀,Mid,q,h0,β,M,v,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,
      ← jmap,N,W',B,H,u,vv] using mId
  have lowEq : den'*h₀*((N+1)^2*D+N^2*H) =
      H*(C' (q*k3 n w 0)*x^3+C' (h0*L)*x^4) := by
    simpa only [den',h₀,q,h0,L,v,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,
      ← kmap,N,W',D,H,u,ww] using lId
  apply hunit.mul_right_injective
  simp only [mul_zero,map_mul,map_pow,map_add,map_one]
  change H*(den'*h₀*((N+1)^2*S-Mid*T-N^2*Z')+
      (den'*C' (j3 n w 0)*x^3+h₀*C' M*x^4)*T+
      (den'*C' (k3 n w 0)*x^3+h₀*C' L*x^4)*Z')=0
  simp only [map_mul] at midEq lowEq
  change H*S+B*T+D*Z'=0 at rawrel
  linear_combination (norm := ring) den'*h₀*(N+1)^2*rawrel - T*midEq - Z'*lowEq

theorem scalar_jet (f : F⟦X⟧ →+* R) (w : F) (hw : phi w=0) (hs : (f X)^5=0)
    (m : ℕ) (hm : m+2<p) (hp : 7 ≤ p) :
    let n : F := m+1
    let h0 := 5*n^5*(n+1)^6
    let q := n^2*(n+1)^4
    let β := 11*n*(n+1)+3
    let v := w^2+w^3
    let M := (10*v-10)*(n^2+(n+1)^2)*(n+1)^2+(10-15*v)*n^2*β
    let L := (10-15*v)*n^4-5*(n+1)^4
    let C' := f.comp (C (R:=F))
    C' (q*h0)*(C' ((n+1)^2)*f (Y w (m+2))-C' β*f (Y w (m+1))-C' (n^2)*f (Y w m)) +
      (C' (q*j3 n w 0)*(f X)^3+C' (h0*M)*(f X)^4)*f (Y w (m+1)) +
      (C' (q*k3 n w 0)*(f X)^3+C' (h0*L)*(f X)^4)*f (Y w m) = 0 := by
  have reg (j : ℕ) (pos : 0 < j) (h : j<p) : (j:F) ≠ 0 := fun eq =>
    (Nat.not_dvd_of_pos_of_lt pos h) ((CharP.cast_eq_zero_iff F p j).mp eq)
  exact scalar_jet_regular f w hw hs m (fun _ pos le => reg _ pos (le.trans_lt hm)) (reg 5 (by decide) (by omega))

#print axioms scalar_jet
end AperyInterior
