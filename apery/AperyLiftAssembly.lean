import AperyLiftApplication
import AperyLiftCombine

namespace AperyLiftAssembly
open Finset AperyLiftApplication AperyLiftModel AperyLiftPolynomial AperyLiftWeights AperyLiftSpecialization
open AperyLiftData AperyLiftTelescoping AperyLiftEvaluation AperyLiftLocal AperyReflection AperyEndpoint
open AperyContiguous AperyLiftDeformation AperyLiftCombine AperyLiftFactor AperyLiftEndpoints

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000 in
theorem evaluated (f : ModTwo p →+* R) (hp : 7≤p) (s w : R) (hs : s^5=0) (hw : AperyVariation.phi w=0)
    (h g : localRat p) (h2 : Hloc p 2=2*p*h) (h4 : Hloc p 4=4*p*g) :
    -(1-(p:R))^2*(deform w s (p-2)-(-3+5*(p:R))*deform w s (p-1)) =
      digit (p:R) s w (scalar f h) (scalar f (zloc p)) := by
  let m : R := p
  let V : Vars R := ⟨m,s,w,scalar f h,scalar f g,scalar f (zloc p)⟩
  have m2 : m^2=0 := by
    have z : (p:ModTwo p)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
    simpa only [m,map_natCast,map_zero,map_pow] using congrArg f z
  have valid : Valid V := ⟨m2,hs,hw⟩
  let n := p-2
  let N := n+1
  have pn : n+2=p := by dsimp [n]; omega
  have pN : N=p-1 := by dsimp [N,n]; omega
  have Nm : (N:R)+1=m := by rw [←Nat.cast_add_one,show N+1=p by omega]
  have nm : (n:R)+2=m := by simpa only [m,Nat.cast_add,Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → R) pn
  let x := model V.m V.s V.w V.h V.g V.z
  let I := inverseDen x.d x.e
  let L := inverseDen (x.a-x.d) (x.b-x.e)
  have jinv (i : ℕ) (hi : i<N) : (i+1:R)*J f i=1 := regular f (by omega)
  obtain ⟨da,db,dd,de⟩ := parameters_dvd V
  have hd (a b : R) (ha : s∣a) (hb : s∣b) (i : ℕ) (hi : i≤N) :
      den a b i*inverseDen a b i=1 := Ring.mul_inverse_cancel _ (den_regular hs ha hb i (J f)
        (fun j hj => jinv j (by omega)))
  have hi (i : ℕ) (le : i≤N) : den x.d x.e i*I i=1 := hd _ _ dd de i le
  have hl (i : ℕ) (le : i≤N) : den (x.a-x.d) (x.b-x.e) i*L i=1 :=
    hd _ _ (dvd_sub da dd) (dvd_sub db de) i le
  have i0 : I 0=1 := by simpa [den,AperyVariation.rising] using hi 0 (by omega)
  have eN : Even N := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  let G := pref N x.a x.b L
  let prev := pref n x.a x.b L
  let F := raw N x.a x.b I N
  let c := certificate m x.A' x.B x.d x.e
  have Ae : (n:R)+1+x.a=x.A' := by change _=m+x.a-1; rw [←nm]; ring
  have Be : (n:R)+1+x.b=x.B := by change _=m+x.b-1; rw [←nm]; ring
  have Aeq : m+x.a-1=x.A' := rfl
  have Beq : m+x.b-1=x.B := rfl
  have ge (y : R) (dy : s∣y) :
      block (J f) y N=gamma m V.h V.g y ∧ block (J f) (m+y) N=gamma m V.h V.g y := by
    rw [pN,add_comm m y]
    exact block_eval f hp h g h2 h4 y (fifth_of_dvd hs dy)
  obtain ⟨fg,fp,ff⟩ := factorial_endpoints n x.a x.b x.d x.e I L (J f) eN jinv (hi N le_rfl)
    (hl N le_rfl) (hl n (by dsimp [N]; omega))
  change G*(block (J f) (x.a-x.d) N*block (J f) (x.b-x.e) N)=block (J f) x.a N*block (J f) x.b N at fg
  rw [(ge _ (dvd_sub da dd)).1,(ge _ (dvd_sub db de)).1,(ge x.a da).1,(ge x.b db).1] at fg
  have gi : x.gd*invOne x.gd=1 := sub_eq_zero.mp (checks V valid 2 (by decide))
  have Gval : G=x.G := cancel_with_inverse fg gi
  change prev*(((N:R)+1+x.a-1)*((N:R)+1+x.b-1))= -G*_ at fp
  rw [Nm,Aeq,Beq] at fp
  have ai : (x.A'*x.B)*invOne (x.A'*x.B)=1 := sub_eq_zero.mp (checks V valid 1 (by decide))
  have prevVal : prev= -G*x.K*invOne (x.A'*x.B) := cancel_with_inverse fp ai
  change F*((2*((N:R)+1)+x.a-1)*(2*((N:R)+1)+x.b-1)*block (J f) x.d N*block (J f) x.e N)=((N:R)+1+x.a)*((N:R)+1+x.b)*block (J f) ((N:R)+1+x.a) N*block (J f) ((N:R)+1+x.b) N at ff
  rw [Nm,(ge x.d dd).1,(ge x.e de).1,(ge x.a da).2,(ge x.b db).2] at ff
  have fi : x.fd*invOne x.fd=1 := sub_eq_zero.mp (checks V valid 3 (by decide))
  have Fval : F=x.F := by
    change F=x.num*x.gam*invOne x.fd
    apply cancel_with_inverse _ fi
    change F*x.fd=x.num*gamma m V.h V.g x.a*gamma m V.h V.g x.b at ff
    exact ff.trans (mul_assoc ..)
  have h₂ : moment (J f) N 2=2*V.m*V.h := by
    rw [pN,moments,h2,map_mul,map_mul,map_natCast,map_ofNat]
  have hz : doubleMoment (J f) N=V.z := by rw [pN,doubles]
  obtain ⟨mainEq,auxEq⟩ := weighted f hp n pn V valid rfl h₂ hz I i0 hi
  let S := rawSum x.a x.b I N
  let T := ∑ i ∈ range N, divided N x.a x.b I (J f) i
  let D := prev*rawSum x.a x.b I n-x.bstar*(G*S)
  have eq := raw_boundary n x.a x.b x.d x.e x.bstar I L (J f)
    (fun i le => inverse_step _ _ I i (hi _ (by omega)) (hi _ (by omega)))
    (inverse_step _ _ L n (hl _ (by dsimp [N]; omega)) (hl N le_rfl)) jinv i0
  dsimp only at eq
  rw [nm,Ae,Be] at eq
  change (1-m)*c.det*D=(1-m)*(G*((-x.bstar*c.det-x.K*c.u)*S+x.K*c.l+
      x.K*(c.u-c.l-(m-1)*c.w)*F-x.K*c.rem*T)+prev*c.det) at eq
  obtain ⟨det,l0,w0,u0,j0⟩ := cramer V
  change x.det=c.det at det
  change x.l=c.l*x.di at l0
  change x.W=c.w*x.di at w0
  change x.u=c.u*x.di at u0
  change x.J=c.rem*x.di at j0
  have di : x.det*x.di=1 := sub_eq_zero.mp (checks V valid 0 (by decide))
  rw [det] at di
  change (-x.bstar-x.K*x.u)*S=(-x.bstar-x.K*x.u)*x.main at mainEq
  change x.K*x.J*T=x.K*x.J*x.aux at auxEq
  rw [u0] at mainEq
  rw [j0] at auxEq
  have answer := cancel_certificate m x.bstar x.K G prev D S T F c.det x.di c.u c.l c.w c.rem
    x.main x.aux (invOne (x.A'*x.B)) m2 di eq mainEq auxEq prevVal
  rw [←u0,←l0,←w0,←j0,Gval,Fval] at answer
  obtain ⟨pa,pb,pd,pe⟩ := coordinates V
  have rawY (i : ℕ) : deform w s i=pref i x.a x.b L * rawSum x.a x.b I i := by
    change deform V.w V.s i=_
    dsimp only [deform,L,I]
    rw [←pa,←pb,←pd,←pe]
  rw [←pN,rawY,rawY]
  change -(1-m)^2*D=_
  rw [answer]
  rw [neg_mul,pow_two]
  exact AperyLiftEvaluation.endpoint_jet V valid

#print axioms evaluated
end AperyLiftAssembly
