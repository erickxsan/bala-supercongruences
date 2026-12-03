import AperyBilateralRec
namespace AperyReflection
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev ModTwo (p : ℕ) := ZMod (p^2)
def B2 (p : ℕ) (z : ℤ) : ModTwo p := bilateral z
def K {R : Type*} [CommRing R] (n : R) := 11*n*(n+1)+3

private theorem mod_rec (z : ℤ) :
    ((z:ModTwo p)+2)^2*B2 p (z+2)= K ((z:ModTwo p)+1)*B2 p (z+1)+
    ((z:ModTwo p)+1)^2*B2 p z := by
  have h := congrArg (Int.cast : ℤ → ModTwo p) (bilateral_rec z)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_one,Int.cast_ofNat] at h
  dsimp [B2,K]; linear_combination h

noncomputable def slope (p : ℕ) : ℕ → ModTwo p
  | 0 => 0
  | 1 => 5
  | k+2 =>
    (((k:ModTwo p)+2)^2)⁻¹*(K ((k:ModTwo p)+1)*slope p (k+1)+((k:ModTwo p)+1)^2*slope p k+
      11*(2*((k:ModTwo p)+1)+1)*B2 p (k+1:ℕ)+2*((k:ModTwo p)+1)*B2 p k-2*((k:ModTwo p)+2)*B2 p (k+2:ℕ))

private theorem square_zero (t : ℤ) : ((p:ModTwo p)*t)^2=0 := by
  rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]

theorem small_unit (n : ℕ) (hn : 0<n) (h : n<p) : IsUnit (n:ModTwo p) :=
  (ZMod.isUnit_iff_coprime n (p^2)).mpr (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hn h)).symm.pow_right 2)

theorem digit_transport (hp : 7≤p) (t : ℤ) (j : ℕ) (hj : j<p) :
    B2 p ((p:ℤ)*t+j)=B2 p t*(B2 p j+(p:ModTwo p)*t*slope p j) := by
  let x : ModTwo p := p*t
  let z : ℤ := p*t
  have zz : x^2=0 := square_zero t
  have zc : (z:ModTwo p)=x := by simp [z,x]
  have center : B2 p z=B2 p t := bilateral_scale hp t
  have B0 : B2 p 0=1 := by norm_num [B2,bilateral,BN]
  have B1 : B2 p 1=3 := by norm_num [B2,bilateral,BN,Finset.sum_range_succ,Nat.choose]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simpa [z,slope,B0] using center
    | 1 =>
      have h := mod_rec (p:=p) (z-1)
      rw [show z-1+2=z+1 by ring,show z-1+1=z by ring] at h
      simp only [Int.cast_sub,Int.cast_one,zc,sub_add_cancel] at h
      change B2 p (z+1)=B2 p t*(B2 p 1+x*slope p 1)
      rw [B1,slope,←center]
      let Y := B2 p (z+1)
      let V := B2 p z
      change (x-1+2)^2*Y=K x*V+x^2*B2 p (z-1) at h
      change Y=V*(3+x*5)
      dsimp only [K] at h
      linear_combination (norm := ring) (1-2*x)*h+
        (3*Y+2*x*Y-11*V-22*x*V+B2 p (z-1)-2*x*B2 p (z-1))*zz
    | k+2 =>
      let n : ModTwo p := k+1
      let a : ModTwo p := k+2
      let Y := B2 p (z+(k+2:ℕ))
      let V := B2 p t
      let b0 := B2 p (k:ℤ)
      let b1 := B2 p ((k+1:ℕ):ℤ)
      let b2 := B2 p ((k+2:ℕ):ℤ)
      have eq := mod_rec (p:=p) (z+k)
      rw [show z+k+2=z+(k+2:ℕ) by push_cast; ring,show z+k+1=z+(k+1:ℕ) by push_cast; ring] at eq
      change (↑(z+(k:ℤ))+2:ModTwo p)^2*Y =
        K (↑(z+(k:ℤ))+1:ModTwo p)*B2 p (z+(k+1:ℕ))+(↑(z+(k:ℤ))+1:ModTwo p)^2*B2 p (z+k) at eq
      rw [ih (k+1) (by omega) (by omega),ih k (by omega) (by omega)] at eq
      simp only [Int.cast_add,zc,Int.cast_natCast] at eq
      have ordinary : a^2*b2=K n*b1+n^2*b0 := by
        simpa only [a,n,b2,b1,b0,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Int.cast_natCast] using mod_rec (p:=p) (k:ℤ)
      have aa : IsUnit a := by simpa only [a,Nat.cast_add,Nat.cast_ofNat] using small_unit (k+2) (by omega) hj
      have slopeEq : a^2*slope p (k+2)=K n*slope p (k+1)+n^2*slope p k+
          11*(2*n+1)*b1+2*n*b0-2*a*b2 := by
        rw [slope]
        change a^2*((a^2)⁻¹*_)=_
        rw [←mul_assoc,ZMod.mul_inv_of_unit _ (aa.pow 2),one_mul]
      change Y=V*(b2+x*slope p (k+2))
      have lift : (a+x)^2*Y= (K n+11*(2*n+1)*x+11*x^2)*(V*(b1+x*slope p (k+1)))+
        (n+x)^2*(V*(b0+x*slope p k)) := by
        dsimp only [a,n,K,V,b1,b0,x,z,Y] at *; push_cast at *; linear_combination eq
      have predicted : (a+x)^2*(V*(b2+x*slope p (k+2))) =
        (K n+11*(2*n+1)*x+11*x^2)*(V*(b1+x*slope p (k+1)))+(n+x)^2*(V*(b0+x*slope p k)) := by
        linear_combination (norm := ring) V*ordinary+V*x*slopeEq+
          V*(b2+x*slope p (k+2)+2*a*slope p (k+2)-
            11*b1-11*x*slope p (k+1)-11*(2*n+1)*slope p (k+1)-b0-x*slope p k-2*n*slope p k)*zz
      have ax : IsUnit (a+x) := by
        apply isUnit_iff_exists_inv.mpr
        refine ⟨a⁻¹-x*(a⁻¹)^2,?_⟩
        have uni := ZMod.mul_inv_of_unit a aa
        linear_combination (norm := ring) (1-x*a⁻¹)*uni-(a⁻¹)^2*zz
      exact (ax.pow 2).mul_left_cancel (lift.trans predicted.symm)

#print axioms digit_transport
end AperyReflection

