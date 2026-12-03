import AperyContiguousData
import AperyContiguous
namespace AperyContiguousCert
open AperyVariation AperyPolynomialCheck
variable {R : Type*} [CommRing R]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def c0 (n w s : R) := ev n 0 w s p0

def c1 (n w s : R) := ev n 0 w s p1

def c2 (n w s : R) := ev n 0 w s p2

def U (n w s : R) := ev n 0 w s p3

def V (n w s : R) := ev n 0 w s p4

def W (n w s : R) := ev n 0 w s p5

def j3 (n w s : R) := ev n 0 w s p6

def k3 (n w s : R) := ev n 0 w s p7

theorem wz_identity (n k w s : R) (hw : phi w=0) (hs : s^5=0) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    let P := fun t : R => c0 n w s+c1 n w s*t+c2 n w s*(t*t)
    AperyContiguous.D n a b k*P (k+1)-AperyContiguous.Bden d e k*P k =
    U n w s*AperyContiguous.top n a b k + V n w s*AperyContiguous.D n a b k+
    W n w s*AperyContiguous.bottom n k := by
  have leaf_n : n = ev n k w s p8 := by simp [p8,ev,mon]
  have leaf_k : k = ev n k w s p9 := by simp [p9,ev,mon]
  have leaf_w : w = ev n k w s p10 := by simp [p10,ev,mon]
  have leaf_s : s = ev n k w s p11 := by simp [p11,ev,mon]
  let x0 : R := w*w
  have hx0 : x0 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x1 : R := w-x0
  have hx1 : x1 = ev n k w s p13 :=
    (congrArg₂ (· - ·) leaf_w hx0).trans
      (checked_sub p10 p12 p13 check1 n k w s)
  let x2 : R := s*x1
  have hx2 : x2 = ev n k w s p14 :=
    (congrArg₂ (· * ·) leaf_s hx1).trans
      (checked_mul p11 p13 p14 check2 n k w s hw hs)
  let x3 : R := w*w
  have hx3 : x3 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x4 : R := x3*w
  have hx4 : x4 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx3 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x5 : R := x4*w
  have hx5 : x5 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx4 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x6 : R := w*w
  have hx6 : x6 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x7 : R := x6*w
  have hx7 : x7 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx6 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x8 : R := x5-x7
  have hx8 : x8 = ev n k w s p17 :=
    (congrArg₂ (· - ·) hx5 hx7).trans
      (checked_sub p16 p15 p17 check5 n k w s)
  let x9 : R := s*x8
  have hx9 : x9 = ev n k w s p18 :=
    (congrArg₂ (· * ·) leaf_s hx8).trans
      (checked_mul p11 p17 p18 check6 n k w s hw hs)
  let x10 : R := w*w
  have hx10 : x10 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x11 : R := w*w
  have hx11 : x11 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x12 : R := x11*w
  have hx12 : x12 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx11 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x13 : R := x12*w
  have hx13 : x13 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx12 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x14 : R := x10-x13
  have hx14 : x14 = ev n k w s p19 :=
    (congrArg₂ (· - ·) hx10 hx13).trans
      (checked_sub p12 p16 p19 check7 n k w s)
  let x15 : R := s*x14
  have hx15 : x15 = ev n k w s p20 :=
    (congrArg₂ (· * ·) leaf_s hx14).trans
      (checked_mul p11 p19 p20 check8 n k w s hw hs)
  let x16 : R := x9-x15
  have hx16 : x16 = ev n k w s p21 :=
    (congrArg₂ (· - ·) hx9 hx15).trans
      (checked_sub p18 p20 p21 check9 n k w s)
  let x17 : R := w*w
  have hx17 : x17 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x18 : R := x17*w
  have hx18 : x18 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx17 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x19 : R := x18-w
  have hx19 : x19 = ev n k w s p22 :=
    (congrArg₂ (· - ·) hx18 leaf_w).trans
      (checked_sub p15 p10 p22 check10 n k w s)
  let x20 : R := s*x19
  have hx20 : x20 = ev n k w s p23 :=
    (congrArg₂ (· * ·) leaf_s hx19).trans
      (checked_mul p11 p22 p23 check11 n k w s hw hs)
  let x21 : R := x2-x20
  have hx21 : x21 = ev n k w s p24 :=
    (congrArg₂ (· - ·) hx2 hx20).trans
      (checked_sub p14 p23 p24 check12 n k w s)
  have leaf_c0 : (c0 n w s) = ev n k w s p0 := ev_without_k _ (by decide) _ _ _ _
  have leaf_c1 : (c1 n w s) = ev n k w s p1 := ev_without_k _ (by decide) _ _ _ _
  have leaf_c2 : (c2 n w s) = ev n k w s p2 := ev_without_k _ (by decide) _ _ _ _
  have leaf_U : (U n w s) = ev n k w s p3 := ev_without_k _ (by decide) _ _ _ _
  have leaf_V : (V n w s) = ev n k w s p4 := ev_without_k _ (by decide) _ _ _ _
  have leaf_W : (W n w s) = ev n k w s p5 := ev_without_k _ (by decide) _ _ _ _
  let x22 : R := k-n
  have hx22 : x22 = ev n k w s p25 :=
    (congrArg₂ (· - ·) leaf_k leaf_n).trans
      (checked_sub p9 p8 p25 check13 n k w s)
  have leaf_lit1 : 1 = ev n k w s p26 := by simp [p26,ev,mon]
  let x23 : R := x22-1
  have hx23 : x23 = ev n k w s p27 :=
    (congrArg₂ (· - ·) hx22 leaf_lit1).trans
      (checked_sub p25 p26 p27 check14 n k w s)
  let x24 : R := k+n
  have hx24 : x24 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x25 : R := x24+x2
  have hx25 : x25 = ev n k w s p29 :=
    (congrArg₂ (· + ·) hx24 hx2).trans
      (checked_add p28 p14 p29 check16 n k w s)
  let x26 : R := x23*x25
  have hx26 : x26 = ev n k w s p30 :=
    (congrArg₂ (· * ·) hx23 hx25).trans
      (checked_mul p27 p29 p30 check17 n k w s hw hs)
  let x27 : R := k+n
  have hx27 : x27 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x28 : R := x27+x9
  have hx28 : x28 = ev n k w s p31 :=
    (congrArg₂ (· + ·) hx27 hx9).trans
      (checked_add p28 p18 p31 check18 n k w s)
  let x29 : R := x26*x28
  have hx29 : x29 = ev n k w s p32 :=
    (congrArg₂ (· * ·) hx26 hx28).trans
      (checked_mul p30 p31 p32 check19 n k w s hw hs)
  let x30 : R := k+x16
  have hx30 : x30 = ev n k w s p33 :=
    (congrArg₂ (· + ·) leaf_k hx16).trans
      (checked_add p9 p21 p33 check20 n k w s)
  let x31 : R := k*x30
  have hx31 : x31 = ev n k w s p34 :=
    (congrArg₂ (· * ·) leaf_k hx30).trans
      (checked_mul p9 p33 p34 check21 n k w s hw hs)
  let x32 : R := k+x21
  have hx32 : x32 = ev n k w s p35 :=
    (congrArg₂ (· + ·) leaf_k hx21).trans
      (checked_add p9 p24 p35 check22 n k w s)
  let x33 : R := x31*x32
  have hx33 : x33 = ev n k w s p36 :=
    (congrArg₂ (· * ·) hx31 hx32).trans
      (checked_mul p34 p35 p36 check23 n k w s hw hs)
  let x34 : R := k+n
  have hx34 : x34 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x35 : R := x34+1
  have hx35 : x35 = ev n k w s p37 :=
    (congrArg₂ (· + ·) hx34 leaf_lit1).trans
      (checked_add p28 p26 p37 check24 n k w s)
  let x36 : R := x35+x2
  have hx36 : x36 = ev n k w s p38 :=
    (congrArg₂ (· + ·) hx35 hx2).trans
      (checked_add p37 p14 p38 check25 n k w s)
  let x37 : R := k+n
  have hx37 : x37 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x38 : R := x37+1
  have hx38 : x38 = ev n k w s p37 :=
    (congrArg₂ (· + ·) hx37 leaf_lit1).trans
      (checked_add p28 p26 p37 check24 n k w s)
  let x39 : R := x38+x9
  have hx39 : x39 = ev n k w s p39 :=
    (congrArg₂ (· + ·) hx38 hx9).trans
      (checked_add p37 p18 p39 check26 n k w s)
  let x40 : R := x36*x39
  have hx40 : x40 = ev n k w s p40 :=
    (congrArg₂ (· * ·) hx36 hx39).trans
      (checked_mul p38 p39 p40 check27 n k w s hw hs)
  let x41 : R := k+n
  have hx41 : x41 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x42 : R := x41+x2
  have hx42 : x42 = ev n k w s p29 :=
    (congrArg₂ (· + ·) hx41 hx2).trans
      (checked_add p28 p14 p29 check16 n k w s)
  let x43 : R := x40*x42
  have hx43 : x43 = ev n k w s p41 :=
    (congrArg₂ (· * ·) hx40 hx42).trans
      (checked_mul p40 p29 p41 check28 n k w s hw hs)
  let x44 : R := k+n
  have hx44 : x44 = ev n k w s p28 :=
    (congrArg₂ (· + ·) leaf_k leaf_n).trans
      (checked_add p9 p8 p28 check15 n k w s)
  let x45 : R := x44+x9
  have hx45 : x45 = ev n k w s p31 :=
    (congrArg₂ (· + ·) hx44 hx9).trans
      (checked_add p28 p18 p31 check18 n k w s)
  let x46 : R := x43*x45
  have hx46 : x46 = ev n k w s p42 :=
    (congrArg₂ (· * ·) hx43 hx45).trans
      (checked_mul p41 p31 p42 check29 n k w s hw hs)
  let x47 : R := k-n
  have hx47 : x47 = ev n k w s p25 :=
    (congrArg₂ (· - ·) leaf_k leaf_n).trans
      (checked_sub p9 p8 p25 check13 n k w s)
  let x48 : R := k-n
  have hx48 : x48 = ev n k w s p25 :=
    (congrArg₂ (· - ·) leaf_k leaf_n).trans
      (checked_sub p9 p8 p25 check13 n k w s)
  let x49 : R := x48-1
  have hx49 : x49 = ev n k w s p27 :=
    (congrArg₂ (· - ·) hx48 leaf_lit1).trans
      (checked_sub p25 p26 p27 check14 n k w s)
  let x50 : R := x47*x49
  have hx50 : x50 = ev n k w s p43 :=
    (congrArg₂ (· * ·) hx47 hx49).trans
      (checked_mul p25 p27 p43 check30 n k w s hw hs)
  let x51 : R := k+1
  have hx51 : x51 = ev n k w s p44 :=
    (congrArg₂ (· + ·) leaf_k leaf_lit1).trans
      (checked_add p9 p26 p44 check31 n k w s)
  let x52 : R := (c1 n w s)*x51
  have hx52 : x52 = ev n k w s p45 :=
    (congrArg₂ (· * ·) leaf_c1 hx51).trans
      (checked_mul p1 p44 p45 check32 n k w s hw hs)
  let x53 : R := (c0 n w s)+x52
  have hx53 : x53 = ev n k w s p46 :=
    (congrArg₂ (· + ·) leaf_c0 hx52).trans
      (checked_add p0 p45 p46 check33 n k w s)
  let x54 : R := x51*x51
  have hx54 : x54 = ev n k w s p47 :=
    (congrArg₂ (· * ·) hx51 hx51).trans
      (checked_mul p44 p44 p47 check34 n k w s hw hs)
  let x55 : R := (c2 n w s)*x54
  have hx55 : x55 = ev n k w s p48 :=
    (congrArg₂ (· * ·) leaf_c2 hx54).trans
      (checked_mul p2 p47 p48 check35 n k w s hw hs)
  let x56 : R := x53+x55
  have hx56 : x56 = ev n k w s p49 :=
    (congrArg₂ (· + ·) hx53 hx55).trans
      (checked_add p46 p48 p49 check36 n k w s)
  let x57 : R := x29*x56
  have hx57 : x57 = ev n k w s p50 :=
    (congrArg₂ (· * ·) hx29 hx56).trans
      (checked_mul p32 p49 p50 check37 n k w s hw hs)
  let x58 : R := (c1 n w s)*k
  have hx58 : x58 = ev n k w s p51 :=
    (congrArg₂ (· * ·) leaf_c1 leaf_k).trans
      (checked_mul p1 p9 p51 check38 n k w s hw hs)
  let x59 : R := (c0 n w s)+x58
  have hx59 : x59 = ev n k w s p52 :=
    (congrArg₂ (· + ·) leaf_c0 hx58).trans
      (checked_add p0 p51 p52 check39 n k w s)
  let x60 : R := k*k
  have hx60 : x60 = ev n k w s p53 :=
    (congrArg₂ (· * ·) leaf_k leaf_k).trans
      (checked_mul p9 p9 p53 check40 n k w s hw hs)
  let x61 : R := (c2 n w s)*x60
  have hx61 : x61 = ev n k w s p54 :=
    (congrArg₂ (· * ·) leaf_c2 hx60).trans
      (checked_mul p2 p53 p54 check41 n k w s hw hs)
  let x62 : R := x59+x61
  have hx62 : x62 = ev n k w s p55 :=
    (congrArg₂ (· + ·) hx59 hx61).trans
      (checked_add p52 p54 p55 check42 n k w s)
  let x63 : R := x33*x62
  have hx63 : x63 = ev n k w s p56 :=
    (congrArg₂ (· * ·) hx33 hx62).trans
      (checked_mul p36 p55 p56 check43 n k w s hw hs)
  let x64 : R := x57-x63
  have hx64 : x64 = ev n k w s p57 :=
    (congrArg₂ (· - ·) hx57 hx63).trans
      (checked_sub p50 p56 p57 check44 n k w s)
  let x65 : R := (U n w s)*x46
  have hx65 : x65 = ev n k w s p58 :=
    (congrArg₂ (· * ·) leaf_U hx46).trans
      (checked_mul p3 p42 p58 check45 n k w s hw hs)
  let x66 : R := (V n w s)*x29
  have hx66 : x66 = ev n k w s p59 :=
    (congrArg₂ (· * ·) leaf_V hx29).trans
      (checked_mul p4 p32 p59 check46 n k w s hw hs)
  let x67 : R := x65+x66
  have hx67 : x67 = ev n k w s p60 :=
    (congrArg₂ (· + ·) hx65 hx66).trans
      (checked_add p58 p59 p60 check47 n k w s)
  let x68 : R := (W n w s)*x50
  have hx68 : x68 = ev n k w s p61 :=
    (congrArg₂ (· * ·) leaf_W hx50).trans
      (checked_mul p5 p43 p61 check48 n k w s hw hs)
  let x69 : R := x67+x68
  have hx69 : x69 = ev n k w s p57 :=
    (congrArg₂ (· + ·) hx67 hx68).trans
      (checked_add p60 p61 p57 check49 n k w s)
  have result := hx64.trans hx69.symm
  simp only [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31,x32,x33,x34,x35,x36,x37,x38,x39,x40,x41,x42,x43,x44,x45,x46,x47,x48,x49,x50,x51,x52,x53,x54,x55,x56,x57,x58,x59,x60,x61,x62,x63,x64,x65,x66,x67,x68,x69] at result
  dsimp only [qa,qb,qd,qe,AperyContiguous.D,AperyContiguous.Bden,AperyContiguous.top,AperyContiguous.bottom]
  linear_combination (norm := ring) result

theorem middle_identity (n k w s : R) (hw : phi w=0) (hs : s^5=0) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    let h := U n w s*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)
    let h0 := 5*n^5*(n+1)^6
    let den := n^2*(n+1)^4
    den*h0*((n+1)^2*((n+1)*V n w s*(n+a-d)*(n+b-e))+(11*n*(n+1)+3)*h) = h*(den*j3 n w s*s^3+h0*((10*(w^2+w^3)-10)*(n^2+(n+1)^2)*(n+1)^2+(10-15*(w^2+w^3))*n^2*(11*n*(n+1)+3))*s^4) := by
  have leaf_n : n = ev n k w s p8 := by simp [p8,ev,mon]
  have leaf_k : k = ev n k w s p9 := by simp [p9,ev,mon]
  have leaf_w : w = ev n k w s p10 := by simp [p10,ev,mon]
  have leaf_s : s = ev n k w s p11 := by simp [p11,ev,mon]
  let x70 : R := w*w
  have hx70 : x70 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x71 : R := w-x70
  have hx71 : x71 = ev n k w s p13 :=
    (congrArg₂ (· - ·) leaf_w hx70).trans
      (checked_sub p10 p12 p13 check1 n k w s)
  let x72 : R := s*x71
  have hx72 : x72 = ev n k w s p14 :=
    (congrArg₂ (· * ·) leaf_s hx71).trans
      (checked_mul p11 p13 p14 check2 n k w s hw hs)
  let x73 : R := w*w
  have hx73 : x73 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x74 : R := x73*w
  have hx74 : x74 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx73 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x75 : R := x74*w
  have hx75 : x75 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx74 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x76 : R := w*w
  have hx76 : x76 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x77 : R := x76*w
  have hx77 : x77 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx76 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x78 : R := x75-x77
  have hx78 : x78 = ev n k w s p17 :=
    (congrArg₂ (· - ·) hx75 hx77).trans
      (checked_sub p16 p15 p17 check5 n k w s)
  let x79 : R := s*x78
  have hx79 : x79 = ev n k w s p18 :=
    (congrArg₂ (· * ·) leaf_s hx78).trans
      (checked_mul p11 p17 p18 check6 n k w s hw hs)
  let x80 : R := w*w
  have hx80 : x80 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x81 : R := w*w
  have hx81 : x81 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x82 : R := x81*w
  have hx82 : x82 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx81 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x83 : R := x82*w
  have hx83 : x83 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx82 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x84 : R := x80-x83
  have hx84 : x84 = ev n k w s p19 :=
    (congrArg₂ (· - ·) hx80 hx83).trans
      (checked_sub p12 p16 p19 check7 n k w s)
  let x85 : R := s*x84
  have hx85 : x85 = ev n k w s p20 :=
    (congrArg₂ (· * ·) leaf_s hx84).trans
      (checked_mul p11 p19 p20 check8 n k w s hw hs)
  let x86 : R := x79-x85
  have hx86 : x86 = ev n k w s p21 :=
    (congrArg₂ (· - ·) hx79 hx85).trans
      (checked_sub p18 p20 p21 check9 n k w s)
  let x87 : R := w*w
  have hx87 : x87 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x88 : R := x87*w
  have hx88 : x88 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx87 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x89 : R := x88-w
  have hx89 : x89 = ev n k w s p22 :=
    (congrArg₂ (· - ·) hx88 leaf_w).trans
      (checked_sub p15 p10 p22 check10 n k w s)
  let x90 : R := s*x89
  have hx90 : x90 = ev n k w s p23 :=
    (congrArg₂ (· * ·) leaf_s hx89).trans
      (checked_mul p11 p22 p23 check11 n k w s hw hs)
  let x91 : R := x72-x90
  have hx91 : x91 = ev n k w s p24 :=
    (congrArg₂ (· - ·) hx72 hx90).trans
      (checked_sub p14 p23 p24 check12 n k w s)
  have leaf_U : (U n w s) = ev n k w s p3 := ev_without_k _ (by decide) _ _ _ _
  have leaf_V : (V n w s) = ev n k w s p4 := ev_without_k _ (by decide) _ _ _ _
  have leaf_W : (W n w s) = ev n k w s p5 := ev_without_k _ (by decide) _ _ _ _
  have leaf_lit10 : 10 = ev n k w s p62 := by simp [p62,ev,mon]
  let x92 : R := w*w
  have hx92 : x92 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x93 : R := w*w
  have hx93 : x93 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x94 : R := x93*w
  have hx94 : x94 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx93 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x95 : R := x92+x94
  have hx95 : x95 = ev n k w s p63 :=
    (congrArg₂ (· + ·) hx92 hx94).trans
      (checked_add p12 p15 p63 check50 n k w s)
  have leaf_lit15 : 15 = ev n k w s p64 := by simp [p64,ev,mon]
  let x96 : R := x95*15
  have hx96 : x96 = ev n k w s p65 :=
    (congrArg₂ (· * ·) hx95 leaf_lit15).trans
      (checked_mul p63 p64 p65 check51 n k w s hw hs)
  let x97 : R := 10-x96
  have hx97 : x97 = ev n k w s p66 :=
    (congrArg₂ (· - ·) leaf_lit10 hx96).trans
      (checked_sub p62 p65 p66 check52 n k w s)
  let x98 : R := w*w
  have hx98 : x98 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x99 : R := w*w
  have hx99 : x99 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x100 : R := x99*w
  have hx100 : x100 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx99 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x101 : R := x98+x100
  have hx101 : x101 = ev n k w s p63 :=
    (congrArg₂ (· + ·) hx98 hx100).trans
      (checked_add p12 p15 p63 check50 n k w s)
  let x102 : R := x101*10
  have hx102 : x102 = ev n k w s p67 :=
    (congrArg₂ (· * ·) hx101 leaf_lit10).trans
      (checked_mul p63 p62 p67 check53 n k w s hw hs)
  let x103 : R := x102-10
  have hx103 : x103 = ev n k w s p68 :=
    (congrArg₂ (· - ·) hx102 leaf_lit10).trans
      (checked_sub p67 p62 p68 check54 n k w s)
  let x104 : R := n*n
  have hx104 : x104 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  have leaf_lit1 : 1 = ev n k w s p26 := by simp [p26,ev,mon]
  let x105 : R := n+1
  have hx105 : x105 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x106 : R := x105*x105
  have hx106 : x106 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx105 hx105).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x107 : R := x106*x105
  have hx107 : x107 = ev n k w s p72 :=
    (congrArg₂ (· * ·) hx106 hx105).trans
      (checked_mul p71 p70 p72 check58 n k w s hw hs)
  let x108 : R := x107*x105
  have hx108 : x108 = ev n k w s p73 :=
    (congrArg₂ (· * ·) hx107 hx105).trans
      (checked_mul p72 p70 p73 check59 n k w s hw hs)
  let x109 : R := x104*x108
  have hx109 : x109 = ev n k w s p74 :=
    (congrArg₂ (· * ·) hx104 hx108).trans
      (checked_mul p69 p73 p74 check60 n k w s hw hs)
  have leaf_lit11 : 11 = ev n k w s p75 := by simp [p75,ev,mon]
  let x110 : R := n*11
  have hx110 : x110 = ev n k w s p76 :=
    (congrArg₂ (· * ·) leaf_n leaf_lit11).trans
      (checked_mul p8 p75 p76 check61 n k w s hw hs)
  let x111 : R := n+1
  have hx111 : x111 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x112 : R := x110*x111
  have hx112 : x112 = ev n k w s p77 :=
    (congrArg₂ (· * ·) hx110 hx111).trans
      (checked_mul p76 p70 p77 check62 n k w s hw hs)
  have leaf_lit3 : 3 = ev n k w s p78 := by simp [p78,ev,mon]
  let x113 : R := x112+3
  have hx113 : x113 = ev n k w s p79 :=
    (congrArg₂ (· + ·) hx112 leaf_lit3).trans
      (checked_add p77 p78 p79 check63 n k w s)
  let x114 : R := n+1
  have hx114 : x114 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x115 : R := x114+x72
  have hx115 : x115 = ev n k w s p80 :=
    (congrArg₂ (· + ·) hx114 hx72).trans
      (checked_add p70 p14 p80 check64 n k w s)
  let x116 : R := x115-x86
  have hx116 : x116 = ev n k w s p81 :=
    (congrArg₂ (· - ·) hx115 hx86).trans
      (checked_sub p80 p21 p81 check65 n k w s)
  let x117 : R := (U n w s)*x116
  have hx117 : x117 = ev n k w s p82 :=
    (congrArg₂ (· * ·) leaf_U hx116).trans
      (checked_mul p3 p81 p82 check66 n k w s hw hs)
  let x118 : R := n+1
  have hx118 : x118 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x119 : R := x118+x79
  have hx119 : x119 = ev n k w s p83 :=
    (congrArg₂ (· + ·) hx118 hx79).trans
      (checked_add p70 p18 p83 check67 n k w s)
  let x120 : R := x119-x91
  have hx120 : x120 = ev n k w s p84 :=
    (congrArg₂ (· - ·) hx119 hx91).trans
      (checked_sub p83 p24 p84 check68 n k w s)
  let x121 : R := x117*x120
  have hx121 : x121 = ev n k w s p85 :=
    (congrArg₂ (· * ·) hx117 hx120).trans
      (checked_mul p82 p84 p85 check69 n k w s hw hs)
  let x122 : R := n+x72
  have hx122 : x122 = ev n k w s p86 :=
    (congrArg₂ (· + ·) leaf_n hx72).trans
      (checked_add p8 p14 p86 check70 n k w s)
  let x123 : R := x122-x86
  have hx123 : x123 = ev n k w s p87 :=
    (congrArg₂ (· - ·) hx122 hx86).trans
      (checked_sub p86 p21 p87 check71 n k w s)
  let x124 : R := x121*x123
  have hx124 : x124 = ev n k w s p88 :=
    (congrArg₂ (· * ·) hx121 hx123).trans
      (checked_mul p85 p87 p88 check72 n k w s hw hs)
  let x125 : R := n+x79
  have hx125 : x125 = ev n k w s p89 :=
    (congrArg₂ (· + ·) leaf_n hx79).trans
      (checked_add p8 p18 p89 check73 n k w s)
  let x126 : R := x125-x91
  have hx126 : x126 = ev n k w s p90 :=
    (congrArg₂ (· - ·) hx125 hx91).trans
      (checked_sub p89 p24 p90 check74 n k w s)
  let x127 : R := x124*x126
  have hx127 : x127 = ev n k w s p91 :=
    (congrArg₂ (· * ·) hx124 hx126).trans
      (checked_mul p88 p90 p91 check75 n k w s hw hs)
  let x128 : R := n*n
  have hx128 : x128 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x129 : R := x128*n
  have hx129 : x129 = ev n k w s p92 :=
    (congrArg₂ (· * ·) hx128 leaf_n).trans
      (checked_mul p69 p8 p92 check76 n k w s hw hs)
  let x130 : R := x129*n
  have hx130 : x130 = ev n k w s p93 :=
    (congrArg₂ (· * ·) hx129 leaf_n).trans
      (checked_mul p92 p8 p93 check77 n k w s hw hs)
  let x131 : R := x130*n
  have hx131 : x131 = ev n k w s p94 :=
    (congrArg₂ (· * ·) hx130 leaf_n).trans
      (checked_mul p93 p8 p94 check78 n k w s hw hs)
  have leaf_lit5 : 5 = ev n k w s p95 := by simp [p95,ev,mon]
  let x132 : R := x131*5
  have hx132 : x132 = ev n k w s p96 :=
    (congrArg₂ (· * ·) hx131 leaf_lit5).trans
      (checked_mul p94 p95 p96 check79 n k w s hw hs)
  let x133 : R := n+1
  have hx133 : x133 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x134 : R := x133*x133
  have hx134 : x134 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx133 hx133).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x135 : R := x134*x133
  have hx135 : x135 = ev n k w s p72 :=
    (congrArg₂ (· * ·) hx134 hx133).trans
      (checked_mul p71 p70 p72 check58 n k w s hw hs)
  let x136 : R := x135*x133
  have hx136 : x136 = ev n k w s p73 :=
    (congrArg₂ (· * ·) hx135 hx133).trans
      (checked_mul p72 p70 p73 check59 n k w s hw hs)
  let x137 : R := x136*x133
  have hx137 : x137 = ev n k w s p97 :=
    (congrArg₂ (· * ·) hx136 hx133).trans
      (checked_mul p73 p70 p97 check80 n k w s hw hs)
  let x138 : R := x137*x133
  have hx138 : x138 = ev n k w s p98 :=
    (congrArg₂ (· * ·) hx137 hx133).trans
      (checked_mul p97 p70 p98 check81 n k w s hw hs)
  let x139 : R := x132*x138
  have hx139 : x139 = ev n k w s p99 :=
    (congrArg₂ (· * ·) hx132 hx138).trans
      (checked_mul p96 p98 p99 check82 n k w s hw hs)
  let x140 : R := n+1
  have hx140 : x140 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x141 : R := x140*(V n w s)
  have hx141 : x141 = ev n k w s p100 :=
    (congrArg₂ (· * ·) hx140 leaf_V).trans
      (checked_mul p70 p4 p100 check83 n k w s hw hs)
  let x142 : R := n+x72
  have hx142 : x142 = ev n k w s p86 :=
    (congrArg₂ (· + ·) leaf_n hx72).trans
      (checked_add p8 p14 p86 check70 n k w s)
  let x143 : R := x142-x86
  have hx143 : x143 = ev n k w s p87 :=
    (congrArg₂ (· - ·) hx142 hx86).trans
      (checked_sub p86 p21 p87 check71 n k w s)
  let x144 : R := x141*x143
  have hx144 : x144 = ev n k w s p101 :=
    (congrArg₂ (· * ·) hx141 hx143).trans
      (checked_mul p100 p87 p101 check84 n k w s hw hs)
  let x145 : R := n+x79
  have hx145 : x145 = ev n k w s p89 :=
    (congrArg₂ (· + ·) leaf_n hx79).trans
      (checked_add p8 p18 p89 check73 n k w s)
  let x146 : R := x145-x91
  have hx146 : x146 = ev n k w s p90 :=
    (congrArg₂ (· - ·) hx145 hx91).trans
      (checked_sub p89 p24 p90 check74 n k w s)
  let x147 : R := x144*x146
  have hx147 : x147 = ev n k w s p102 :=
    (congrArg₂ (· * ·) hx144 hx146).trans
      (checked_mul p101 p90 p102 check85 n k w s hw hs)
  let x148 : R := n+1
  have hx148 : x148 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x149 : R := x148*x148
  have hx149 : x149 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx148 hx148).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x150 : R := x149*x147
  have hx150 : x150 = ev n k w s p103 :=
    (congrArg₂ (· * ·) hx149 hx147).trans
      (checked_mul p71 p102 p103 check86 n k w s hw hs)
  let x151 : R := x113*x127
  have hx151 : x151 = ev n k w s p104 :=
    (congrArg₂ (· * ·) hx113 hx127).trans
      (checked_mul p79 p91 p104 check87 n k w s hw hs)
  let x152 : R := x150+x151
  have hx152 : x152 = ev n k w s p105 :=
    (congrArg₂ (· + ·) hx150 hx151).trans
      (checked_add p103 p104 p105 check88 n k w s)
  have leaf_j3 : (j3 n w s) = ev n k w s p6 := ev_without_k _ (by decide) _ _ _ _
  let x153 : R := n*n
  have hx153 : x153 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x154 : R := n+1
  have hx154 : x154 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x155 : R := x154*x154
  have hx155 : x155 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx154 hx154).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x156 : R := x153+x155
  have hx156 : x156 = ev n k w s p106 :=
    (congrArg₂ (· + ·) hx153 hx155).trans
      (checked_add p69 p71 p106 check89 n k w s)
  let x157 : R := x103*x156
  have hx157 : x157 = ev n k w s p107 :=
    (congrArg₂ (· * ·) hx103 hx156).trans
      (checked_mul p68 p106 p107 check90 n k w s hw hs)
  let x158 : R := n+1
  have hx158 : x158 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x159 : R := x158*x158
  have hx159 : x159 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx158 hx158).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x160 : R := x157*x159
  have hx160 : x160 = ev n k w s p108 :=
    (congrArg₂ (· * ·) hx157 hx159).trans
      (checked_mul p107 p71 p108 check91 n k w s hw hs)
  let x161 : R := n*n
  have hx161 : x161 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x162 : R := x97*x161
  have hx162 : x162 = ev n k w s p109 :=
    (congrArg₂ (· * ·) hx97 hx161).trans
      (checked_mul p66 p69 p109 check92 n k w s hw hs)
  let x163 : R := x162*x113
  have hx163 : x163 = ev n k w s p110 :=
    (congrArg₂ (· * ·) hx162 hx113).trans
      (checked_mul p109 p79 p110 check93 n k w s hw hs)
  let x164 : R := x160+x163
  have hx164 : x164 = ev n k w s p111 :=
    (congrArg₂ (· + ·) hx160 hx163).trans
      (checked_add p108 p110 p111 check94 n k w s)
  let x165 : R := x109*x139
  have hx165 : x165 = ev n k w s p112 :=
    (congrArg₂ (· * ·) hx109 hx139).trans
      (checked_mul p74 p99 p112 check95 n k w s hw hs)
  let x166 : R := x165*x152
  have hx166 : x166 = ev n k w s p113 :=
    (congrArg₂ (· * ·) hx165 hx152).trans
      (checked_mul p112 p105 p113 check96 n k w s hw hs)
  let x167 : R := x109*(j3 n w s)
  have hx167 : x167 = ev n k w s p114 :=
    (congrArg₂ (· * ·) hx109 leaf_j3).trans
      (checked_mul p74 p6 p114 check97 n k w s hw hs)
  let x168 : R := s*s
  have hx168 : x168 = ev n k w s p115 :=
    (congrArg₂ (· * ·) leaf_s leaf_s).trans
      (checked_mul p11 p11 p115 check98 n k w s hw hs)
  let x169 : R := x168*s
  have hx169 : x169 = ev n k w s p116 :=
    (congrArg₂ (· * ·) hx168 leaf_s).trans
      (checked_mul p115 p11 p116 check99 n k w s hw hs)
  let x170 : R := x167*x169
  have hx170 : x170 = ev n k w s p117 :=
    (congrArg₂ (· * ·) hx167 hx169).trans
      (checked_mul p114 p116 p117 check100 n k w s hw hs)
  let x171 : R := x139*x164
  have hx171 : x171 = ev n k w s p118 :=
    (congrArg₂ (· * ·) hx139 hx164).trans
      (checked_mul p99 p111 p118 check101 n k w s hw hs)
  let x172 : R := s*s
  have hx172 : x172 = ev n k w s p115 :=
    (congrArg₂ (· * ·) leaf_s leaf_s).trans
      (checked_mul p11 p11 p115 check98 n k w s hw hs)
  let x173 : R := x172*s
  have hx173 : x173 = ev n k w s p116 :=
    (congrArg₂ (· * ·) hx172 leaf_s).trans
      (checked_mul p115 p11 p116 check99 n k w s hw hs)
  let x174 : R := x173*s
  have hx174 : x174 = ev n k w s p119 :=
    (congrArg₂ (· * ·) hx173 leaf_s).trans
      (checked_mul p116 p11 p119 check102 n k w s hw hs)
  let x175 : R := x171*x174
  have hx175 : x175 = ev n k w s p120 :=
    (congrArg₂ (· * ·) hx171 hx174).trans
      (checked_mul p118 p119 p120 check103 n k w s hw hs)
  let x176 : R := x170+x175
  have hx176 : x176 = ev n k w s p121 :=
    (congrArg₂ (· + ·) hx170 hx175).trans
      (checked_add p117 p120 p121 check104 n k w s)
  let x177 : R := x127*x176
  have hx177 : x177 = ev n k w s p113 :=
    (congrArg₂ (· * ·) hx127 hx176).trans
      (checked_mul p91 p121 p113 check105 n k w s hw hs)
  dsimp only
  have result := hx166.trans hx177.symm
  simp only [x70,x71,x72,x73,x74,x75,x76,x77,x78,x79,x80,x81,x82,x83,x84,x85,x86,x87,x88,x89,x90,x91,x92,x93,x94,x95,x96,x97,x98,x99,x100,x101,x102,x103,x104,x105,x106,x107,x108,x109,x110,x111,x112,x113,x114,x115,x116,x117,x118,x119,x120,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x131,x132,x133,x134,x135,x136,x137,x138,x139,x140,x141,x142,x143,x144,x145,x146,x147,x148,x149,x150,x151,x152,x153,x154,x155,x156,x157,x158,x159,x160,x161,x162,x163,x164,x165,x166,x167,x168,x169,x170,x171,x172,x173,x174,x175,x176,x177] at result
  dsimp only [qa,qb,qd,qe]
  ring_nf at result ⊢
  exact result

theorem lower_identity (n k w s : R) (hw : phi w=0) (hs : s^5=0) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    let h := U n w s*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)
    let h0 := 5*n^5*(n+1)^6
    let den := n^2*(n+1)^4
    den*h0*((n+1)^2*(n*(n+1)*W n w s)+n^2*h) = h*(den*k3 n w s*s^3+h0*((10-15*(w^2+w^3))*n^4-5*(n+1)^4)*s^4) := by
  have leaf_n : n = ev n k w s p8 := by simp [p8,ev,mon]
  have leaf_k : k = ev n k w s p9 := by simp [p9,ev,mon]
  have leaf_w : w = ev n k w s p10 := by simp [p10,ev,mon]
  have leaf_s : s = ev n k w s p11 := by simp [p11,ev,mon]
  let x178 : R := w*w
  have hx178 : x178 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x179 : R := w-x178
  have hx179 : x179 = ev n k w s p13 :=
    (congrArg₂ (· - ·) leaf_w hx178).trans
      (checked_sub p10 p12 p13 check1 n k w s)
  let x180 : R := s*x179
  have hx180 : x180 = ev n k w s p14 :=
    (congrArg₂ (· * ·) leaf_s hx179).trans
      (checked_mul p11 p13 p14 check2 n k w s hw hs)
  let x181 : R := w*w
  have hx181 : x181 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x182 : R := x181*w
  have hx182 : x182 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx181 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x183 : R := x182*w
  have hx183 : x183 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx182 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x184 : R := w*w
  have hx184 : x184 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x185 : R := x184*w
  have hx185 : x185 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx184 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x186 : R := x183-x185
  have hx186 : x186 = ev n k w s p17 :=
    (congrArg₂ (· - ·) hx183 hx185).trans
      (checked_sub p16 p15 p17 check5 n k w s)
  let x187 : R := s*x186
  have hx187 : x187 = ev n k w s p18 :=
    (congrArg₂ (· * ·) leaf_s hx186).trans
      (checked_mul p11 p17 p18 check6 n k w s hw hs)
  let x188 : R := w*w
  have hx188 : x188 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x189 : R := w*w
  have hx189 : x189 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x190 : R := x189*w
  have hx190 : x190 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx189 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x191 : R := x190*w
  have hx191 : x191 = ev n k w s p16 :=
    (congrArg₂ (· * ·) hx190 leaf_w).trans
      (checked_mul p15 p10 p16 check4 n k w s hw hs)
  let x192 : R := x188-x191
  have hx192 : x192 = ev n k w s p19 :=
    (congrArg₂ (· - ·) hx188 hx191).trans
      (checked_sub p12 p16 p19 check7 n k w s)
  let x193 : R := s*x192
  have hx193 : x193 = ev n k w s p20 :=
    (congrArg₂ (· * ·) leaf_s hx192).trans
      (checked_mul p11 p19 p20 check8 n k w s hw hs)
  let x194 : R := x187-x193
  have hx194 : x194 = ev n k w s p21 :=
    (congrArg₂ (· - ·) hx187 hx193).trans
      (checked_sub p18 p20 p21 check9 n k w s)
  let x195 : R := w*w
  have hx195 : x195 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x196 : R := x195*w
  have hx196 : x196 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx195 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x197 : R := x196-w
  have hx197 : x197 = ev n k w s p22 :=
    (congrArg₂ (· - ·) hx196 leaf_w).trans
      (checked_sub p15 p10 p22 check10 n k w s)
  let x198 : R := s*x197
  have hx198 : x198 = ev n k w s p23 :=
    (congrArg₂ (· * ·) leaf_s hx197).trans
      (checked_mul p11 p22 p23 check11 n k w s hw hs)
  let x199 : R := x180-x198
  have hx199 : x199 = ev n k w s p24 :=
    (congrArg₂ (· - ·) hx180 hx198).trans
      (checked_sub p14 p23 p24 check12 n k w s)
  have leaf_U : (U n w s) = ev n k w s p3 := ev_without_k _ (by decide) _ _ _ _
  have leaf_V : (V n w s) = ev n k w s p4 := ev_without_k _ (by decide) _ _ _ _
  have leaf_W : (W n w s) = ev n k w s p5 := ev_without_k _ (by decide) _ _ _ _
  have leaf_lit10 : 10 = ev n k w s p62 := by simp [p62,ev,mon]
  let x200 : R := w*w
  have hx200 : x200 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x201 : R := w*w
  have hx201 : x201 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x202 : R := x201*w
  have hx202 : x202 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx201 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x203 : R := x200+x202
  have hx203 : x203 = ev n k w s p63 :=
    (congrArg₂ (· + ·) hx200 hx202).trans
      (checked_add p12 p15 p63 check50 n k w s)
  have leaf_lit15 : 15 = ev n k w s p64 := by simp [p64,ev,mon]
  let x204 : R := x203*15
  have hx204 : x204 = ev n k w s p65 :=
    (congrArg₂ (· * ·) hx203 leaf_lit15).trans
      (checked_mul p63 p64 p65 check51 n k w s hw hs)
  let x205 : R := 10-x204
  have hx205 : x205 = ev n k w s p66 :=
    (congrArg₂ (· - ·) leaf_lit10 hx204).trans
      (checked_sub p62 p65 p66 check52 n k w s)
  let x206 : R := w*w
  have hx206 : x206 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x207 : R := w*w
  have hx207 : x207 = ev n k w s p12 :=
    (congrArg₂ (· * ·) leaf_w leaf_w).trans
      (checked_mul p10 p10 p12 check0 n k w s hw hs)
  let x208 : R := x207*w
  have hx208 : x208 = ev n k w s p15 :=
    (congrArg₂ (· * ·) hx207 leaf_w).trans
      (checked_mul p12 p10 p15 check3 n k w s hw hs)
  let x209 : R := x206+x208
  have hx209 : x209 = ev n k w s p63 :=
    (congrArg₂ (· + ·) hx206 hx208).trans
      (checked_add p12 p15 p63 check50 n k w s)
  let x210 : R := x209*10
  have hx210 : x210 = ev n k w s p67 :=
    (congrArg₂ (· * ·) hx209 leaf_lit10).trans
      (checked_mul p63 p62 p67 check53 n k w s hw hs)
  let x211 : R := x210-10
  have hx211 : x211 = ev n k w s p68 :=
    (congrArg₂ (· - ·) hx210 leaf_lit10).trans
      (checked_sub p67 p62 p68 check54 n k w s)
  let x212 : R := n*n
  have hx212 : x212 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  have leaf_lit1 : 1 = ev n k w s p26 := by simp [p26,ev,mon]
  let x213 : R := n+1
  have hx213 : x213 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x214 : R := x213*x213
  have hx214 : x214 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx213 hx213).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x215 : R := x214*x213
  have hx215 : x215 = ev n k w s p72 :=
    (congrArg₂ (· * ·) hx214 hx213).trans
      (checked_mul p71 p70 p72 check58 n k w s hw hs)
  let x216 : R := x215*x213
  have hx216 : x216 = ev n k w s p73 :=
    (congrArg₂ (· * ·) hx215 hx213).trans
      (checked_mul p72 p70 p73 check59 n k w s hw hs)
  let x217 : R := x212*x216
  have hx217 : x217 = ev n k w s p74 :=
    (congrArg₂ (· * ·) hx212 hx216).trans
      (checked_mul p69 p73 p74 check60 n k w s hw hs)
  have leaf_lit11 : 11 = ev n k w s p75 := by simp [p75,ev,mon]
  let x218 : R := n*11
  have hx218 : x218 = ev n k w s p76 :=
    (congrArg₂ (· * ·) leaf_n leaf_lit11).trans
      (checked_mul p8 p75 p76 check61 n k w s hw hs)
  let x219 : R := n+1
  have hx219 : x219 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x220 : R := x218*x219
  have hx220 : x220 = ev n k w s p77 :=
    (congrArg₂ (· * ·) hx218 hx219).trans
      (checked_mul p76 p70 p77 check62 n k w s hw hs)
  have leaf_lit3 : 3 = ev n k w s p78 := by simp [p78,ev,mon]
  let x221 : R := x220+3
  have hx221 : x221 = ev n k w s p79 :=
    (congrArg₂ (· + ·) hx220 leaf_lit3).trans
      (checked_add p77 p78 p79 check63 n k w s)
  let x222 : R := n+1
  have hx222 : x222 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x223 : R := x222+x180
  have hx223 : x223 = ev n k w s p80 :=
    (congrArg₂ (· + ·) hx222 hx180).trans
      (checked_add p70 p14 p80 check64 n k w s)
  let x224 : R := x223-x194
  have hx224 : x224 = ev n k w s p81 :=
    (congrArg₂ (· - ·) hx223 hx194).trans
      (checked_sub p80 p21 p81 check65 n k w s)
  let x225 : R := (U n w s)*x224
  have hx225 : x225 = ev n k w s p82 :=
    (congrArg₂ (· * ·) leaf_U hx224).trans
      (checked_mul p3 p81 p82 check66 n k w s hw hs)
  let x226 : R := n+1
  have hx226 : x226 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x227 : R := x226+x187
  have hx227 : x227 = ev n k w s p83 :=
    (congrArg₂ (· + ·) hx226 hx187).trans
      (checked_add p70 p18 p83 check67 n k w s)
  let x228 : R := x227-x199
  have hx228 : x228 = ev n k w s p84 :=
    (congrArg₂ (· - ·) hx227 hx199).trans
      (checked_sub p83 p24 p84 check68 n k w s)
  let x229 : R := x225*x228
  have hx229 : x229 = ev n k w s p85 :=
    (congrArg₂ (· * ·) hx225 hx228).trans
      (checked_mul p82 p84 p85 check69 n k w s hw hs)
  let x230 : R := n+x180
  have hx230 : x230 = ev n k w s p86 :=
    (congrArg₂ (· + ·) leaf_n hx180).trans
      (checked_add p8 p14 p86 check70 n k w s)
  let x231 : R := x230-x194
  have hx231 : x231 = ev n k w s p87 :=
    (congrArg₂ (· - ·) hx230 hx194).trans
      (checked_sub p86 p21 p87 check71 n k w s)
  let x232 : R := x229*x231
  have hx232 : x232 = ev n k w s p88 :=
    (congrArg₂ (· * ·) hx229 hx231).trans
      (checked_mul p85 p87 p88 check72 n k w s hw hs)
  let x233 : R := n+x187
  have hx233 : x233 = ev n k w s p89 :=
    (congrArg₂ (· + ·) leaf_n hx187).trans
      (checked_add p8 p18 p89 check73 n k w s)
  let x234 : R := x233-x199
  have hx234 : x234 = ev n k w s p90 :=
    (congrArg₂ (· - ·) hx233 hx199).trans
      (checked_sub p89 p24 p90 check74 n k w s)
  let x235 : R := x232*x234
  have hx235 : x235 = ev n k w s p91 :=
    (congrArg₂ (· * ·) hx232 hx234).trans
      (checked_mul p88 p90 p91 check75 n k w s hw hs)
  let x236 : R := n*n
  have hx236 : x236 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x237 : R := x236*n
  have hx237 : x237 = ev n k w s p92 :=
    (congrArg₂ (· * ·) hx236 leaf_n).trans
      (checked_mul p69 p8 p92 check76 n k w s hw hs)
  let x238 : R := x237*n
  have hx238 : x238 = ev n k w s p93 :=
    (congrArg₂ (· * ·) hx237 leaf_n).trans
      (checked_mul p92 p8 p93 check77 n k w s hw hs)
  let x239 : R := x238*n
  have hx239 : x239 = ev n k w s p94 :=
    (congrArg₂ (· * ·) hx238 leaf_n).trans
      (checked_mul p93 p8 p94 check78 n k w s hw hs)
  have leaf_lit5 : 5 = ev n k w s p95 := by simp [p95,ev,mon]
  let x240 : R := x239*5
  have hx240 : x240 = ev n k w s p96 :=
    (congrArg₂ (· * ·) hx239 leaf_lit5).trans
      (checked_mul p94 p95 p96 check79 n k w s hw hs)
  let x241 : R := n+1
  have hx241 : x241 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x242 : R := x241*x241
  have hx242 : x242 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx241 hx241).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x243 : R := x242*x241
  have hx243 : x243 = ev n k w s p72 :=
    (congrArg₂ (· * ·) hx242 hx241).trans
      (checked_mul p71 p70 p72 check58 n k w s hw hs)
  let x244 : R := x243*x241
  have hx244 : x244 = ev n k w s p73 :=
    (congrArg₂ (· * ·) hx243 hx241).trans
      (checked_mul p72 p70 p73 check59 n k w s hw hs)
  let x245 : R := x244*x241
  have hx245 : x245 = ev n k w s p97 :=
    (congrArg₂ (· * ·) hx244 hx241).trans
      (checked_mul p73 p70 p97 check80 n k w s hw hs)
  let x246 : R := x245*x241
  have hx246 : x246 = ev n k w s p98 :=
    (congrArg₂ (· * ·) hx245 hx241).trans
      (checked_mul p97 p70 p98 check81 n k w s hw hs)
  let x247 : R := x240*x246
  have hx247 : x247 = ev n k w s p99 :=
    (congrArg₂ (· * ·) hx240 hx246).trans
      (checked_mul p96 p98 p99 check82 n k w s hw hs)
  let x248 : R := n+1
  have hx248 : x248 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x249 : R := n*x248
  have hx249 : x249 = ev n k w s p122 :=
    (congrArg₂ (· * ·) leaf_n hx248).trans
      (checked_mul p8 p70 p122 check106 n k w s hw hs)
  let x250 : R := x249*(W n w s)
  have hx250 : x250 = ev n k w s p123 :=
    (congrArg₂ (· * ·) hx249 leaf_W).trans
      (checked_mul p122 p5 p123 check107 n k w s hw hs)
  let x251 : R := n+1
  have hx251 : x251 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x252 : R := x251*x251
  have hx252 : x252 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx251 hx251).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x253 : R := x252*x250
  have hx253 : x253 = ev n k w s p124 :=
    (congrArg₂ (· * ·) hx252 hx250).trans
      (checked_mul p71 p123 p124 check108 n k w s hw hs)
  let x254 : R := n*n
  have hx254 : x254 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x255 : R := x254*x235
  have hx255 : x255 = ev n k w s p125 :=
    (congrArg₂ (· * ·) hx254 hx235).trans
      (checked_mul p69 p91 p125 check109 n k w s hw hs)
  let x256 : R := x253+x255
  have hx256 : x256 = ev n k w s p126 :=
    (congrArg₂ (· + ·) hx253 hx255).trans
      (checked_add p124 p125 p126 check110 n k w s)
  have leaf_k3 : (k3 n w s) = ev n k w s p7 := ev_without_k _ (by decide) _ _ _ _
  let x257 : R := n*n
  have hx257 : x257 = ev n k w s p69 :=
    (congrArg₂ (· * ·) leaf_n leaf_n).trans
      (checked_mul p8 p8 p69 check55 n k w s hw hs)
  let x258 : R := x257*n
  have hx258 : x258 = ev n k w s p92 :=
    (congrArg₂ (· * ·) hx257 leaf_n).trans
      (checked_mul p69 p8 p92 check76 n k w s hw hs)
  let x259 : R := x258*n
  have hx259 : x259 = ev n k w s p93 :=
    (congrArg₂ (· * ·) hx258 leaf_n).trans
      (checked_mul p92 p8 p93 check77 n k w s hw hs)
  let x260 : R := x205*x259
  have hx260 : x260 = ev n k w s p127 :=
    (congrArg₂ (· * ·) hx205 hx259).trans
      (checked_mul p66 p93 p127 check111 n k w s hw hs)
  let x261 : R := n+1
  have hx261 : x261 = ev n k w s p70 :=
    (congrArg₂ (· + ·) leaf_n leaf_lit1).trans
      (checked_add p8 p26 p70 check56 n k w s)
  let x262 : R := x261*x261
  have hx262 : x262 = ev n k w s p71 :=
    (congrArg₂ (· * ·) hx261 hx261).trans
      (checked_mul p70 p70 p71 check57 n k w s hw hs)
  let x263 : R := x262*x261
  have hx263 : x263 = ev n k w s p72 :=
    (congrArg₂ (· * ·) hx262 hx261).trans
      (checked_mul p71 p70 p72 check58 n k w s hw hs)
  let x264 : R := x263*x261
  have hx264 : x264 = ev n k w s p73 :=
    (congrArg₂ (· * ·) hx263 hx261).trans
      (checked_mul p72 p70 p73 check59 n k w s hw hs)
  let x265 : R := x264*5
  have hx265 : x265 = ev n k w s p128 :=
    (congrArg₂ (· * ·) hx264 leaf_lit5).trans
      (checked_mul p73 p95 p128 check112 n k w s hw hs)
  let x266 : R := x260-x265
  have hx266 : x266 = ev n k w s p129 :=
    (congrArg₂ (· - ·) hx260 hx265).trans
      (checked_sub p127 p128 p129 check113 n k w s)
  let x267 : R := x217*x247
  have hx267 : x267 = ev n k w s p112 :=
    (congrArg₂ (· * ·) hx217 hx247).trans
      (checked_mul p74 p99 p112 check95 n k w s hw hs)
  let x268 : R := x267*x256
  have hx268 : x268 = ev n k w s p130 :=
    (congrArg₂ (· * ·) hx267 hx256).trans
      (checked_mul p112 p126 p130 check114 n k w s hw hs)
  let x269 : R := x217*(k3 n w s)
  have hx269 : x269 = ev n k w s p131 :=
    (congrArg₂ (· * ·) hx217 leaf_k3).trans
      (checked_mul p74 p7 p131 check115 n k w s hw hs)
  let x270 : R := s*s
  have hx270 : x270 = ev n k w s p115 :=
    (congrArg₂ (· * ·) leaf_s leaf_s).trans
      (checked_mul p11 p11 p115 check98 n k w s hw hs)
  let x271 : R := x270*s
  have hx271 : x271 = ev n k w s p116 :=
    (congrArg₂ (· * ·) hx270 leaf_s).trans
      (checked_mul p115 p11 p116 check99 n k w s hw hs)
  let x272 : R := x269*x271
  have hx272 : x272 = ev n k w s p132 :=
    (congrArg₂ (· * ·) hx269 hx271).trans
      (checked_mul p131 p116 p132 check116 n k w s hw hs)
  let x273 : R := x247*x266
  have hx273 : x273 = ev n k w s p133 :=
    (congrArg₂ (· * ·) hx247 hx266).trans
      (checked_mul p99 p129 p133 check117 n k w s hw hs)
  let x274 : R := s*s
  have hx274 : x274 = ev n k w s p115 :=
    (congrArg₂ (· * ·) leaf_s leaf_s).trans
      (checked_mul p11 p11 p115 check98 n k w s hw hs)
  let x275 : R := x274*s
  have hx275 : x275 = ev n k w s p116 :=
    (congrArg₂ (· * ·) hx274 leaf_s).trans
      (checked_mul p115 p11 p116 check99 n k w s hw hs)
  let x276 : R := x275*s
  have hx276 : x276 = ev n k w s p119 :=
    (congrArg₂ (· * ·) hx275 leaf_s).trans
      (checked_mul p116 p11 p119 check102 n k w s hw hs)
  let x277 : R := x273*x276
  have hx277 : x277 = ev n k w s p134 :=
    (congrArg₂ (· * ·) hx273 hx276).trans
      (checked_mul p133 p119 p134 check118 n k w s hw hs)
  let x278 : R := x272+x277
  have hx278 : x278 = ev n k w s p135 :=
    (congrArg₂ (· + ·) hx272 hx277).trans
      (checked_add p132 p134 p135 check119 n k w s)
  let x279 : R := x235*x278
  have hx279 : x279 = ev n k w s p130 :=
    (congrArg₂ (· * ·) hx235 hx278).trans
      (checked_mul p91 p135 p130 check120 n k w s hw hs)
  dsimp only
  have result := hx268.trans hx279.symm
  simp only [x178,x179,x180,x181,x182,x183,x184,x185,x186,x187,x188,x189,x190,x191,x192,x193,x194,x195,x196,x197,x198,x199,x200,x201,x202,x203,x204,x205,x206,x207,x208,x209,x210,x211,x212,x213,x214,x215,x216,x217,x218,x219,x220,x221,x222,x223,x224,x225,x226,x227,x228,x229,x230,x231,x232,x233,x234,x235,x236,x237,x238,x239,x240,x241,x242,x243,x244,x245,x246,x247,x248,x249,x250,x251,x252,x253,x254,x255,x256,x257,x258,x259,x260,x261,x262,x263,x264,x265,x266,x267,x268,x269,x270,x271,x272,x273,x274,x275,x276,x277,x278,x279] at result
  dsimp only [qa,qb,qd,qe]
  ring_nf at result ⊢
  exact result

#print axioms wz_identity
#print axioms middle_identity
#print axioms lower_identity
end AperyContiguousCert
