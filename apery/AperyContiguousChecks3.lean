import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check36 : check (p46++p48) p49 = true := by decide +kernel
theorem check37 : check (mul p32 p49) p50 = true := by decide +kernel
theorem check38 : check (mul p1 p9) p51 = true := by decide +kernel
theorem check39 : check (p0++p51) p52 = true := by decide +kernel
theorem check40 : check (mul p9 p9) p53 = true := by decide +kernel
theorem check41 : check (mul p2 p53) p54 = true := by decide +kernel
theorem check42 : check (p52++p54) p55 = true := by decide +kernel
theorem check43 : check (mul p36 p55) p56 = true := by decide +kernel
theorem check44 : check (p50++neg p56) p57 = true := by decide +kernel
theorem check45 : check (mul p3 p42) p58 = true := by decide +kernel
theorem check46 : check (mul p4 p32) p59 = true := by decide +kernel
theorem check47 : check (p58++p59) p60 = true := by decide +kernel
end AperyContiguousCert
