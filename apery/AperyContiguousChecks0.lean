import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check0 : check (mul p10 p10) p12 = true := by decide +kernel
theorem check1 : check (p10++neg p12) p13 = true := by decide +kernel
theorem check2 : check (mul p11 p13) p14 = true := by decide +kernel
theorem check3 : check (mul p12 p10) p15 = true := by decide +kernel
theorem check4 : check (mul p15 p10) p16 = true := by decide +kernel
theorem check5 : check (p16++neg p15) p17 = true := by decide +kernel
theorem check6 : check (mul p11 p17) p18 = true := by decide +kernel
theorem check7 : check (p12++neg p16) p19 = true := by decide +kernel
theorem check8 : check (mul p11 p19) p20 = true := by decide +kernel
theorem check9 : check (p18++neg p20) p21 = true := by decide +kernel
theorem check10 : check (p15++neg p10) p22 = true := by decide +kernel
theorem check11 : check (mul p11 p22) p23 = true := by decide +kernel
end AperyContiguousCert
