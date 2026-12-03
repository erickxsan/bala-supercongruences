import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check12 : check (p14++neg p23) p24 = true := by decide +kernel
theorem check13 : check (p9++neg p8) p25 = true := by decide +kernel
theorem check14 : check (p25++neg p26) p27 = true := by decide +kernel
theorem check15 : check (p9++p8) p28 = true := by decide +kernel
theorem check16 : check (p28++p14) p29 = true := by decide +kernel
theorem check17 : check (mul p27 p29) p30 = true := by decide +kernel
theorem check18 : check (p28++p18) p31 = true := by decide +kernel
theorem check19 : check (mul p30 p31) p32 = true := by decide +kernel
theorem check20 : check (p9++p21) p33 = true := by decide +kernel
theorem check21 : check (mul p9 p33) p34 = true := by decide +kernel
theorem check22 : check (p9++p24) p35 = true := by decide +kernel
theorem check23 : check (mul p34 p35) p36 = true := by decide +kernel
end AperyContiguousCert
