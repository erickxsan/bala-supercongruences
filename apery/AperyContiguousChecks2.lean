import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check24 : check (p28++p26) p37 = true := by decide +kernel
theorem check25 : check (p37++p14) p38 = true := by decide +kernel
theorem check26 : check (p37++p18) p39 = true := by decide +kernel
theorem check27 : check (mul p38 p39) p40 = true := by decide +kernel
theorem check28 : check (mul p40 p29) p41 = true := by decide +kernel
theorem check29 : check (mul p41 p31) p42 = true := by decide +kernel
theorem check30 : check (mul p25 p27) p43 = true := by decide +kernel
theorem check31 : check (p9++p26) p44 = true := by decide +kernel
theorem check32 : check (mul p1 p44) p45 = true := by decide +kernel
theorem check33 : check (p0++p45) p46 = true := by decide +kernel
theorem check34 : check (mul p44 p44) p47 = true := by decide +kernel
theorem check35 : check (mul p2 p47) p48 = true := by decide +kernel
end AperyContiguousCert
