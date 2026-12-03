import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check48 : check (mul p5 p43) p61 = true := by decide +kernel
theorem check49 : check (p60++p61) p57 = true := by decide +kernel
theorem check50 : check (p12++p15) p63 = true := by decide +kernel
theorem check51 : check (mul p63 p64) p65 = true := by decide +kernel
theorem check52 : check (p62++neg p65) p66 = true := by decide +kernel
theorem check53 : check (mul p63 p62) p67 = true := by decide +kernel
theorem check54 : check (p67++neg p62) p68 = true := by decide +kernel
theorem check55 : check (mul p8 p8) p69 = true := by decide +kernel
theorem check56 : check (p8++p26) p70 = true := by decide +kernel
theorem check57 : check (mul p70 p70) p71 = true := by decide +kernel
theorem check58 : check (mul p71 p70) p72 = true := by decide +kernel
theorem check59 : check (mul p72 p70) p73 = true := by decide +kernel
end AperyContiguousCert
