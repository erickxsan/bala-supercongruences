import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check60 : check (mul p69 p73) p74 = true := by decide +kernel
theorem check61 : check (mul p8 p75) p76 = true := by decide +kernel
theorem check62 : check (mul p76 p70) p77 = true := by decide +kernel
theorem check63 : check (p77++p78) p79 = true := by decide +kernel
theorem check64 : check (p70++p14) p80 = true := by decide +kernel
theorem check65 : check (p80++neg p21) p81 = true := by decide +kernel
theorem check66 : check (mul p3 p81) p82 = true := by decide +kernel
theorem check67 : check (p70++p18) p83 = true := by decide +kernel
theorem check68 : check (p83++neg p24) p84 = true := by decide +kernel
theorem check69 : check (mul p82 p84) p85 = true := by decide +kernel
theorem check70 : check (p8++p14) p86 = true := by decide +kernel
theorem check71 : check (p86++neg p21) p87 = true := by decide +kernel
end AperyContiguousCert
