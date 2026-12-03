import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check84 : check (mul p100 p87) p101 = true := by decide +kernel
theorem check85 : check (mul p101 p90) p102 = true := by decide +kernel
theorem check86 : check (mul p71 p102) p103 = true := by decide +kernel
theorem check87 : check (mul p79 p91) p104 = true := by decide +kernel
theorem check88 : check (p103++p104) p105 = true := by decide +kernel
theorem check89 : check (p69++p71) p106 = true := by decide +kernel
theorem check90 : check (mul p68 p106) p107 = true := by decide +kernel
theorem check91 : check (mul p107 p71) p108 = true := by decide +kernel
theorem check92 : check (mul p66 p69) p109 = true := by decide +kernel
theorem check93 : check (mul p109 p79) p110 = true := by decide +kernel
theorem check94 : check (p108++p110) p111 = true := by decide +kernel
theorem check95 : check (mul p74 p99) p112 = true := by decide +kernel
end AperyContiguousCert
