import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check108 : check (mul p71 p123) p124 = true := by decide +kernel
theorem check109 : check (mul p69 p91) p125 = true := by decide +kernel
theorem check110 : check (p124++p125) p126 = true := by decide +kernel
theorem check111 : check (mul p66 p93) p127 = true := by decide +kernel
theorem check112 : check (mul p73 p95) p128 = true := by decide +kernel
theorem check113 : check (p127++neg p128) p129 = true := by decide +kernel
theorem check114 : check (mul p112 p126) p130 = true := by decide +kernel
theorem check115 : check (mul p74 p7) p131 = true := by decide +kernel
theorem check116 : check (mul p131 p116) p132 = true := by decide +kernel
theorem check117 : check (mul p99 p129) p133 = true := by decide +kernel
theorem check118 : check (mul p133 p119) p134 = true := by decide +kernel
theorem check119 : check (p132++p134) p135 = true := by decide +kernel
end AperyContiguousCert
