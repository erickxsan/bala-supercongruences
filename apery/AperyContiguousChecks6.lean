import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check72 : check (mul p85 p87) p88 = true := by decide +kernel
theorem check73 : check (p8++p18) p89 = true := by decide +kernel
theorem check74 : check (p89++neg p24) p90 = true := by decide +kernel
theorem check75 : check (mul p88 p90) p91 = true := by decide +kernel
theorem check76 : check (mul p69 p8) p92 = true := by decide +kernel
theorem check77 : check (mul p92 p8) p93 = true := by decide +kernel
theorem check78 : check (mul p93 p8) p94 = true := by decide +kernel
theorem check79 : check (mul p94 p95) p96 = true := by decide +kernel
theorem check80 : check (mul p73 p70) p97 = true := by decide +kernel
theorem check81 : check (mul p97 p70) p98 = true := by decide +kernel
theorem check82 : check (mul p96 p98) p99 = true := by decide +kernel
theorem check83 : check (mul p70 p4) p100 = true := by decide +kernel
end AperyContiguousCert
