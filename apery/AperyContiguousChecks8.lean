import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check96 : check (mul p112 p105) p113 = true := by decide +kernel
theorem check97 : check (mul p74 p6) p114 = true := by decide +kernel
theorem check98 : check (mul p11 p11) p115 = true := by decide +kernel
theorem check99 : check (mul p115 p11) p116 = true := by decide +kernel
theorem check100 : check (mul p114 p116) p117 = true := by decide +kernel
theorem check101 : check (mul p99 p111) p118 = true := by decide +kernel
theorem check102 : check (mul p116 p11) p119 = true := by decide +kernel
theorem check103 : check (mul p118 p119) p120 = true := by decide +kernel
theorem check104 : check (p117++p120) p121 = true := by decide +kernel
theorem check105 : check (mul p91 p121) p113 = true := by decide +kernel
theorem check106 : check (mul p8 p70) p122 = true := by decide +kernel
theorem check107 : check (mul p122 p5) p123 = true := by decide +kernel
end AperyContiguousCert
