import AperyContiguousTables
namespace AperyContiguousCert
open AperyPolynomialCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem check120 : check (mul p91 p135) p130 = true := by decide +kernel
end AperyContiguousCert
