import Tables
namespace Strip
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem check0 : good 0 = true := by decide +kernel
theorem check1 : ((List.range 251).all good) = true := by decide +kernel
theorem numerator : plus (mul corr (mul D D)) (cert 0) =
    plus (plus P0 P1) (mul D (plus P2 P3)) := by decide +kernel
end Strip
