theorem trivial_inequality_x_pow_2_ge_0_ver_int (x : Int) :
    x ^ 2 ≥ 0 := by
  cases x with
  | ofNat n => exact Int.NonNeg.mk _
  | negSucc n => exact Int.NonNeg.mk _

/-- info: 'trivial_inequality_x_pow_2_ge_0_ver_int' does not depend on any axioms -/
#guard_msgs in
#print axioms trivial_inequality_x_pow_2_ge_0_ver_int
