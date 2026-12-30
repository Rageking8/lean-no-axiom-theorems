theorem trivial_inequality_x_pow_2_ge_0_ver_nat (x : Nat) :
    x ^ 2 ≥ 0 := by
  exact Nat.zero_le (x ^ 2)

/-- info: 'trivial_inequality_x_pow_2_ge_0_ver_nat' does not depend on any axioms -/
#guard_msgs in
#print axioms trivial_inequality_x_pow_2_ge_0_ver_nat
