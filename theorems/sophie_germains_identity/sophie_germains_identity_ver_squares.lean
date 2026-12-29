/-! ### Nat lemmas that core proves with `simp`, reproved without it -/

theorem sg_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    exact (congrArg (fun t : Nat => t + a) ih).trans (Nat.add_assoc (a * b) (a * c) a)

theorem sg_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, sg_mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem sg_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    exact (congrArg (fun t : Nat => t + a * b) ih).trans (sg_mul_add a (b * c) b).symm

theorem sg_add4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]

theorem sg_mul4 (A B : Nat) : A * A * (B * B) = A * B * (A * B) := by
  rw [sg_mul_assoc A A (B * B), ← sg_mul_assoc A B B, Nat.mul_comm (A * B) B,
    ← sg_mul_assoc A B (A * B)]

theorem sg_four (k : Nat) : 4 * k = k + k + k + k := by
  have h : k * 4 = 0 + k + k + k + k := rfl
  exact (Nat.mul_comm 4 k).trans
    (h.trans (congrArg (fun t : Nat => t + k + k + k) (Nat.zero_add k)))

/-! ### The identity over Nat, with `A = X + Y` and `B = |X - Y|` -/

/-- `(p - q)² + 2pq = p² + q²`, where `t = p - q`. -/
theorem sg_sq (t p q : Nat) (h : t + q = p) :
    t * t + (p * q + p * q) = p * p + q * q := by
  subst h
  rw [sg_mul_add (t + q) t q, sg_add_mul t q t, sg_add_mul t q q, Nat.mul_comm q t,
    ← Nat.add_assoc (t * t) (t * q + q * q) (t * q + q * q),
    ← Nat.add_assoc (t * t) (t * q) (q * q),
    Nat.add_right_comm (t * t + t * q) (q * q) (t * q + q * q)]

/-- `(X + Y)(X - Y) + Y² = X²`, where `B = X - Y`. -/
theorem sg_diff (X Y B : Nat) (h : B + Y = X) : (X + Y) * B + Y * Y = X * X := by
  rw [sg_add_mul X Y B, Nat.add_assoc (X * B) (Y * B) (Y * Y), ← sg_mul_add Y B Y, h,
    Nat.mul_comm Y X, ← sg_mul_add X B Y, h]

theorem sg_fin (u v p q t : Nat) (hS : u + v = p + q + (p + q))
    (hT : t + (p * q + p * q) = p * p + q * q) (ht : u * v = t) :
    p * p + 4 * (q * q) = (u + q) * (v + q) := by
  rw [sg_mul_add (u + q) v q, sg_add_mul u q v, sg_add_mul u q q, ht, Nat.mul_comm u q,
    ← Nat.add_assoc (t + q * v) (q * u) (q * q), Nat.add_assoc t (q * v) (q * u),
    Nat.add_comm (q * v) (q * u), ← sg_mul_add q u v, hS, sg_mul_add q (p + q) (p + q),
    sg_mul_add q p q, Nat.mul_comm q p, sg_add4 (p * q) (q * q) (p * q) (q * q),
    ← Nat.add_assoc t (p * q + p * q) (q * q + q * q), hT, sg_four (q * q),
    ← Nat.add_assoc (p * p + q * q) (q * q) (q * q),
    ← Nat.add_assoc (p * p) (q * q + q * q + q * q) (q * q),
    ← Nat.add_assoc (p * p) (q * q + q * q) (q * q),
    ← Nat.add_assoc (p * p) (q * q) (q * q)]

theorem sg_core (X Y A B : Nat) (hA : A = X + Y) (hB : B + Y = X ∨ B + X = Y) :
    X * X * (X * X) + 4 * (Y * Y * (Y * Y)) = (A * A + Y * Y) * (B * B + Y * Y) := by
  have hS : B * B + (X * Y + X * Y) = X * X + Y * Y := by
    cases hB with
    | inl h => exact sg_sq B X Y h
    | inr h =>
      rw [Nat.mul_comm X Y, Nat.add_comm (X * X) (Y * Y)]
      exact sg_sq B Y X h
  have hT : A * B * (A * B) + (X * X * (Y * Y) + X * X * (Y * Y))
      = X * X * (X * X) + Y * Y * (Y * Y) := by
    cases hB with
    | inl h =>
      have k : A * B + Y * Y = X * X := by
        rw [hA]
        exact sg_diff X Y B h
      exact sg_sq (A * B) (X * X) (Y * Y) k
    | inr h =>
      rw [Nat.mul_comm (X * X) (Y * Y), Nat.add_comm (X * X * (X * X)) (Y * Y * (Y * Y))]
      have k : A * B + X * X = Y * Y := by
        rw [hA, Nat.add_comm X Y]
        exact sg_diff Y X B h
      exact sg_sq (A * B) (Y * Y) (X * X) k
  have hU : A * A + B * B = X * X + Y * Y + (X * X + Y * Y) := by
    rw [hA, sg_mul_add (X + Y) X Y, sg_add_mul X Y X, sg_add_mul X Y Y, Nat.mul_comm Y X,
      Nat.add_comm (X * Y) (Y * Y), sg_add4 (X * X) (X * Y) (Y * Y) (X * Y),
      Nat.add_assoc (X * X + Y * Y) (X * Y + X * Y) (B * B),
      Nat.add_comm (X * Y + X * Y) (B * B), hS]
  exact sg_fin (A * A) (B * B) (X * X) (Y * Y) (A * B * (A * B)) hU hT (sg_mul4 A B)

/-- The same with the roles of `A` and `B` swapped. -/
theorem sg_core' (X Y A B : Nat) (hB : B = X + Y) (hA : A + Y = X ∨ A + X = Y) :
    X * X * (X * X) + 4 * (Y * Y * (Y * Y)) = (A * A + Y * Y) * (B * B + Y * Y) :=
  (sg_core X Y B A hB hA).trans (Nat.mul_comm (B * B + Y * Y) (A * A + Y * Y))

/-! ### From Int to Nat via absolute values -/

theorem sg_zero_sub (m : Nat) : 0 - m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := congrArg Nat.pred ih
    exact h

theorem sg_succ_sub_succ (n m : Nat) : (n + 1) - (m + 1) = n - m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := congrArg Nat.pred ih
    exact h

theorem sg_snn_zero (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [sg_zero_sub m] <;> rfl

theorem sg_snn_succ (m n : Nat) :
    Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [sg_succ_sub_succ n m, sg_succ_sub_succ m n]

theorem sg_snn (m n : Nat) :
    (Int.subNatNat m n).natAbs + n = m ∨ (Int.subNatNat m n).natAbs + m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr rfl
  | succ m ih =>
    cases n with
    | zero =>
      rw [sg_snn_zero (m + 1)]
      exact Or.inl rfl
    | succ n =>
      rw [sg_snn_succ m n]
      cases ih n with
      | inl h => exact Or.inl (congrArg Nat.succ h)
      | inr h => exact Or.inr (congrArg Nat.succ h)

theorem sg_nat : ∀ x y : Int,
    x.natAbs * x.natAbs * (x.natAbs * x.natAbs)
        + 4 * (y.natAbs * y.natAbs * (y.natAbs * y.natAbs))
      = ((x + y).natAbs * (x + y).natAbs + y.natAbs * y.natAbs)
        * ((x - y).natAbs * (x - y).natAbs + y.natAbs * y.natAbs)
  | Int.ofNat m, Int.ofNat 0 => sg_core m 0 m m rfl (Or.inl rfl)
  | Int.negSucc m, Int.ofNat 0 => sg_core (m + 1) 0 (m + 1) (m + 1) rfl (Or.inl rfl)
  | Int.ofNat m, Int.ofNat (n + 1) =>
    sg_core m (n + 1) (m + (n + 1)) (Int.subNatNat m (n + 1)).natAbs rfl (sg_snn m (n + 1))
  | Int.ofNat m, Int.negSucc n =>
    sg_core' m (n + 1) (Int.subNatNat m (n + 1)).natAbs (m + (n + 1)) rfl (sg_snn m (n + 1))
  | Int.negSucc m, Int.ofNat (n + 1) =>
    sg_core' (m + 1) (n + 1) (Int.subNatNat (n + 1) (m + 1)).natAbs (m + n + 1 + 1)
      (congrArg Nat.succ (Nat.succ_add m n)).symm (Or.symm (sg_snn (n + 1) (m + 1)))
  | Int.negSucc m, Int.negSucc n =>
    sg_core (m + 1) (n + 1) (m + n + 1 + 1) (Int.subNatNat (n + 1) (m + 1)).natAbs
      (congrArg Nat.succ (Nat.succ_add m n)).symm (Or.symm (sg_snn (n + 1) (m + 1)))

/-! ### Even powers of integers

`Int.pow` is defined by cases on the sign of the base, so we do the same. -/

theorem sg_nat_pow2 (m : Nat) : m ^ 2 = m * m := by
  have h : m ^ 2 = 1 * m * m := rfl
  exact h.trans (congrArg (fun t : Nat => t * m) (Nat.one_mul m))

theorem sg_nat_pow4 (m : Nat) : m ^ 4 = m * m * (m * m) := by
  have h : m ^ 4 = 1 * m * m * m * m := rfl
  exact h.trans ((congrArg (fun t : Nat => t * m * m * m) (Nat.one_mul m)).trans
    (sg_mul_assoc (m * m) m m))

theorem sg_pow2 : ∀ a : Int, a ^ 2 = Int.ofNat (a.natAbs * a.natAbs)
  | Int.ofNat m => by
    have h : Int.ofNat m ^ 2 = Int.ofNat (m ^ 2) := rfl
    exact h.trans (congrArg Int.ofNat (sg_nat_pow2 m))
  | Int.negSucc m => by
    have h : Int.negSucc m ^ 2 = Int.ofNat ((m + 1) ^ 2) := rfl
    exact h.trans (congrArg Int.ofNat (sg_nat_pow2 (m + 1)))

theorem sg_pow4 : ∀ a : Int,
    a ^ 4 = Int.ofNat (a.natAbs * a.natAbs * (a.natAbs * a.natAbs))
  | Int.ofNat m => by
    have h : Int.ofNat m ^ 4 = Int.ofNat (m ^ 4) := rfl
    exact h.trans (congrArg Int.ofNat (sg_nat_pow4 m))
  | Int.negSucc m => by
    have h : Int.negSucc m ^ 4 = Int.ofNat ((m + 1) ^ 4) := rfl
    exact h.trans (congrArg Int.ofNat (sg_nat_pow4 (m + 1)))

theorem sophie_germains_identity_ver_squares (x y : Int) :
    x ^ 4 + 4 * y ^ 4 = ((x + y) ^ 2 + y ^ 2) *
      ((x - y) ^ 2 + y ^ 2) := by
  rw [sg_pow4 x, sg_pow4 y, sg_pow2 (x + y), sg_pow2 (x - y), sg_pow2 y]
  have h := congrArg Int.ofNat (sg_nat x y)
  exact h

/-- info: 'sophie_germains_identity_ver_squares' does not depend on any axioms -/
#guard_msgs in
#print axioms sophie_germains_identity_ver_squares
