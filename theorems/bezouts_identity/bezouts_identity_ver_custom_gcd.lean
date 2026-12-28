def IntGcd (a b : Int) : Nat :=
  go a.natAbs a.natAbs b.natAbs
where
  go : Nat → Nat → Nat → Nat
    | 0,        _,     b => b
    | _ + 1,    0,     b => b
    | fuel + 1, a + 1, b => go fuel (b % (a + 1)) (a + 1)

/-! Everything is proved from axiom-free lemmas only. Many familiar core lemmas
(`Nat.div_add_mod`, `Nat.mul_assoc`, `Int.mul_comm`, ...) depend on `propext`,
so small replacements are proved here. -/

theorem my_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem my_mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, my_mul_assoc a b c]

theorem my_sub_add_cancel : ∀ n m : Nat, m ≤ n → n - m + m = n
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, m + 1, h => absurd h (Nat.not_succ_le_zero m)
  | n + 1, m + 1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (my_sub_add_cancel n m (Nat.le_of_succ_le_succ h))

theorem my_sub_add_eq_zero (g : Nat) : ∀ m : Nat, m - (m + g) = 0
  | 0 => Nat.zero_sub _
  | m + 1 => by
    rw [Nat.add_right_comm, Nat.succ_sub_succ]
    exact my_sub_add_eq_zero g m

theorem my_add_sub_cancel_left (g : Nat) : ∀ m : Nat, m + g - m = g
  | 0 => Nat.zero_add g
  | m + 1 => by
    rw [Nat.add_right_comm, Nat.succ_sub_succ]
    exact my_add_sub_cancel_left g m

/-- Division with remainder for the recursion underlying `%`. -/
theorem modCore_go_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = y * q + Nat.modCore.go y hy fuel x h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, x, h => by
    show ∃ q, x = y * q + dite (y ≤ x) (fun _ => Nat.modCore.go y hy fuel (x - y) _) (fun _ => x)
    match Nat.decLe y x with
    | .isTrue hle =>
      have ⟨q, hq⟩ := modCore_go_spec y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hle h)
      refine ⟨q + 1, ?_⟩
      show x = y * (q + 1) + Nat.modCore.go y hy fuel (x - y) _
      rw [Nat.mul_succ, Nat.add_right_comm, ← hq, my_sub_add_cancel x y hle]
    | .isFalse _ => exact ⟨0, (Nat.zero_add x).symm⟩

theorem modCore_spec (x y : Nat) (hy : 0 < y) : ∃ q, x = y * q + Nat.modCore x y := by
  unfold Nat.modCore
  match Nat.decLt 0 y with
  | .isTrue _ => exact modCore_go_spec y hy (x + 1) x (Nat.lt_succ_self x)
  | .isFalse h => exact absurd hy h

theorem mod_spec (y : Nat) (hy : 0 < y) : ∀ x : Nat, ∃ q, x = y * q + x % y
  | 0 => ⟨0, rfl⟩
  | x + 1 => by
    show ∃ q, x + 1 = y * q + ite (y ≤ x + 1) (Nat.modCore (x + 1) y) (x + 1)
    match Nat.decLe y (x + 1) with
    | .isTrue _ => exact modCore_spec (x + 1) y hy
    | .isFalse _ => exact ⟨0, (Nat.zero_add _).symm⟩

/-- Subtraction-free Bézout for the worker function, over `Nat`. -/
theorem go_bezout : ∀ fuel a b : Nat, a ≤ fuel →
    (∃ x y : Nat, a * x = b * y + IntGcd.go fuel a b) ∨
    (∃ x y : Nat, b * y = a * x + IntGcd.go fuel a b)
  | 0, 0, b, _ => .inr ⟨0, 1, by rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]; rfl⟩
  | _ + 1, 0, b, _ => .inr ⟨0, 1, by rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]; rfl⟩
  | 0, a + 1, _, h => absurd h (Nat.not_succ_le_zero a)
  | fuel + 1, a + 1, b, h => by
    have hr : b % (a + 1) ≤ fuel :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a)) h)
    have ⟨q, hq⟩ := mod_spec (a + 1) (Nat.succ_pos a) b
    have hb : ∀ x, b * x = (a + 1) * (q * x) + b % (a + 1) * x := fun x =>
      (congrArg (· * x) hq).trans (by
        show ((a + 1) * q + b % (a + 1)) * x = _
        rw [my_add_mul, my_mul_assoc])
    show (∃ x y : Nat, (a + 1) * x = b * y + IntGcd.go fuel (b % (a + 1)) (a + 1)) ∨
      (∃ x y : Nat, b * y = (a + 1) * x + IntGcd.go fuel (b % (a + 1)) (a + 1))
    match go_bezout fuel (b % (a + 1)) (a + 1) hr with
    | .inl ⟨x, y, e⟩ =>
      exact .inr ⟨q * x + y, x, by rw [hb, e, Nat.mul_add, Nat.add_assoc]⟩
    | .inr ⟨x, y, e⟩ =>
      exact .inl ⟨q * x + y, x, by rw [hb, Nat.mul_add, e, Nat.add_assoc]⟩

/-- `|a| * n` is an integer multiple of `a`. -/
theorem exists_mul_pos (a : Int) (n : Nat) : ∃ x : Int, a * x = ((a.natAbs * n : Nat) : Int) :=
  match a, n with
  | .ofNat _, n => ⟨n, rfl⟩
  | .negSucc _, 0 => ⟨0, rfl⟩
  | .negSucc _, n + 1 => ⟨.negSucc n, rfl⟩

/-- `-(|a| * n)` is an integer multiple of `a`. -/
theorem exists_mul_neg (a : Int) (n : Nat) : ∃ x : Int, a * x = -((a.natAbs * n : Nat) : Int) :=
  match a, n with
  | .ofNat _, 0 => ⟨0, rfl⟩
  | .ofNat _, n + 1 => ⟨.negSucc n, rfl⟩
  | .negSucc _, n => ⟨n, rfl⟩

theorem subNatNat_cancel (m g : Nat) : Int.subNatNat (m + g) m = (g : Int) := by
  unfold Int.subNatNat
  rw [my_sub_add_eq_zero, my_add_sub_cancel_left]
  rfl

theorem cancel_right : ∀ m g : Nat, ((m + g : Nat) : Int) + -(m : Int) = g
  | 0, g => congrArg Int.ofNat (Nat.zero_add g)
  | m + 1, g => subNatNat_cancel (m + 1) g

theorem cancel_left : ∀ m g : Nat, -(m : Int) + ((m + g : Nat) : Int) = g
  | 0, g => congrArg Int.ofNat ((Nat.zero_add _).trans (Nat.zero_add g))
  | m + 1, g => subNatNat_cancel (m + 1) g

theorem bezouts_identity_ver_custom_gcd (a b : Int) :
    ∃ x y : Int, a * x + b * y = IntGcd a b := by
  match go_bezout a.natAbs a.natAbs b.natAbs (Nat.le_refl _) with
  | .inl ⟨x, y, e⟩ =>
    have ⟨x', hx⟩ := exists_mul_pos a x
    have ⟨y', hy⟩ := exists_mul_neg b y
    exact ⟨x', y', by rw [hx, hy, e]; exact cancel_right _ _⟩
  | .inr ⟨x, y, e⟩ =>
    have ⟨x', hx⟩ := exists_mul_neg a x
    have ⟨y', hy⟩ := exists_mul_pos b y
    exact ⟨x', y', by rw [hx, hy, e]; exact cancel_left _ _⟩

/-- info: 'bezouts_identity_ver_custom_gcd' does not depend on any axioms -/
#guard_msgs in
#print axioms bezouts_identity_ver_custom_gcd
