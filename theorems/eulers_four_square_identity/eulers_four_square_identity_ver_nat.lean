/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-22 without mathlib)

Lean version: 4.39.0-nightly-2026-12-22
Lean git hash: c6b28d598c8a3915088ccfa2a7ecc2080a8eb285
-/

namespace FourSq

/-! ### Axiom-free `Nat` arithmetic (several core versions use `propext`) -/

theorem mul_add' (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * (b + c) + a = a * b + (a * c + a)
    rw [ih, Nat.add_assoc]

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, mul_add', Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * b * c + a * b = a * (b * c + b)
    rw [ih, mul_add']

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', Nat.mul_comm a b, mul_assoc']

theorem add_left_comm' (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem add_right_cancel' {a b : Nat} : ∀ c : Nat, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_right_cancel' c (Nat.succ.inj h)

theorem sq (a : Nat) : a ^ 2 = a * a := by
  show 1 * a * a = a * a
  rw [Nat.one_mul]

/-- `(s₁ + t₁) + (s₂ + t₂) = (s₁ + s₂) + (t₁ + t₂)` -/
theorem add_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, add_left_comm' b c d]

theorem add_swap4 (a b c d e f g h : Nat) :
    (a + b + c + d) + (e + f + g + h) = (a + e) + (b + f) + (c + g) + (d + h) := by
  rw [add_swap (a + b + c) d (e + f + g) h, add_swap (a + b) c (e + f) g, add_swap a b e f]

/-! ### Integers as differences of naturals -/

/-- `Rep i p q` says `i = p - q`. -/
def Rep : Int → Nat → Nat → Prop
  | Int.ofNat k, p, q => p = q + k
  | Int.negSucc k, p, q => q = p + (k + 1)

theorem Rep.shift {i : Int} {p q : Nat} (r : Nat) (h : Rep i p q) :
    Rep i (r + p) (r + q) := by
  cases i with
  | ofNat k =>
    have h : p = q + k := h
    show r + p = r + q + k
    rw [h, Nat.add_assoc]
  | negSucc k =>
    have h : q = p + (k + 1) := h
    show r + q = r + p + (k + 1)
    rw [h, Nat.add_assoc]

theorem rep_subNatNat : ∀ m n : Nat, Rep (Int.subNatNat m n) m n
  | m, 0 => by
    have h : Int.subNatNat m 0 = Int.ofNat m := by
      unfold Int.subNatNat
      rw [Nat.zero_sub]
      rfl
    rw [h]
    exact (Nat.zero_add m).symm
  | 0, n + 1 => (Nat.zero_add (n + 1)).symm
  | m + 1, n + 1 => by
    have h : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    rw [h, Nat.add_comm m 1, Nat.add_comm n 1]
    exact (rep_subNatNat m n).shift 1

theorem rep_ofNat (n : Nat) : Rep (Int.ofNat n) n 0 := (Nat.zero_add n).symm

theorem Rep.add {i : Int} {p q : Nat} (h : Rep i p q) (m : Nat) :
    Rep (i + Int.ofNat m) (p + m) q := by
  cases i with
  | ofNat k =>
    have h : p = q + k := h
    show p + m = q + (k + m)
    rw [h, Nat.add_assoc]
  | negSucc k =>
    have h : q = p + (k + 1) := h
    rw [h]
    exact (rep_subNatNat m (k + 1)).shift p

theorem Rep.sub {i : Int} {p q : Nat} (h : Rep i p q) (m : Nat) :
    Rep (i - Int.ofNat m) p (q + m) := by
  cases m with
  | zero =>
    cases i with
    | ofNat k => exact h
    | negSucc k => exact h
  | succ m =>
    cases i with
    | ofNat k =>
      have h : p = q + k := h
      rw [h]
      exact (rep_subNatNat k (m + 1)).shift q
    | negSucc k =>
      have h : q = p + (k + 1) := h
      show q + (m + 1) = p + (k + m + 1 + 1)
      rw [h, Nat.add_assoc, add_swap k 1 m 1]

theorem sq_aux (q k : Nat) :
    k * k + ((q + k) * q + (q + k) * q) = (q + k) * (q + k) + q * q := by
  conv => lhs; simp only [mul_add', add_mul', Nat.mul_comm, Nat.add_assoc, Nat.add_comm, add_left_comm']
  conv => rhs; simp only [mul_add', add_mul', Nat.mul_comm, Nat.add_assoc, Nat.add_comm, add_left_comm']

/-- `|p - q|² + 2pq = p² + q²` -/
theorem Rep.sq {i : Int} {p q : Nat} (h : Rep i p q) :
    i.natAbs ^ 2 + (p * q + p * q) = p * p + q * q := by
  rw [FourSq.sq]
  cases i with
  | ofNat k =>
    have h : p = q + k := h
    rw [h]
    exact sq_aux q k
  | negSucc k =>
    have h : q = p + (k + 1) := h
    rw [h, Nat.mul_comm p, Nat.add_comm (p * p)]
    exact sq_aux p (k + 1)

theorem sq_three (u v w : Nat) :
    (u + v + w) * (u + v + w) =
      (u * u + v * v + w * w) + ((u * v + u * w + v * w) + (u * v + u * w + v * w)) := by
  conv =>
    lhs
    simp only [Nat.zero_add, mul_add', add_mul']
    simp only [mul_assoc', Nat.mul_comm, mul_left_comm']
    simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']
  conv =>
    rhs
    simp only [Nat.zero_add, mul_add', add_mul']
    simp only [mul_assoc', Nat.mul_comm, mul_left_comm']
    simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']

/-- Regroup a 4 × 4 table of summands. -/
theorem regroup (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄ : Nat) :
    (p₁ + p₂ + p₃ + p₄) + (q₁ + q₂ + q₃ + q₄) + (r₁ + r₂ + r₃ + r₄) + (s₁ + s₂ + s₃ + s₄) =
      (p₁ + (q₂ + r₃ + s₄)) + ((q₁ + p₂ + s₃) + r₄) + ((r₁ + p₃ + q₄) + s₂) +
        ((s₁ + r₂ + p₄) + q₃) := by
  conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']
  conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']

theorem mul_sq (a x : Nat) : a * a * (x * x) = a * x * (a * x) := by
  rw [mul_assoc', mul_assoc', mul_left_comm' a x x]

/-- The sixteen square terms. -/
theorem squares (a b c d x y z w : Nat) :
    (a * a + b * b + c * c + d * d) * (x * x + y * y + z * z + w * w) =
      (a * x * (a * x) + (b * y * (b * y) + c * z * (c * z) + d * w * (d * w))) +
      ((a * y * (a * y) + b * x * (b * x) + c * w * (c * w)) + d * z * (d * z)) +
      ((a * z * (a * z) + c * x * (c * x) + d * y * (d * y)) + b * w * (b * w)) +
      ((a * w * (a * w) + b * z * (b * z) + d * x * (d * x)) + c * y * (c * y)) := by
  simp only [add_mul', mul_add']
  rw [mul_sq a x, mul_sq b x, mul_sq c x, mul_sq d x,
    mul_sq a y, mul_sq b y, mul_sq c y, mul_sq d y,
    mul_sq a z, mul_sq b z, mul_sq c z, mul_sq d z,
    mul_sq a w, mul_sq b w, mul_sq c w, mul_sq d w]
  exact regroup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The twelve cross terms. -/
theorem crosses (a b c d x y z w : Nat) :
    a * x * (b * y + c * z + d * w) + (a * y + b * x + c * w) * (d * z) +
      (a * z + c * x + d * y) * (b * w) + (a * w + b * z + d * x) * (c * y) =
    (b * y * (c * z) + b * y * (d * w) + c * z * (d * w)) +
      (a * y * (b * x) + a * y * (c * w) + b * x * (c * w)) +
      (a * z * (c * x) + a * z * (d * y) + c * x * (d * y)) +
      (a * w * (b * z) + a * w * (d * x) + b * z * (d * x)) := by
  conv =>
    lhs
    simp only [Nat.zero_add, mul_add', add_mul']
    simp only [mul_assoc', Nat.mul_comm, mul_left_comm']
    simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']
  conv =>
    rhs
    simp only [Nat.zero_add, mul_add', add_mul']
    simp only [mul_assoc', Nat.mul_comm, mul_left_comm']
    simp only [Nat.add_assoc, Nat.add_comm, add_left_comm']

theorem add_right_swap (s t r : Nat) : s + t + r = s + r + t := by
  rw [Nat.add_assoc, Nat.add_comm t r, Nat.add_assoc]

theorem assemble (s₀ S₁ S₂ S₃ S₄ r₂ r₃ r₄ T₁ T₂ T₃ T₄ : Nat) :
    ((s₀ + S₁) + (S₂ + r₂) + (S₃ + r₃) + (S₄ + r₄)) +
        ((T₁ + T₂ + T₃ + T₄) + (T₁ + T₂ + T₃ + T₄)) =
      (s₀ + (S₁ + (T₁ + T₁))) + ((S₂ + (T₂ + T₂)) + r₂) + ((S₃ + (T₃ + T₃)) + r₃) +
        ((S₄ + (T₄ + T₄)) + r₄) := by
  rw [← Nat.add_assoc s₀ S₁, add_right_swap S₂ _ r₂, add_right_swap S₃ _ r₃,
    add_right_swap S₄ _ r₄, add_swap4 T₁, add_swap4 (s₀ + S₁)]

/-- The identity over `Nat`, with all negative terms moved across. -/
theorem nat_identity (a b c d x y z w : Nat) :
    (a * a + b * b + c * c + d * d) * (x * x + y * y + z * z + w * w) +
      ((a * x * (0 + b * y + c * z + d * w) + a * x * (0 + b * y + c * z + d * w)) +
       ((a * y + b * x + c * w) * (0 + d * z) + (a * y + b * x + c * w) * (0 + d * z)) +
       ((a * z + c * x + d * y) * (0 + b * w) + (a * z + c * x + d * y) * (0 + b * w)) +
       ((a * w + b * z + d * x) * (0 + c * y) + (a * w + b * z + d * x) * (0 + c * y))) =
    (a * x * (a * x) + (0 + b * y + c * z + d * w) * (0 + b * y + c * z + d * w)) +
    ((a * y + b * x + c * w) * (a * y + b * x + c * w) + (0 + d * z) * (0 + d * z)) +
    ((a * z + c * x + d * y) * (a * z + c * x + d * y) + (0 + b * w) * (0 + b * w)) +
    ((a * w + b * z + d * x) * (a * w + b * z + d * x) + (0 + c * y) * (0 + c * y)) := by
  rw [Nat.zero_add (b * y), Nat.zero_add (d * z), Nat.zero_add (b * w), Nat.zero_add (c * y),
    ← add_swap4, crosses, squares, sq_three (b * y), sq_three (a * y), sq_three (a * z),
    sq_three (a * w)]
  exact assemble _ _ _ _ _ _ _ _ _ _ _ _

end FourSq

open FourSq in
theorem eulers_four_square_identity_ver_nat (a b c d x y z w : Nat) :
    ((a : Int) * x - b * y - c * z - d * w).natAbs ^ 2 +
      ((a : Int) * y + b * x + c * w - d * z).natAbs ^ 2 +
      ((a : Int) * z - b * w + c * x + d * y).natAbs ^ 2 +
      ((a : Int) * w + b * z - c * y + d * x).natAbs ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
      (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  have h1 : Rep ((a : Int) * x - b * y - c * z - d * w) _ _ :=
    (((rep_ofNat (a * x)).sub (b * y)).sub (c * z)).sub (d * w)
  have h2 : Rep ((a : Int) * y + b * x + c * w - d * z) _ _ :=
    (((rep_ofNat (a * y)).add (b * x)).add (c * w)).sub (d * z)
  have h3 : Rep ((a : Int) * z - b * w + c * x + d * y) _ _ :=
    (((rep_ofNat (a * z)).sub (b * w)).add (c * x)).add (d * y)
  have h4 : Rep ((a : Int) * w + b * z - c * y + d * x) _ _ :=
    (((rep_ofNat (a * w)).add (b * z)).sub (c * y)).add (d * x)
  have e1 := h1.sq
  have e2 := h2.sq
  have e3 := h3.sq
  have e4 := h4.sq
  rw [sq a, sq b, sq c, sq d, sq x, sq y, sq z, sq w]
  refine add_right_cancel' _ (Eq.trans ?_ (nat_identity a b c d x y z w).symm)
  rw [← e1, ← e2, ← e3, ← e4]
  exact add_swap4 _ _ _ _ _ _ _ _

/-- info: 'eulers_four_square_identity_ver_nat' does not depend on any axioms -/
#guard_msgs in
#print axioms eulers_four_square_identity_ver_nat
