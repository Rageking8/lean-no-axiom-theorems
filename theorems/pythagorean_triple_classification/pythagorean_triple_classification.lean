def PythagoreanTriple (x y z : Int) : Prop :=
  x * x + y * y = z * z

namespace Pyth

/-! ### Commutative ring laws

Core's `Int` ring laws, `ac_rfl` and `omega` use `propext`. So does `simp only` when it closes a
goal with `eq_self`, so the `ring` tactics below disable that lemma and finish with `rfl`. -/

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => (congrArg (· + a * b) (nat_mul_assoc a b c)).trans (Nat.mul_add ..).symm

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a, nat_mul_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

macro "nat_ring" : tactic => `(tactic| (
  simp only [Nat.mul_add, nat_add_mul, nat_mul_assoc, nat_mul_left_comm, Nat.mul_comm, Nat.mul_one,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, -eq_self]
  try rfl))

theorem subNatNat_zero (a : Nat) : Int.subNatNat a 0 = a := by
  unfold Int.subNatNat; rw [Nat.zero_sub]; rfl

theorem subNatNat_shift (a b : Nat) : ∀ k, Int.subNatNat (a + k) (b + k) = Int.subNatNat a b
  | 0 => rfl
  | k + 1 => by
    rw [← subNatNat_shift a b k, ← Nat.add_assoc, ← Nat.add_assoc]; unfold Int.subNatNat
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diag {P : Nat → Nat → Prop} (pos : ∀ a, P a 0) (neg : ∀ b, P 0 (b + 1))
    (step : ∀ a b, P a b → P (a + 1) (b + 1)) : ∀ a b, P a b
  | a, 0 => pos a
  | 0, b + 1 => neg b
  | a + 1, b + 1 => step a b (diag pos neg step a b)

theorem subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  induction a, b using diag with
  | step a b h => rw [subNatNat_shift, h, ← subNatNat_shift _ _ 1]; congr 1 <;> nat_ring
  | _ a =>
    induction c, d using diag with
    | step c d h => rw [subNatNat_shift, h]; exact (subNatNat_shift _ _ 1).symm
    | _ c =>
      simp only [subNatNat_zero, Nat.zero_add, Nat.add_zero, -eq_self]
      first | rfl | exact congrArg Int.negSucc (Nat.succ_add a c).symm

theorem subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  induction a, b using diag with
  | step a b h => rw [subNatNat_shift, h, ← subNatNat_shift _ _ (c + d)]; congr 1 <;> nat_ring
  | _ a =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, -eq_self]
    induction c, d using diag with
    | step c d h =>
      rw [subNatNat_shift, h]
      first | exact (subNatNat_shift _ _ a).symm | exact (subNatNat_shift _ _ (a + 1)).symm
    | _ c =>
      simp only [subNatNat_zero, Nat.mul_zero, -eq_self]
      first | rfl | exact Int.negOfNat_eq_subNatNat_zero _

theorem exists_subNatNat : ∀ x : Int, ∃ a b, x = Int.subNatNat a b
  | .ofNat n => ⟨n, 0, (subNatNat_zero n).symm⟩
  | .negSucc n => ⟨0, n + 1, rfl⟩

theorem comm (x y : Int) : x + y = y + x ∧ x * y = y * x := by
  obtain ⟨a, b, rfl⟩ := exists_subNatNat x
  obtain ⟨c, d, rfl⟩ := exists_subNatNat y
  simp only [subNatNat_add, subNatNat_mul]
  constructor <;> nat_ring

theorem laws (x y z : Int) :
    x + y + z = x + (y + z) ∧ x + (y + z) = y + (x + z) ∧
    x * y * z = x * (y * z) ∧ x * (y * z) = y * (x * z) ∧
    x * (y + z) = x * y + x * z ∧ (x + y) * z = x * z + y * z := by
  obtain ⟨a, b, rfl⟩ := exists_subNatNat x
  obtain ⟨c, d, rfl⟩ := exists_subNatNat y
  obtain ⟨e, f, rfl⟩ := exists_subNatNat z
  simp only [subNatNat_add, subNatNat_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nat_ring

theorem numerals (x : Int) :
    0 * x = 0 ∧ x * 0 = 0 ∧ 1 * x = x ∧ x * 1 = x ∧ 2 * x = x + x ∧ x * 2 = x + x := by
  have two : 2 * x = x + x := (laws 1 1 x).2.2.2.2.2.trans (by rw [Int.one_mul])
  rw [(comm 0 x).2, (comm x 1).2, (comm x 2).2]
  exact ⟨Int.mul_zero x, Int.mul_zero x, Int.one_mul x, Int.one_mul x, two, two⟩

theorem sq : ∀ x : Int, x ^ 2 = x * x
  | .ofNat n => congrArg (fun k => Int.ofNat (k * n)) (Nat.one_mul n)
  | .negSucc n => congrArg (fun k => Int.ofNat (k * (n + 1))) (Nat.one_mul (n + 1))

macro "int_ring" : tactic => `(tactic| (
  try simp only [sq, numerals, laws, comm, -eq_self]
  try rfl))

/-- Close `a = d` given `h : b = c`, where `a = b` and `c = d` are ring identities. -/
macro "int_ring" "using" h:term : tactic =>
  `(tactic| exact Eq.trans (by int_ring) (Eq.trans $h (by int_ring)))

/-! ### Subtraction, cancellation and parity -/

theorem add_neg : ∀ x : Int, x + -x = 0
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) | .negSucc _ => Int.subNatNat_self _

theorem add_sub (x y : Int) : x + (y - x) = y :=
  (laws x y (-x)).2.1.trans (by rw [add_neg]; exact Int.add_zero y)

theorem add_cancel {x y : Int} (c : Int) (h : c + x = c + y) : x = y := by
  have e (z) : c + z + -c = z := Eq.trans (by int_ring) (add_sub c z)
  rw [← e x, h, e]

theorem mul_cancel {c x y : Int} (h : c * x = c * y) : c = 0 ∨ x = y := by
  rw [← add_sub y x] at h ⊢
  generalize x - y = d at *
  have h : c * d = 0 := add_cancel (c * y) (by int_ring using h.trans (Int.add_zero _).symm)
  rcases c with (_ | c) | c <;> rcases d with (_ | d) | d <;>
    first
    | exact .inl rfl
    | exact .inr (Int.add_zero y)
    | exact absurd (congrArg Int.natAbs h) (Nat.add_one_ne_zero _)

theorem halve {x y : Int} (h : x + x = y + y) : x = y :=
  (mul_cancel (c := 2) (by int_ring using h)).resolve_left (by decide)

theorem eq_mul_sub {x k m n : Int} (h : x + k * n = k * m) : x = k * (m - n) := by
  rw [← add_sub n m] at h
  exact add_cancel (k * n) (by int_ring using h)

theorem parity : ∀ x : Int, ∃ k, x = k + k ∨ x = k + k + 1 := by
  have nat (n : Nat) : ∃ k, n = k + k ∨ n = k + k + 1 := by
    induction n with
    | zero => exact ⟨0, .inl rfl⟩
    | succ n ih =>
      obtain ⟨k, rfl | rfl⟩ := ih
      · exact ⟨k, .inr rfl⟩
      · exact ⟨k + 1, .inl (by nat_ring)⟩
  rintro (n | n) <;> obtain ⟨k, rfl | rfl⟩ := nat n
  · exact ⟨k, .inl rfl⟩
  · exact ⟨k, .inr rfl⟩
  · exact ⟨.negSucc k, .inr rfl⟩
  · exact ⟨.negSucc k, .inl rfl⟩

theorem not_odd {x y : Int} (h : x + x = y + y + 1) : False := by
  rw [← add_sub y x] at h
  generalize x - y = d at h
  have h : (d + d).natAbs = 1 := congrArg _ (add_cancel (y := 1) (y + y) (by int_ring using h))
  rcases d with (_ | d) | d
  · exact Nat.zero_ne_one h
  · exact Nat.succ_succ_ne_one _ ((Nat.succ_add d (d + 1)).symm.trans h)
  · exact Nat.succ_succ_ne_one _ h

theorem odd_mul (i j : Int) : ∃ k, (i + i + 1) * (j + j + 1) = k + k + 1 :=
  ⟨i * (j + j + 1) + j, by int_ring⟩

/-! ### Factorisations of a square -/

/-- `x` and `y` are multiples `g * a`, `g * b` of a common `g`, with `a` and `b` coprime. -/
def Bezout (x y : Int) : Prop :=
  ∃ g a b u v : Int, x = g * a ∧ y = g * b ∧ u * a + v * b = 1

theorem Bezout.symm {x y : Int} : Bezout x y → Bezout y x
  | ⟨g, a, b, u, v, hx, hy, h⟩ => ⟨g, b, a, v, u, hy, hx, by int_ring using h⟩

/-- The subtractive Euclidean algorithm. -/
theorem bezout_nat : ∀ n a b : Nat, a + b ≤ n → Bezout a b
  | _, 0, b, _ => ⟨b, 0, 1, 0, 1, by int_ring, by int_ring, rfl⟩
  | _, a, 0, _ => ⟨a, 1, 0, 1, 0, by int_ring, by int_ring, rfl⟩
  | 0, _ + 1, _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, a + 1, b + 1, h => by
    have key (a k) (h : k + a + 1 + (a + 1) ≤ n + 1) :
        Bezout (k + (a + 1 : Nat)) (a + 1 : Nat) := by
      obtain ⟨g, c, d, u, v, h1, h2, h3⟩ :=
        bezout_nat n k (a + 1) (Nat.le_of_add_right_le (Nat.le_of_succ_le_succ h))
      rw [← add_sub u v] at h3
      exact ⟨g, c + d, d, u, v - u, by rw [h1, h2]; int_ring, h2, by int_ring using h3⟩
    rcases Nat.le_total a b with h' | h' <;> obtain ⟨k, rfl⟩ := Nat.exists_add_eq_of_le h' <;>
      rw [Nat.add_comm _ k] at *
    · exact (key a k (by rw [Nat.add_comm]; exact h)).symm
    · exact key b k h

theorem exists_sign : ∀ x : Int, ∃ (s : Int) (n : Nat), x = s * n ∧ s * s = 1
  | .ofNat n => ⟨1, n, (Int.one_mul _).symm, rfl⟩
  | .negSucc n => ⟨-1, n + 1, Int.neg_eq_neg_one_mul (n + 1 : Nat), rfl⟩

theorem bezout (x y : Int) : Bezout x y := by
  obtain ⟨s, m, rfl, hs⟩ := exists_sign x
  obtain ⟨t, n, rfl, ht⟩ := exists_sign y
  obtain ⟨g, a, b, u, v, h1, h2, h⟩ := bezout_nat _ m n .refl
  have h : s * s * (u * a) + t * t * (v * b) = 1 := by rw [hs, ht, Int.one_mul, Int.one_mul, h]
  exact ⟨g, s * a, t * b, s * u, t * v, by rw [h1]; int_ring, by rw [h2]; int_ring,
    by int_ring using h⟩

theorem coprime {a b u v x y : Int} (h : u * a + v * b = 1) (H : a * x = b * y) :
    ∃ w, x = b * w ∧ y = a * w := by
  have e (z) : z = u * (a * z) + v * (b * z) :=
    (Int.one_mul z).symm.trans (by rw [← h]; int_ring)
  exact ⟨u * y + v * x, (e x).trans (by rw [H]; int_ring), (e y).trans (by rw [← H]; int_ring)⟩

theorem square_factors {p q y : Int} (H : p * q = y * y) :
    ∃ h a b, p = h * (a * a) ∧ q = h * (b * b) ∧ y = h * (a * b) := by
  obtain ⟨g, a, b, u, v, rfl, rfl, h⟩ := bezout p y
  rcases mul_cancel (c := g) (x := a * q) (y := b * (g * b)) (by int_ring using H) with rfl | H
  · exact ⟨q, 0, 1, by int_ring, by int_ring, by int_ring⟩
  · obtain ⟨w, rfl, h1⟩ := coprime h H
    obtain ⟨k, rfl, rfl⟩ := coprime h (h1.symm.trans (comm ..).2)
    exact ⟨k, a, b, by int_ring, by int_ring, by int_ring⟩

theorem identity (k m n : Int) :
    k * (m ^ 2 - n ^ 2) * (k * (m ^ 2 - n ^ 2)) + k * (2 * m * n) * (k * (2 * m * n)) =
      k * (m ^ 2 + n ^ 2) * (k * (m ^ 2 + n ^ 2)) := by
  rw [show k * (2 * m * n) * (k * (2 * m * n)) = 2 * 2 * k * k * m ^ 2 * n ^ 2 by int_ring]
  have h := add_sub (n ^ 2) (m ^ 2)
  generalize m ^ 2 - n ^ 2 = d at *
  rw [← h]; int_ring

end Pyth

open Pyth in
theorem pythagorean_triple_classification (x y z : Int) :
    PythagoreanTriple x y z ↔ ∃ k m n : Int,
      (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨
      x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧
      (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2)) := by
  constructor
  · -- `(z - x) * (z + x) = y * y`, so `z - x = h * a²`, `z + x = h * b²` and `y = h * a * b`.
    intro (H : x * x + y * y = z * z)
    rw [← add_sub x z] at H ⊢
    generalize z - x = p at *
    obtain ⟨h, a, b, rfl, h2, rfl⟩ := square_factors (p := p) (q := p + (x + x)) (y := y)
      (add_cancel (x * x) (by int_ring using H.symm))
    clear H
    obtain ⟨k, rfl | hk⟩ := parity h
    · have h3 : x + k * a ^ 2 = k * b ^ 2 := halve (by int_ring using h2)
      have h4 : x + k * a ^ 2 + k * a ^ 2 = k * (b ^ 2 + a ^ 2) := by rw [h3]; int_ring
      exact ⟨k, b, a, .inl ⟨eq_mul_sub h3, by int_ring⟩, .inl (by int_ring using h4)⟩
    · rw [← add_sub a b] at *
      generalize b - a = d at *
      have h3 : x + x = h * (d * (a + a + d)) := add_cancel (h * (a * a)) (by int_ring using h2)
      obtain ⟨n, rfl | rfl⟩ := parity d
      · obtain rfl : x = h * (2 * (a + n) * n) := halve (by int_ring using h3)
        exact ⟨h, a + n, n, .inr ⟨rfl, eq_mul_sub (by int_ring)⟩, .inl (by int_ring)⟩
      · obtain ⟨i, hi⟩ := odd_mul n (a + n)
        obtain ⟨j, hj⟩ := odd_mul k i
        rw [show a + a + (n + n + 1) = a + n + (a + n) + 1 by int_ring, hi, hk, hj] at h3
        exact (not_odd h3).elim
  · intro ⟨k, m, n, hxy, hz⟩
    have hz : k * (m ^ 2 + n ^ 2) * (k * (m ^ 2 + n ^ 2)) = z * z := by
      rcases hz with rfl | rfl
      · rfl
      · generalize m ^ 2 + n ^ 2 = s
        have h : k * k * (s * s) = -k * -k * (s * s) := by rcases k with (_ | k) | k <;> rfl
        int_ring using h
    rw [PythagoreanTriple, ← hz, ← identity]
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (comm ..).1

/-- info: 'pythagorean_triple_classification' does not depend on any axioms -/
#guard_msgs in
#print axioms pythagorean_triple_classification
