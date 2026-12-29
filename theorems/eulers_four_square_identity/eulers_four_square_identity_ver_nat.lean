namespace FourSq

/-! ### Axiom-free `Nat` arithmetic (the core versions use `propext`) -/

theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, mul_assoc a b c, Nat.mul_succ, Nat.mul_add]

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem add_right_cancel {a b : Nat} : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_right_cancel c (Nat.succ.inj h)

theorem sq (a : Nat) : a ^ 2 = a * a := congrArg (· * a) (Nat.one_mul a)

theorem cancel {x l r r' : Nat} (h : r = x + r') (h' : l = r') : x + l = r := h' ▸ h.symm

theorem skip {x y r r' : Nat} (h : r = x + r') : y + r = x + (y + r') := by
  rw [h, Nat.add_left_comm]

/-- Expands both sides of an equation into sums of products, then cancels the terms on the left
one by one: `skip` walks along the right side until it finds the matching term. This is much faster
than sorting the sums with `simp`. -/
macro "nat_ring" : tactic => `(tactic| (
  simp only [sq, Nat.zero_add, Nat.mul_add, add_mul, mul_assoc, Nat.mul_comm, mul_left_comm,
    Nat.add_assoc]
  with_reducible
    repeat
      apply cancel
      · repeat first | exact rfl | exact Nat.add_comm .. | apply skip
    rfl))

/-! ### Integers as differences of naturals -/

/-- `Rep i p q` says `i = p - q`. -/
inductive Rep : Int → Nat → Nat → Prop
  | pos (q k : Nat) : Rep (.ofNat k) (q + k) q
  | neg (p k : Nat) : Rep (.negSucc k) p (p + (k + 1))

theorem Rep.subNatNat (r : Nat) : ∀ m n, Rep (.subNatNat m n) (r + m) (r + n)
  | m, 0 => Int.subNatNat_of_sub_eq_zero (Nat.zero_sub m) ▸ .pos r m
  | 0, n + 1 => .neg r n
  | m + 1, n + 1 => by
    unfold Int.subNatNat
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.add_comm m, Nat.add_comm n, ← Nat.add_assoc,
      ← Nat.add_assoc]
    exact Rep.subNatNat (r + 1) m n

theorem Rep.add {i p q} (m : Nat) : Rep i p q → Rep (i + m) (p + m) q
  | .pos q k => Nat.add_assoc q k m ▸ .pos q (k + m)
  | .neg p k => .subNatNat p m (k + 1)

theorem Rep.sub {i p q} : ∀ m : Nat, Rep i p q → Rep (i - m) p (q + m)
  | 0, .pos q k => .pos q k
  | 0, .neg p k => .neg p k
  | m + 1, .pos q k => .subNatNat q k (m + 1)
  | m + 1, .neg p k => by
    rw [Nat.add_assoc, Nat.add_add_add_comm k 1 m 1]
    exact .neg p (k + m + 1)

/-- `|p - q|² + 2pq = p² + q²` -/
theorem Rep.sq {i p q} : Rep i p q → i.natAbs ^ 2 + (p * q + p * q) = p * p + q * q
  | .pos q k => by show k ^ 2 + _ = _; nat_ring
  | .neg p k => by show (k + 1) ^ 2 + _ = _; nat_ring

/-- Adds two equations of the form `n + t = s`. -/
theorem add_eqs {n t s n' t' s' : Nat} (h : n + t = s) (h' : n' + t' = s') :
    (n + n') + (t + t') = s + s' := by
  rw [Nat.add_add_add_comm, h, h']

end FourSq

open FourSq in
theorem eulers_four_square_identity_ver_nat (a b c d x y z w : Nat) :
    ((a : Int) * x - b * y - c * z - d * w).natAbs ^ 2 +
      ((a : Int) * y + b * x + c * w - d * z).natAbs ^ 2 +
      ((a : Int) * z - b * w + c * x + d * y).natAbs ^ 2 +
      ((a : Int) * w + b * z - c * y + d * x).natAbs ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
      (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  have h₁ := (Rep.pos 0 (a * x)).sub (b * y) |>.sub (c * z) |>.sub (d * w) |>.sq
  have h₂ := (Rep.pos 0 (a * y)).add (b * x) |>.add (c * w) |>.sub (d * z) |>.sq
  have h₃ := (Rep.pos 0 (a * z)).sub (b * w) |>.add (c * x) |>.add (d * y) |>.sq
  have h₄ := (Rep.pos 0 (a * w)).add (b * z) |>.sub (c * y) |>.add (d * x) |>.sq
  refine add_right_cancel _ ((add_eqs (add_eqs (add_eqs h₁ h₂) h₃) h₄).trans ?_)
  nat_ring

/-- info: 'eulers_four_square_identity_ver_nat' does not depend on any axioms -/
#guard_msgs in
#print axioms eulers_four_square_identity_ver_nat
