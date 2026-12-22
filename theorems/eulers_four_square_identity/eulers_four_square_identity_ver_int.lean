/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-22 without mathlib)

Lean version: 4.39.0-nightly-2026-12-22
Lean git hash: c6b28d598c8a3915088ccfa2a7ecc2080a8eb285
-/

namespace FourSq

/-! ### Natural number facts -/

theorem nzsub (n : Nat) : 0 - n = 0 := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    have h : Nat.pred (0 - n) = Nat.pred 0 := congrArg Nat.pred ih
    exact h

theorem ndist (k m n : Nat) : k * (m + n) = k * m + k * n := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    show k * (m + n) + k = k * m + (k * n + k)
    rw [ih, Nat.add_assoc (k * m) (k * n) k]

theorem nassoc (m n k : Nat) : m * n * k = m * (n * k) := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    show m * n * k + m * n = m * (n * k + n)
    rw [ih, ndist m (n * k) n]

theorem ncase (t : Nat) : t = 0 ∨ ∃ k, t = Nat.succ k := by
  cases t with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨k, rfl⟩

theorem diag (P : Nat → Nat → Prop) (h0 : ∀ m, P m 0) (h1 : ∀ n, P 0 (n + 1))
    (hs : ∀ m n, P m n → P (m + 1) (n + 1)) : ∀ m n, P m n := by
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => exact h0 0
    | succ n => exact h1 n
  | succ m ih =>
    intro n
    cases n with
    | zero => exact h0 (m + 1)
    | succ n => exact hs m n (ih n)

/-! ### `Int.subNatNat m n` represents `m - n` -/

theorem f_z (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  have h : Int.subNatNat m 0 = ((m - 0 : Nat) : Int) := Int.subNatNat_of_sub_eq_zero (nzsub m)
  exact h

theorem f_zs (n : Nat) : Int.subNatNat 0 (n + 1) = Int.negSucc n := by
  have h : (n + 1) - 0 = Nat.succ n := rfl
  exact Int.subNatNat_of_sub_eq_succ h

theorem f_neg (k : Nat) : Int.subNatNat 0 k = Int.negOfNat k := by
  cases k with
  | zero => exact f_z 0
  | succ k => exact f_zs k

theorem f_succ (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  have e1 : (n + 1) - (m + 1) = n - m := Nat.succ_sub_succ_eq_sub n m
  have e2 : (m + 1) - (n + 1) = m - n := Nat.succ_sub_succ_eq_sub m n
  cases ncase (n - m) with
  | inl h =>
    have h1 : Int.subNatNat (m + 1) (n + 1) = (((m + 1) - (n + 1) : Nat) : Int) :=
      Int.subNatNat_of_sub_eq_zero (e1.trans h)
    have h2 : Int.subNatNat m n = ((m - n : Nat) : Int) := Int.subNatNat_of_sub_eq_zero h
    rw [h1, h2, e2]
  | inr h =>
    cases h with
    | intro k h =>
      have h1 : Int.subNatNat (m + 1) (n + 1) = Int.negSucc k :=
        Int.subNatNat_of_sub_eq_succ (e1.trans h)
      have h2 : Int.subNatNat m n = Int.negSucc k := Int.subNatNat_of_sub_eq_succ h
      exact h1.trans h2.symm

theorem f_add (m n k : Nat) : Int.subNatNat (m + k) (n + k) = Int.subNatNat m n := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    have h : Int.subNatNat (m + k + 1) (n + k + 1) = Int.subNatNat (m + k) (n + k) := f_succ (m + k) (n + k)
    exact h.trans ih

theorem f_self (k : Nat) : Int.subNatNat k k = 0 := by
  have h : Int.subNatNat (0 + k) (0 + k) = Int.subNatNat 0 0 := f_add 0 0 k
  rewrite [Nat.zero_add k] at h
  exact h.trans (f_z 0)

theorem add1 (m p q : Nat) : Int.ofNat m + Int.subNatNat p q = Int.subNatNat (m + p) q := by
  have h0 : ∀ p, Int.ofNat m + Int.subNatNat p 0 = Int.subNatNat (m + p) 0 := by
    intro p
    have e : Int.ofNat m + Int.ofNat p = Int.ofNat (m + p) := rfl
    rw [f_z p, f_z (m + p), e]
  have h1 : ∀ q, Int.ofNat m + Int.subNatNat 0 (q + 1) = Int.subNatNat (m + 0) (q + 1) := by
    intro q
    have e : Int.ofNat m + Int.negSucc q = Int.subNatNat (m + 0) (q + 1) := rfl
    rw [f_zs q, e]
  have hs : ∀ p q, Int.ofNat m + Int.subNatNat p q = Int.subNatNat (m + p) q →
      Int.ofNat m + Int.subNatNat (p + 1) (q + 1) = Int.subNatNat (m + (p + 1)) (q + 1) := by
    intro p q h
    have e : Int.subNatNat (m + (p + 1)) (q + 1) = Int.subNatNat (m + p) q := f_succ (m + p) q
    rewrite [f_succ p q, e]
    exact h
  exact diag (fun p q => Int.ofNat m + Int.subNatNat p q = Int.subNatNat (m + p) q) h0 h1 hs p q

theorem add2 (n p q : Nat) : Int.negSucc n + Int.subNatNat p q = Int.subNatNat p (n + 1 + q) := by
  have h0 : ∀ p, Int.negSucc n + Int.subNatNat p 0 = Int.subNatNat p (n + 1 + 0) := by
    intro p
    have e : Int.negSucc n + Int.ofNat p = Int.subNatNat p (n + 1 + 0) := rfl
    rw [f_z p, e]
  have h1 : ∀ q, Int.negSucc n + Int.subNatNat 0 (q + 1) = Int.subNatNat 0 (n + 1 + (q + 1)) := by
    intro q
    have e1 : Int.negSucc n + Int.negSucc q = Int.negSucc (Nat.succ (n + q)) := rfl
    have e2 : Int.subNatNat 0 (n + 1 + (q + 1)) = Int.negSucc (n + 1 + q) := f_zs (n + 1 + q)
    have e3 : n + 1 + q = Nat.succ (n + q) := Nat.succ_add n q
    rw [f_zs q, e1, e2, e3]
  have hs : ∀ p q, Int.negSucc n + Int.subNatNat p q = Int.subNatNat p (n + 1 + q) →
      Int.negSucc n + Int.subNatNat (p + 1) (q + 1) = Int.subNatNat (p + 1) (n + 1 + (q + 1)) := by
    intro p q h
    have e : Int.subNatNat (p + 1) (n + 1 + (q + 1)) = Int.subNatNat p (n + 1 + q) := f_succ p (n + 1 + q)
    rewrite [f_succ p q, e]
    exact h
  exact diag (fun p q => Int.negSucc n + Int.subNatNat p q = Int.subNatNat p (n + 1 + q)) h0 h1 hs p q

theorem addf (m n p q : Nat) : Int.subNatNat m n + Int.subNatNat p q = Int.subNatNat (m + p) (n + q) := by
  have h0 : ∀ m, Int.subNatNat m 0 + Int.subNatNat p q = Int.subNatNat (m + p) (0 + q) := by
    intro m
    rw [f_z m, add1 m p q, Nat.zero_add q]
  have h1 : ∀ n, Int.subNatNat 0 (n + 1) + Int.subNatNat p q = Int.subNatNat (0 + p) (n + 1 + q) := by
    intro n
    rw [f_zs n, add2 n p q, Nat.zero_add p]
  have hs : ∀ m n, Int.subNatNat m n + Int.subNatNat p q = Int.subNatNat (m + p) (n + q) →
      Int.subNatNat (m + 1) (n + 1) + Int.subNatNat p q = Int.subNatNat (m + 1 + p) (n + 1 + q) := by
    intro m n h
    have a1 : m + 1 + p = m + p + 1 := Nat.succ_add m p
    have a2 : n + 1 + q = n + q + 1 := Nat.succ_add n q
    rewrite [a1, a2, f_succ (m + p) (n + q), f_succ m n]
    exact h
  exact diag (fun m n => Int.subNatNat m n + Int.subNatNat p q = Int.subNatNat (m + p) (n + q)) h0 h1 hs m n

theorem mul1 (m p q : Nat) : Int.ofNat m * Int.subNatNat p q = Int.subNatNat (m * p) (m * q) := by
  have h0 : ∀ p, Int.ofNat m * Int.subNatNat p 0 = Int.subNatNat (m * p) (m * 0) := by
    intro p
    have e : Int.ofNat m * Int.ofNat p = Int.ofNat (m * p) := rfl
    have e2 : Int.subNatNat (m * p) (m * 0) = Int.ofNat (m * p) := f_z (m * p)
    rw [f_z p, e, e2]
  have h1 : ∀ q, Int.ofNat m * Int.subNatNat 0 (q + 1) = Int.subNatNat (m * 0) (m * (q + 1)) := by
    intro q
    have e : Int.ofNat m * Int.negSucc q = Int.negOfNat (m * (q + 1)) := rfl
    have e2 : Int.subNatNat (m * 0) (m * (q + 1)) = Int.negOfNat (m * (q + 1)) := f_neg (m * (q + 1))
    rw [f_zs q, e, e2]
  have hs : ∀ p q, Int.ofNat m * Int.subNatNat p q = Int.subNatNat (m * p) (m * q) →
      Int.ofNat m * Int.subNatNat (p + 1) (q + 1) = Int.subNatNat (m * (p + 1)) (m * (q + 1)) := by
    intro p q h
    have e : Int.subNatNat (m * (p + 1)) (m * (q + 1)) = Int.subNatNat (m * p) (m * q) := f_add (m * p) (m * q) m
    rewrite [f_succ p q, e]
    exact h
  exact diag (fun p q => Int.ofNat m * Int.subNatNat p q = Int.subNatNat (m * p) (m * q)) h0 h1 hs p q

theorem mul2 (n p q : Nat) : Int.negSucc n * Int.subNatNat p q = Int.subNatNat ((n + 1) * q) ((n + 1) * p) := by
  have h0 : ∀ p, Int.negSucc n * Int.subNatNat p 0 = Int.subNatNat ((n + 1) * 0) ((n + 1) * p) := by
    intro p
    have e : Int.negSucc n * Int.ofNat p = Int.negOfNat ((n + 1) * p) := rfl
    have e2 : Int.subNatNat ((n + 1) * 0) ((n + 1) * p) = Int.negOfNat ((n + 1) * p) := f_neg ((n + 1) * p)
    rw [f_z p, e, e2]
  have h1 : ∀ q, Int.negSucc n * Int.subNatNat 0 (q + 1) = Int.subNatNat ((n + 1) * (q + 1)) ((n + 1) * 0) := by
    intro q
    have e : Int.negSucc n * Int.negSucc q = Int.ofNat ((n + 1) * (q + 1)) := rfl
    have e2 : Int.subNatNat ((n + 1) * (q + 1)) ((n + 1) * 0) = Int.ofNat ((n + 1) * (q + 1)) :=
      f_z ((n + 1) * (q + 1))
    rw [f_zs q, e, e2]
  have hs : ∀ p q, Int.negSucc n * Int.subNatNat p q = Int.subNatNat ((n + 1) * q) ((n + 1) * p) →
      Int.negSucc n * Int.subNatNat (p + 1) (q + 1) = Int.subNatNat ((n + 1) * (q + 1)) ((n + 1) * (p + 1)) := by
    intro p q h
    have e : Int.subNatNat ((n + 1) * (q + 1)) ((n + 1) * (p + 1)) = Int.subNatNat ((n + 1) * q) ((n + 1) * p) :=
      f_add ((n + 1) * q) ((n + 1) * p) (n + 1)
    rewrite [f_succ p q, e]
    exact h
  exact diag (fun p q => Int.negSucc n * Int.subNatNat p q = Int.subNatNat ((n + 1) * q) ((n + 1) * p)) h0 h1 hs p q

theorem mul3 (k p q : Nat) : Int.negOfNat k * Int.subNatNat p q = Int.subNatNat (k * q) (k * p) := by
  cases k with
  | zero =>
    have h : Int.ofNat 0 * Int.subNatNat p q = Int.subNatNat (0 * p) (0 * q) := mul1 0 p q
    have e1 : Int.subNatNat (0 * p) (0 * q) = Int.subNatNat (0 * q) (0 * p) := by
      rw [Nat.zero_mul p, Nat.zero_mul q]
    exact h.trans e1
  | succ k => exact mul2 k p q

theorem negf (m n : Nat) : -(Int.subNatNat m n) = Int.subNatNat n m := by
  have h0 : ∀ m, -(Int.subNatNat m 0) = Int.subNatNat 0 m := by
    intro m
    have e : -(Int.ofNat m) = Int.negOfNat m := rfl
    rw [f_z m, e, f_neg m]
  have h1 : ∀ n, -(Int.subNatNat 0 (n + 1)) = Int.subNatNat (n + 1) 0 := by
    intro n
    have e : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [f_zs n, e, f_z (n + 1)]
  have hs : ∀ m n, -(Int.subNatNat m n) = Int.subNatNat n m → -(Int.subNatNat (m + 1) (n + 1)) = Int.subNatNat (n + 1) (m + 1) := by
    intro m n h
    rewrite [f_succ m n, f_succ n m]
    exact h
  exact diag (fun m n => -(Int.subNatNat m n) = Int.subNatNat n m) h0 h1 hs m n

theorem rep (a : Int) : ∃ m n, a = Int.subNatNat m n := by
  cases a with
  | ofNat m => exact ⟨m, 0, (f_z m).symm⟩
  | negSucc n => exact ⟨0, n + 1, (f_zs n).symm⟩

theorem sgn (a : Int) : (∃ m, a = Int.ofNat m) ∨ (∃ k, a = Int.negOfNat k) := by
  cases a with
  | ofNat m => exact Or.inl ⟨m, rfl⟩
  | negSucc n => exact Or.inr ⟨n + 1, rfl⟩

/-! ### Commutative ring laws for `Int`, without axioms -/

theorem iadd_comm (a b : Int) : a + b = b + a := by
  obtain ⟨m, n, rfl⟩ := rep a
  obtain ⟨p, q, rfl⟩ := rep b
  rw [addf m n p q, addf p q m n, Nat.add_comm m p, Nat.add_comm n q]

theorem iadd_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨m, n, rfl⟩ := rep a
  obtain ⟨p, q, rfl⟩ := rep b
  obtain ⟨u, v, rfl⟩ := rep c
  rw [addf m n p q, addf (m + p) (n + q) u v, addf p q u v, addf m n (p + u) (q + v),
    Nat.add_assoc m p u, Nat.add_assoc n q v]

theorem izero_add (a : Int) : 0 + a = a := by
  obtain ⟨m, n, rfl⟩ := rep a
  have h : 0 + Int.subNatNat m n = Int.subNatNat (0 + m) n := add1 0 m n
  rw [h, Nat.zero_add m]

theorem iadd_zero (a : Int) : a + 0 = a := by
  rw [iadd_comm a 0, izero_add a]

theorem ineg_add (a : Int) : -a + a = 0 := by
  obtain ⟨m, n, rfl⟩ := rep a
  rw [negf m n, addf n m m n, Nat.add_comm n m, f_self (m + n)]

theorem ineg_neg (a : Int) : -(-a) = a := by
  obtain ⟨m, n, rfl⟩ := rep a
  rw [negf m n, negf n m]

theorem imul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have h : Int.ofNat (m * n) = Int.ofNat (n * m) := by rw [Nat.mul_comm m n]
      exact h
    | negSucc n =>
      have h : Int.negOfNat (m * (n + 1)) = Int.negOfNat ((n + 1) * m) := by
        rw [Nat.mul_comm m (n + 1)]
      exact h
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negOfNat ((m + 1) * n) = Int.negOfNat (n * (m + 1)) := by
        rw [Nat.mul_comm (m + 1) n]
      exact h
    | negSucc n =>
      have h : Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat ((n + 1) * (m + 1)) := by
        rw [Nat.mul_comm (m + 1) (n + 1)]
      exact h

theorem imul_zero (a : Int) : a * 0 = 0 := by
  cases a with
  | ofNat m => exact rfl
  | negSucc m => exact rfl

theorem imul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  obtain ⟨p, q, rfl⟩ := rep b
  obtain ⟨u, v, rfl⟩ := rep c
  cases sgn a with
  | inl h =>
    obtain ⟨m, rfl⟩ := h
    rw [addf p q u v, mul1 m (p + u) (q + v), mul1 m p q, mul1 m u v,
      addf (m * p) (m * q) (m * u) (m * v), ndist m p u, ndist m q v]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    rw [addf p q u v, mul3 k (p + u) (q + v), mul3 k p q, mul3 k u v,
      addf (k * q) (k * p) (k * v) (k * u), ndist k q v, ndist k p u]

theorem imul_neg (a b : Int) : a * (-b) = -(a * b) := by
  obtain ⟨p, q, rfl⟩ := rep b
  cases sgn a with
  | inl h =>
    obtain ⟨m, rfl⟩ := h
    rw [negf p q, mul1 m q p, mul1 m p q, negf (m * p) (m * q)]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    rw [negf p q, mul3 k q p, mul3 k p q, negf (k * q) (k * p)]

theorem pn (m n : Nat) : Int.ofNat m * Int.negOfNat n = Int.negOfNat (m * n) := by
  have h : Int.ofNat m * Int.subNatNat 0 n = Int.subNatNat 0 (m * n) := mul1 m 0 n
  rewrite [f_neg n, f_neg (m * n)] at h
  exact h

theorem np (m n : Nat) : Int.negOfNat m * Int.ofNat n = Int.negOfNat (m * n) := by
  have h : Int.negOfNat m * Int.subNatNat n 0 = Int.subNatNat 0 (m * n) := mul3 m n 0
  rewrite [f_z n, f_neg (m * n)] at h
  exact h

theorem nn (m n : Nat) : Int.negOfNat m * Int.negOfNat n = Int.ofNat (m * n) := by
  have h : Int.negOfNat m * Int.subNatNat 0 n = Int.subNatNat (m * n) 0 := mul3 m 0 n
  rewrite [f_neg n, f_z (m * n)] at h
  exact h

theorem imul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  obtain ⟨u, v, rfl⟩ := rep c
  cases sgn a with
  | inl h =>
    obtain ⟨m, rfl⟩ := h
    cases sgn b with
    | inl h =>
      obtain ⟨n, rfl⟩ := h
      have e : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [e, mul1 (m * n) u v, mul1 n u v, mul1 m (n * u) (n * v), nassoc m n u, nassoc m n v]
    | inr h =>
      obtain ⟨n, rfl⟩ := h
      rw [pn m n, mul3 (m * n) u v, mul3 n u v, mul1 m (n * v) (n * u), nassoc m n u,
        nassoc m n v]
  | inr h =>
    obtain ⟨m, rfl⟩ := h
    cases sgn b with
    | inl h =>
      obtain ⟨n, rfl⟩ := h
      rw [np m n, mul3 (m * n) u v, mul1 n u v, mul3 m (n * u) (n * v), nassoc m n u,
        nassoc m n v]
    | inr h =>
      obtain ⟨n, rfl⟩ := h
      rw [nn m n, mul1 (m * n) u v, mul3 n u v, mul3 m (n * v) (n * u), nassoc m n u,
        nassoc m n v]

theorem iadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [imul_comm (a + b) c, imul_add c a b, imul_comm c a, imul_comm c b]

theorem negsq (x : Int) : (-x) * (-x) = x * x := by
  rw [imul_neg (-x) x, imul_comm (-x) x, imul_neg x x, ineg_neg (x * x)]

theorem sub_mul' (x y z : Int) : x - y * z = x + y * (-z) := by
  have h : x - y * z = x + -(y * z) := rfl
  rw [h, imul_neg y z]

theorem pow2 (x : Int) : x ^ 2 = x * x := by
  cases x with
  | ofNat m =>
    have e : Int.ofNat m ^ 2 = Int.ofNat (1 * m * m) := by
      first
      | exact rfl
      | exact congrArg Int.ofNat (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero])
    have e2 : Int.ofNat (1 * m * m) = Int.ofNat (m * m) := by rw [Nat.one_mul m]
    exact e.trans e2
  | negSucc m =>
    have e : Int.negSucc m ^ 2 = Int.ofNat (1 * (m + 1) * (m + 1)) := by
      first
      | exact rfl
      | exact (Int.negSucc_pow m 2).trans (if_pos rfl)
    have e2 : Int.ofNat (1 * (m + 1) * (m + 1)) = Int.ofNat ((m + 1) * (m + 1)) := by
      rw [Nat.one_mul (m + 1)]
    exact e.trans e2

/-! ### Four-dimensional dot product -/

theorem aac (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), ← iadd_assoc b c d, iadd_comm b c, iadd_assoc c b d,
    ← iadd_assoc a c (b + d)]

def dot (x1 x2 x3 x4 y1 y2 y3 y4 : Int) : Int := x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4

theorem dot_comm (x1 x2 x3 x4 y1 y2 y3 y4 : Int) :
    dot x1 x2 x3 x4 y1 y2 y3 y4 = dot y1 y2 y3 y4 x1 x2 x3 x4 := by
  show x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 = y1 * x1 + y2 * x2 + y3 * x3 + y4 * x4
  rw [imul_comm x1 y1, imul_comm x2 y2, imul_comm x3 y3, imul_comm x4 y4]

theorem dot_add (x1 x2 x3 x4 y1 y2 y3 y4 g1 g2 g3 g4 : Int) :
    dot (x1 + y1) (x2 + y2) (x3 + y3) (x4 + y4) g1 g2 g3 g4
      = dot x1 x2 x3 x4 g1 g2 g3 g4 + dot y1 y2 y3 y4 g1 g2 g3 g4 := by
  show (x1 + y1) * g1 + (x2 + y2) * g2 + (x3 + y3) * g3 + (x4 + y4) * g4
    = (x1 * g1 + x2 * g2 + x3 * g3 + x4 * g4) + (y1 * g1 + y2 * g2 + y3 * g3 + y4 * g4)
  rw [iadd_mul x1 y1 g1, iadd_mul x2 y2 g2, iadd_mul x3 y3 g3, iadd_mul x4 y4 g4,
    aac (x1 * g1) (y1 * g1) (x2 * g2) (y2 * g2),
    aac (x1 * g1 + x2 * g2) (y1 * g1 + y2 * g2) (x3 * g3) (y3 * g3),
    aac (x1 * g1 + x2 * g2 + x3 * g3) (y1 * g1 + y2 * g2 + y3 * g3) (x4 * g4) (y4 * g4)]

theorem dot_smul (a x1 x2 x3 x4 g1 g2 g3 g4 : Int) :
    dot (a * x1) (a * x2) (a * x3) (a * x4) g1 g2 g3 g4 = a * dot x1 x2 x3 x4 g1 g2 g3 g4 := by
  show a * x1 * g1 + a * x2 * g2 + a * x3 * g3 + a * x4 * g4
    = a * (x1 * g1 + x2 * g2 + x3 * g3 + x4 * g4)
  rw [imul_assoc a x1 g1, imul_assoc a x2 g2, imul_assoc a x3 g3, imul_assoc a x4 g4,
    ← imul_add a (x1 * g1) (x2 * g2), ← imul_add a (x1 * g1 + x2 * g2) (x3 * g3),
    ← imul_add a (x1 * g1 + x2 * g2 + x3 * g3) (x4 * g4)]

theorem dot_lin (a b c d x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 w1 w2 w3 w4 g1 g2 g3 g4 : Int) :
    dot (a * x1 + b * y1 + c * z1 + d * w1) (a * x2 + b * y2 + c * z2 + d * w2)
        (a * x3 + b * y3 + c * z3 + d * w3) (a * x4 + b * y4 + c * z4 + d * w4) g1 g2 g3 g4
      = a * dot x1 x2 x3 x4 g1 g2 g3 g4 + b * dot y1 y2 y3 y4 g1 g2 g3 g4
        + c * dot z1 z2 z3 z4 g1 g2 g3 g4 + d * dot w1 w2 w3 w4 g1 g2 g3 g4 := by
  rw [dot_add (a * x1 + b * y1 + c * z1) (a * x2 + b * y2 + c * z2) (a * x3 + b * y3 + c * z3)
      (a * x4 + b * y4 + c * z4) (d * w1) (d * w2) (d * w3) (d * w4) g1 g2 g3 g4,
    dot_add (a * x1 + b * y1) (a * x2 + b * y2) (a * x3 + b * y3) (a * x4 + b * y4)
      (c * z1) (c * z2) (c * z3) (c * z4) g1 g2 g3 g4,
    dot_add (a * x1) (a * x2) (a * x3) (a * x4) (b * y1) (b * y2) (b * y3) (b * y4) g1 g2 g3 g4,
    dot_smul a x1 x2 x3 x4 g1 g2 g3 g4, dot_smul b y1 y2 y3 y4 g1 g2 g3 g4,
    dot_smul c z1 z2 z3 z4 g1 g2 g3 g4, dot_smul d w1 w2 w3 w4 g1 g2 g3 g4]

/-! ### Cancellation lemmas -/

theorem z1 (x y : Int) : x * (-y) + y * x = 0 := by
  rw [imul_comm y x, ← imul_add x (-y) y, ineg_add y, imul_zero x]

theorem z2 (x y : Int) : x * y + y * (-x) = 0 := by
  rewrite [iadd_comm (x * y) (y * (-x))]
  exact z1 y x

theorem z4 (x y : Int) : (-x) * y + y * x = 0 := by
  rw [imul_comm (-x) y, ← imul_add y (-x) x, ineg_add x, imul_zero y]

theorem z3 (x y : Int) : x * y + (-y) * x = 0 := by
  rewrite [iadd_comm (x * y) ((-y) * x)]
  exact z4 y x

theorem p12 (a b c d : Int) (h : a + b = 0) (k : c + d = 0) : a + b + c + d = 0 := by
  rw [h, iadd_assoc 0 c d, k, izero_add 0]

theorem p13 (a b c d : Int) (h : a + c = 0) (k : b + d = 0) : a + b + c + d = 0 := by
  rw [iadd_assoc (a + b) c d, aac a b c d, h, k, izero_add 0]

theorem p14 (a b c d : Int) (h : a + d = 0) (k : b + c = 0) : a + b + c + d = 0 := by
  rw [iadd_assoc (a + b) c d, iadd_comm c d, aac a b d c, h, k, izero_add 0]

/-! ### The four vectors are orthogonal and have the same norm -/

theorem o21 (p q r s : Int) : dot (-q) p (-s) r p q r s = 0 := by
  have h := p12 ((-q) * p) (p * q) ((-s) * r) (r * s) (z4 q p) (z4 s r)
  exact h

theorem o31 (p q r s : Int) : dot (-r) s p (-q) p q r s = 0 := by
  have h := p13 ((-r) * p) (s * q) (p * r) ((-q) * s) (z4 r p) (z3 s q)
  exact h

theorem o41 (p q r s : Int) : dot (-s) (-r) q p p q r s = 0 := by
  have h := p14 ((-s) * p) ((-r) * q) (q * r) (p * s) (z4 s p) (z4 r q)
  exact h

theorem o32 (p q r s : Int) : dot (-r) s p (-q) (-q) p (-s) r = 0 := by
  have h := p14 ((-r) * (-q)) (s * p) (p * (-s)) ((-q) * r) (z4 r (-q)) (z2 s p)
  exact h

theorem o42 (p q r s : Int) : dot (-s) (-r) q p (-q) p (-s) r = 0 := by
  have h := p13 ((-s) * (-q)) ((-r) * p) (q * (-s)) (p * r) (z1 (-s) q) (z4 r p)
  exact h

theorem o43 (p q r s : Int) : dot (-s) (-r) q p (-r) s p (-q) = 0 := by
  have h := p12 ((-s) * (-r)) ((-r) * s) (q * p) (p * (-q)) (z4 s (-r)) (z2 q p)
  exact h

theorem n1 (p q r s : Int) : dot p q r s p q r s = p * p + q * q + r * r + s * s := by
  exact rfl

theorem n2 (p q r s : Int) :
    dot (-q) p (-s) r (-q) p (-s) r = p * p + q * q + r * r + s * s := by
  show (-q) * (-q) + p * p + (-s) * (-s) + r * r = p * p + q * q + r * r + s * s
  rw [negsq q, negsq s, iadd_comm (q * q) (p * p), iadd_assoc (p * p + q * q) (s * s) (r * r),
    iadd_comm (s * s) (r * r), ← iadd_assoc (p * p + q * q) (r * r) (s * s)]

theorem n3 (p q r s : Int) :
    dot (-r) s p (-q) (-r) s p (-q) = p * p + q * q + r * r + s * s := by
  show (-r) * (-r) + s * s + p * p + (-q) * (-q) = p * p + q * q + r * r + s * s
  rw [negsq r, negsq q, iadd_assoc (r * r + s * s) (p * p) (q * q),
    iadd_comm (r * r + s * s) (p * p + q * q), ← iadd_assoc (p * p + q * q) (r * r) (s * s)]

theorem n4 (p q r s : Int) :
    dot (-s) (-r) q p (-s) (-r) q p = p * p + q * q + r * r + s * s := by
  show (-s) * (-s) + (-r) * (-r) + q * q + p * p = p * p + q * q + r * r + s * s
  rw [negsq s, negsq r, iadd_assoc (s * s + r * r) (q * q) (p * p),
    iadd_comm (s * s + r * r) (q * q + p * p), iadd_comm (q * q) (p * p),
    iadd_comm (s * s) (r * r), ← iadd_assoc (p * p + q * q) (r * r) (s * s)]

theorem core (a b c d p q r s X1 X2 X3 X4 : Int)
    (h1 : X1 = a * p + b * (-q) + c * (-r) + d * (-s))
    (h2 : X2 = a * q + b * p + c * s + d * (-r))
    (h3 : X3 = a * r + b * (-s) + c * p + d * q)
    (h4 : X4 = a * s + b * r + c * (-q) + d * p) :
    X1 * X1 + X2 * X2 + X3 * X3 + X4 * X4
      = (a * a + b * b + c * c + d * d) * (p * p + q * q + r * r + s * s) := by
  have lin : ∀ g1 g2 g3 g4 : Int, dot X1 X2 X3 X4 g1 g2 g3 g4
      = a * dot p q r s g1 g2 g3 g4 + b * dot (-q) p (-s) r g1 g2 g3 g4
        + c * dot (-r) s p (-q) g1 g2 g3 g4 + d * dot (-s) (-r) q p g1 g2 g3 g4 := by
    intro g1 g2 g3 g4
    rewrite [h1, h2, h3, h4]
    exact dot_lin a b c d p q r s (-q) p (-s) r (-r) s p (-q) (-s) (-r) q p g1 g2 g3 g4
  have o12 : dot p q r s (-q) p (-s) r = 0 := (dot_comm p q r s (-q) p (-s) r).trans (o21 p q r s)
  have o13 : dot p q r s (-r) s p (-q) = 0 := (dot_comm p q r s (-r) s p (-q)).trans (o31 p q r s)
  have o14 : dot p q r s (-s) (-r) q p = 0 := (dot_comm p q r s (-s) (-r) q p).trans (o41 p q r s)
  have o23 : dot (-q) p (-s) r (-r) s p (-q) = 0 :=
    (dot_comm (-q) p (-s) r (-r) s p (-q)).trans (o32 p q r s)
  have o24 : dot (-q) p (-s) r (-s) (-r) q p = 0 :=
    (dot_comm (-q) p (-s) r (-s) (-r) q p).trans (o42 p q r s)
  have o34 : dot (-r) s p (-q) (-s) (-r) q p = 0 :=
    (dot_comm (-r) s p (-q) (-s) (-r) q p).trans (o43 p q r s)
  have e1 : dot X1 X2 X3 X4 p q r s = a * (p * p + q * q + r * r + s * s) := by
    rw [lin p q r s, n1 p q r s, o21 p q r s, o31 p q r s, o41 p q r s,
      imul_zero b, imul_zero c, imul_zero d,
      iadd_zero (a * (p * p + q * q + r * r + s * s)),
      iadd_zero (a * (p * p + q * q + r * r + s * s)),
      iadd_zero (a * (p * p + q * q + r * r + s * s))]
  have e2 : dot X1 X2 X3 X4 (-q) p (-s) r = b * (p * p + q * q + r * r + s * s) := by
    rw [lin (-q) p (-s) r, o12, n2 p q r s, o32 p q r s, o42 p q r s,
      imul_zero a, imul_zero c, imul_zero d,
      izero_add (b * (p * p + q * q + r * r + s * s)),
      iadd_zero (b * (p * p + q * q + r * r + s * s)),
      iadd_zero (b * (p * p + q * q + r * r + s * s))]
  have e3 : dot X1 X2 X3 X4 (-r) s p (-q) = c * (p * p + q * q + r * r + s * s) := by
    rw [lin (-r) s p (-q), o13, o23, n3 p q r s, o43 p q r s,
      imul_zero a, imul_zero b, imul_zero d, izero_add 0,
      izero_add (c * (p * p + q * q + r * r + s * s)),
      iadd_zero (c * (p * p + q * q + r * r + s * s))]
  have e4 : dot X1 X2 X3 X4 (-s) (-r) q p = d * (p * p + q * q + r * r + s * s) := by
    rw [lin (-s) (-r) q p, o14, o24, o34, n4 p q r s,
      imul_zero a, imul_zero b, imul_zero c, izero_add 0, izero_add 0,
      izero_add (d * (p * p + q * q + r * r + s * s))]
  show dot X1 X2 X3 X4 X1 X2 X3 X4
    = (a * a + b * b + c * c + d * d) * (p * p + q * q + r * r + s * s)
  rw [lin X1 X2 X3 X4, dot_comm p q r s X1 X2 X3 X4, dot_comm (-q) p (-s) r X1 X2 X3 X4,
    dot_comm (-r) s p (-q) X1 X2 X3 X4, dot_comm (-s) (-r) q p X1 X2 X3 X4, e1, e2, e3, e4,
    ← imul_assoc a a (p * p + q * q + r * r + s * s),
    ← imul_assoc b b (p * p + q * q + r * r + s * s),
    ← imul_assoc c c (p * p + q * q + r * r + s * s),
    ← imul_assoc d d (p * p + q * q + r * r + s * s),
    ← iadd_mul (a * a) (b * b) (p * p + q * q + r * r + s * s),
    ← iadd_mul (a * a + b * b) (c * c) (p * p + q * q + r * r + s * s),
    ← iadd_mul (a * a + b * b + c * c) (d * d) (p * p + q * q + r * r + s * s)]

theorem x1 (a b c d p q r s : Int) :
    a * p - b * q - c * r - d * s = a * p + b * (-q) + c * (-r) + d * (-s) := by
  rw [sub_mul' (a * p) b q, sub_mul' (a * p + b * (-q)) c r,
    sub_mul' (a * p + b * (-q) + c * (-r)) d s]

theorem x2 (a b c d p q r s : Int) :
    a * q + b * p + c * s - d * r = a * q + b * p + c * s + d * (-r) := by
  rw [sub_mul' (a * q + b * p + c * s) d r]

theorem x3 (a b c d p q r s : Int) :
    a * r - b * s + c * p + d * q = a * r + b * (-s) + c * p + d * q := by
  rw [sub_mul' (a * r) b s]

theorem x4 (a b c d p q r s : Int) :
    a * s + b * r - c * q + d * p = a * s + b * r + c * (-q) + d * p := by
  rw [sub_mul' (a * s + b * r) c q]

end FourSq

theorem eulers_four_square_identity_ver_int (a b c d p q r s : Int) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) =
      (a * p - b * q - c * r - d * s) ^ 2 +
      (a * q + b * p + c * s - d * r) ^ 2 +
      (a * r - b * s + c * p + d * q) ^ 2 +
      (a * s + b * r - c * q + d * p) ^ 2 := by
  rewrite [FourSq.pow2 a, FourSq.pow2 b, FourSq.pow2 c, FourSq.pow2 d,
    FourSq.pow2 p, FourSq.pow2 q, FourSq.pow2 r, FourSq.pow2 s,
    FourSq.pow2 (a * p - b * q - c * r - d * s),
    FourSq.pow2 (a * q + b * p + c * s - d * r),
    FourSq.pow2 (a * r - b * s + c * p + d * q),
    FourSq.pow2 (a * s + b * r - c * q + d * p)]
  exact (FourSq.core a b c d p q r s
    (a * p - b * q - c * r - d * s) (a * q + b * p + c * s - d * r)
    (a * r - b * s + c * p + d * q) (a * s + b * r - c * q + d * p)
    (FourSq.x1 a b c d p q r s) (FourSq.x2 a b c d p q r s)
    (FourSq.x3 a b c d p q r s) (FourSq.x4 a b c d p q r s)).symm

/-- info: 'eulers_four_square_identity_ver_int' does not depend on any axioms -/
#guard_msgs in
#print axioms eulers_four_square_identity_ver_int
