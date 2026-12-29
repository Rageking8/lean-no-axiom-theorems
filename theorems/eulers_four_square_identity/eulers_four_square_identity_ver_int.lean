namespace FourSq

/-- Core's `Nat.mul_assoc` uses `propext`, so we reprove it. -/
theorem nassoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

/-! ### `Int.subNatNat m n` represents `m - n` -/

theorem f_z (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem f_succ (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem f_neg : ∀ k : Nat, Int.subNatNat 0 k = Int.negOfNat k
  | 0 => rfl
  | _ + 1 => rfl

theorem f_add (m n : Nat) : ∀ k : Nat, Int.subNatNat (m + k) (n + k) = Int.subNatNat m n
  | 0 => rfl
  | k + 1 => (f_succ (m + k) (n + k)).trans (f_add m n k)

theorem f_self : ∀ k : Nat, Int.subNatNat k k = 0
  | 0 => rfl
  | k + 1 => (f_succ k k).trans (f_self k)

theorem rep : ∀ a : Int, ∃ m n, a = Int.subNatNat m n
  | .ofNat m => ⟨m, 0, (f_z m).symm⟩
  | .negSucc n => ⟨0, n + 1, rfl⟩

theorem negf : ∀ m n, -(Int.subNatNat m n) = Int.subNatNat n m
  | m, 0 => by rewrite [f_z, f_neg]; exact rfl
  | 0, n + 1 => (f_z (n + 1)).symm
  | m + 1, n + 1 => by rw [f_succ, f_succ, negf m n]

theorem add1 (m : Nat) : ∀ p q, Int.ofNat m + Int.subNatNat p q = Int.subNatNat (m + p) q
  | p, 0 => by rewrite [f_z]; exact (f_z (m + p)).symm
  | 0, _ + 1 => rfl
  | p + 1, q + 1 => by rewrite [f_succ, add1 m p q]; exact (f_succ (m + p) q).symm

theorem add2 (n : Nat) : ∀ p q, Int.negSucc n + Int.subNatNat p q = Int.subNatNat p (n + 1 + q)
  | p, 0 => by rewrite [f_z]; exact rfl
  | 0, q + 1 => (congrArg Int.negSucc (Nat.succ_add n q).symm :)
  | p + 1, q + 1 => by rewrite [f_succ, add2 n p q]; exact (f_succ p (n + 1 + q)).symm

theorem addf (p q : Nat) : ∀ m n,
    Int.subNatNat m n + Int.subNatNat p q = Int.subNatNat (m + p) (n + q)
  | m, 0 => by rw [f_z, add1, Nat.zero_add]
  | 0, n + 1 => by rewrite [Nat.zero_add]; exact add2 n p q
  | m + 1, n + 1 => by
    rewrite [f_succ, addf p q m n, Nat.succ_add m p, Nat.succ_add n q]
    exact (f_succ (m + p) (n + q)).symm

theorem mul1 (m : Nat) : ∀ p q,
    Int.ofNat m * Int.subNatNat p q = Int.subNatNat (m * p) (m * q)
  | p, 0 => by rewrite [f_z]; exact (f_z (m * p)).symm
  | 0, q + 1 => (f_neg (m * (q + 1))).symm
  | p + 1, q + 1 => by rewrite [f_succ, mul1 m p q]; exact (f_add (m * p) (m * q) m).symm

theorem mul2 (n : Nat) : ∀ p q,
    Int.negSucc n * Int.subNatNat p q = Int.subNatNat ((n + 1) * q) ((n + 1) * p)
  | p, 0 => by rewrite [f_z]; exact (f_neg ((n + 1) * p)).symm
  | 0, q + 1 => (f_z ((n + 1) * (q + 1))).symm
  | p + 1, q + 1 => by
    rewrite [f_succ, mul2 n p q]
    exact (f_add ((n + 1) * q) ((n + 1) * p) (n + 1)).symm

theorem mul3 : ∀ k p q, Int.negOfNat k * Int.subNatNat p q = Int.subNatNat (k * q) (k * p)
  | 0, p, q => (mul1 0 p q).trans (by rw [Nat.zero_mul, Nat.zero_mul])
  | k + 1, p, q => mul2 k p q

/-! ### Commutative ring laws for `Int`, without axioms -/

theorem iadd_comm (a b : Int) : a + b = b + a := by
  obtain ⟨m, n, rfl⟩ := rep a
  obtain ⟨p, q, rfl⟩ := rep b
  rw [addf, addf, Nat.add_comm m p, Nat.add_comm n q]

theorem iadd_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨m, n, rfl⟩ := rep a
  obtain ⟨p, q, rfl⟩ := rep b
  obtain ⟨u, v, rfl⟩ := rep c
  rw [addf, addf, addf, addf, Nat.add_assoc, Nat.add_assoc]

theorem iadd_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← iadd_assoc, iadd_comm a, iadd_assoc]

theorem izero_add (a : Int) : 0 + a = a := by
  obtain ⟨m, n, rfl⟩ := rep a
  exact (add1 0 m n).trans (by rw [Nat.zero_add])

theorem iadd_zero (a : Int) : a + 0 = a := (iadd_comm a 0).trans (izero_add a)

theorem ineg_add (a : Int) : -a + a = 0 := by
  obtain ⟨m, n, rfl⟩ := rep a
  rw [negf, addf, Nat.add_comm n m, f_self]

theorem imul_comm : ∀ a b : Int, a * b = b * a
  | .ofNat m, .ofNat n => (congrArg Int.ofNat (Nat.mul_comm m n) :)
  | .ofNat m, .negSucc n => (congrArg Int.negOfNat (Nat.mul_comm m (n + 1)) :)
  | .negSucc m, .ofNat n => (congrArg Int.negOfNat (Nat.mul_comm (m + 1) n) :)
  | .negSucc m, .negSucc n => (congrArg Int.ofNat (Nat.mul_comm (m + 1) (n + 1)) :)

theorem imul_zero : ∀ a : Int, a * 0 = 0
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem imul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  obtain ⟨p, q, rfl⟩ := rep b
  obtain ⟨u, v, rfl⟩ := rep c
  cases a with
  | ofNat m => rw [addf, mul1, mul1, mul1, addf, Nat.mul_add, Nat.mul_add]
  | negSucc n => rw [addf, mul2, mul2, mul2, addf, Nat.mul_add, Nat.mul_add]

theorem iadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [imul_comm, imul_add, imul_comm c a, imul_comm c b]

theorem imul_neg (a b : Int) : a * -b = -(a * b) := by
  obtain ⟨p, q, rfl⟩ := rep b
  cases a with
  | ofNat m => rw [negf, mul1, mul1, negf]
  | negSucc n => rw [negf, mul2, mul2, negf]

theorem imul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  obtain ⟨u, v, rfl⟩ := rep c
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show Int.ofNat (m * n) * Int.subNatNat u v = _
      rw [mul1, mul1, mul1, nassoc, nassoc]
    | negSucc n =>
      show Int.negOfNat (m * (n + 1)) * Int.subNatNat u v = _
      rw [mul3, mul2, mul1, nassoc, nassoc]
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Int.negOfNat ((m + 1) * n) * Int.subNatNat u v = _
      rw [mul3, mul1, mul2, nassoc, nassoc]
    | negSucc n =>
      show Int.ofNat ((m + 1) * (n + 1)) * Int.subNatNat u v = _
      rw [mul1, mul2, mul2, nassoc, nassoc]

theorem negsq (x : Int) : -x * -x = x * x := by
  rw [imul_neg, imul_comm, imul_neg, Int.neg_neg]

theorem sub_mul' (x y z : Int) : x - y * z = x + y * -z := by
  rw [Int.sub_eq_add_neg, imul_neg]

theorem pow2 : ∀ x : Int, x ^ 2 = x * x
  | .ofNat m => (congrArg (fun t : Nat => Int.ofNat (t * m)) (Nat.one_mul m) :)
  | .negSucc m => (congrArg (fun t : Nat => Int.ofNat (t * (m + 1))) (Nat.one_mul (m + 1)) :)

/-! ### Linear combinations of four orthogonal vectors of equal norm -/

structure V where
  (x y z w : Int)

def dot (u v : V) : Int := u.x * v.x + u.y * v.y + u.z * v.z + u.w * v.w

def comb (a b c d : Int) (t u v w : V) : V :=
  ⟨a * t.x + b * u.x + c * v.x + d * w.x, a * t.y + b * u.y + c * v.y + d * w.y,
   a * t.z + b * u.z + c * v.z + d * w.z, a * t.w + b * u.w + c * v.w + d * w.w⟩

theorem dot_comm (u v : V) : dot u v = dot v u := by
  unfold dot
  rw [imul_comm u.x, imul_comm u.y, imul_comm u.z, imul_comm u.w]

theorem dot_comb (a b c d : Int) (t u v w g : V) :
    dot (comb a b c d t u v w) g = a * dot t g + b * dot u g + c * dot v g + d * dot w g := by
  conv => lhs; simp only [dot, comb, iadd_mul, imul_assoc, iadd_assoc, iadd_comm, iadd_left_comm]
  conv => rhs; simp only [dot, imul_add, iadd_assoc, iadd_comm, iadd_left_comm]

theorem norm_comb (a b c d k : Int) (t u v w : V)
    (tt : dot t t = k) (uu : dot u u = k) (vv : dot v v = k) (ww : dot w w = k)
    (ut : dot u t = 0) (vt : dot v t = 0) (wt : dot w t = 0)
    (vu : dot v u = 0) (wu : dot w u = 0) (wv : dot w v = 0) :
    dot (comb a b c d t u v w) (comb a b c d t u v w) = (a * a + b * b + c * c + d * d) * k := by
  rw [dot_comb, dot_comm t, dot_comm u, dot_comm v, dot_comm w, dot_comb, dot_comb, dot_comb,
    dot_comb, dot_comm t u, dot_comm t v, dot_comm t w, dot_comm u v, dot_comm u w, dot_comm v w,
    tt, uu, vv, ww, ut, vt, wt, vu, wu, wv]
  conv => lhs; simp only [imul_zero, iadd_zero, izero_add]
  rw [iadd_mul, iadd_mul, iadd_mul, imul_assoc, imul_assoc, imul_assoc, imul_assoc]

/-! ### Cancellation lemmas -/

theorem z1 (x y : Int) : x * -y + y * x = 0 := by
  rw [imul_comm y, ← imul_add, ineg_add, imul_zero]

theorem z2 (x y : Int) : x * y + y * -x = 0 := (iadd_comm _ _).trans (z1 y x)

theorem z4 (x y : Int) : -x * y + y * x = 0 := by
  rw [imul_comm (-x), ← imul_add, ineg_add, imul_zero]

theorem z3 (x y : Int) : x * y + -y * x = 0 := (iadd_comm _ _).trans (z4 y x)

theorem p12 {a b c d : Int} (h : a + b = 0) (k : c + d = 0) : a + b + c + d = 0 := by
  rw [h, izero_add, k]

theorem p13 {a b c d : Int} (h : a + c = 0) (k : b + d = 0) : a + b + c + d = 0 := by
  rw [iadd_assoc a, iadd_comm b, ← iadd_assoc, h, izero_add, k]

theorem p14 {a b c d : Int} (h : a + d = 0) (k : b + c = 0) : a + b + c + d = 0 := by
  rw [iadd_assoc a, k, iadd_zero, h]

theorem n2 (p q r s : Int) :
    -q * -q + p * p + -s * -s + r * r = p * p + q * q + r * r + s * s := by
  rw [negsq, negsq, iadd_comm (q * q), iadd_assoc _ (s * s), iadd_comm (s * s), ← iadd_assoc]

theorem n3 (p q r s : Int) :
    -r * -r + s * s + p * p + -q * -q = p * p + q * q + r * r + s * s := by
  rw [negsq, negsq, iadd_assoc, iadd_comm, ← iadd_assoc]

theorem n4 (p q r s : Int) :
    -s * -s + -r * -r + q * q + p * p = p * p + q * q + r * r + s * s := by
  rw [negsq, negsq, iadd_assoc, iadd_comm, iadd_comm (q * q), iadd_comm (s * s), ← iadd_assoc]

end FourSq

open FourSq in
theorem eulers_four_square_identity_ver_int (a b c d p q r s : Int) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) =
      (a * p - b * q - c * r - d * s) ^ 2 +
      (a * q + b * p + c * s - d * r) ^ 2 +
      (a * r - b * s + c * p + d * q) ^ 2 +
      (a * s + b * r - c * q + d * p) ^ 2 := by
  repeat rewrite [pow2]
  repeat rewrite [sub_mul']
  exact (norm_comb a b c d (p * p + q * q + r * r + s * s)
    ⟨p, q, r, s⟩ ⟨-q, p, -s, r⟩ ⟨-r, s, p, -q⟩ ⟨-s, -r, q, p⟩
    rfl (n2 p q r s) (n3 p q r s) (n4 p q r s)
    (p12 (z4 q p) (z4 s r)) (p13 (z4 r p) (z3 s q)) (p14 (z4 s p) (z4 r q))
    (p14 (z4 r (-q)) (z2 s p)) (p13 (z1 (-s) q) (z4 r p)) (p12 (z4 s (-r)) (z2 q p))).symm

/-- info: 'eulers_four_square_identity_ver_int' does not depend on any axioms -/
#guard_msgs in
#print axioms eulers_four_square_identity_ver_int
