/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-23 without mathlib)

Lean version: 4.39.0-nightly-2026-12-23
Lean git hash: eaca62a86528b9a605694d55f5df39cf05b75bd0
-/

def PythagoreanTriple (x y z : Int) : Prop :=
  x * x + y * y = z * z

namespace Pyth

/-! ### Basic facts about `Nat`

Everything is proved from the definitions rather than taken from core: which core lemmas
use `propext` changes between releases. For the same reason impossible equations such as
`n + 1 = 0` are refuted with `succ_ne` and never with `cases`, which may insert core lemmas. -/

theorem succ_ne {n : Nat} (h : n + 1 = 0) : False :=
  Eq.mp (congrArg (fun k : Nat => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) k) h)
    trivial

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

theorem succ_add' (a : Nat) : ∀ b : Nat, a + 1 + b = a + b + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add' a b)

theorem add_comm' (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add' a).symm
  | b + 1 => (congrArg Nat.succ (add_comm' a b)).trans (succ_add' b a).symm

theorem add_assoc' (a b : Nat) : ∀ c : Nat, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc' a b c)

theorem add_left_comm' (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc', add_comm' a b, add_assoc']

theorem add_cancel {a b : Nat} : ∀ c : Nat, c + a = c + b → a = b
  | 0, h => by rw [zero_add', zero_add'] at h; exact h
  | c + 1, h => by
    rw [succ_add', succ_add'] at h
    exact add_cancel c (Nat.succ.inj h)

theorem zero_mul' : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => zero_mul' n

theorem mul_one' (n : Nat) : n * 1 = n := zero_add' n

theorem mul_add' (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [mul_add' a b c, add_assoc']

theorem succ_mul' (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    show (a + 1) * b + (a + 1) = a * b + a + (b + 1)
    rw [succ_mul' a b, add_assoc', add_assoc', add_left_comm' b a 1, add_left_comm' a b 1]

theorem mul_comm' (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul' a).symm
  | b + 1 => by
    show a * b + a = (b + 1) * a
    rw [succ_mul', mul_comm' a b]

theorem one_mul' (n : Nat) : 1 * n = n := by rw [mul_comm', mul_one']

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', mul_add', mul_comm' c a, mul_comm' c b]

theorem mul_assoc' (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mul_assoc' a b c, mul_add']

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', mul_comm' a b, mul_assoc']

theorem mul_eq_zero' : ∀ {a b : Nat}, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => .inl rfl
  | _ + 1, 0, _ => .inr rfl
  | _ + 1, _ + 1, h => (succ_ne h).elim

theorem succ_sub_succ' (n : Nat) : ∀ m : Nat, n + 1 - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (succ_sub_succ' n m)

theorem zero_sub' : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (zero_sub' n)

theorem add_sub_self : ∀ b d : Nat, b + d - b = d
  | 0, d => zero_add' d
  | b + 1, d => by rw [succ_add', succ_sub_succ', add_sub_self b d]

theorem sub_add_self_nat : ∀ b d : Nat, b - (b + d) = 0
  | 0, _ => zero_sub' _
  | b + 1, d => by rw [succ_add', succ_sub_succ', sub_add_self_nat b d]

/-! ### Order on `Nat` -/

theorem le_add_right' (n : Nat) : ∀ k : Nat, n ≤ n + k
  | 0 => .refl
  | k + 1 => .step (le_add_right' n k)

theorem le_add_left' (n k : Nat) : n ≤ k + n := by
  rw [add_comm']; exact le_add_right' n k

theorem le_dest {n m : Nat} (h : n ≤ m) : ∃ k, n + k = m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem le_trans' {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  induction h' with
  | refl => exact h
  | step _ ih => exact .step ih

theorem succ_le_succ' {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact .step ih

theorem le_of_succ_le_succ' {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  obtain ⟨k, hk⟩ := le_dest h
  rw [succ_add'] at hk
  rw [← Nat.succ.inj hk]; exact le_add_right' a k

theorem zero_le' (n : Nat) : 0 ≤ n := by
  have h := le_add_left' 0 n
  exact h

theorem succ_pos' (n : Nat) : 0 < n + 1 := succ_le_succ' (zero_le' n)

theorem lt_irrefl' (n : Nat) : ¬ n < n := by
  intro h
  obtain ⟨k, hk⟩ := le_dest h
  rw [succ_add'] at hk
  exact succ_ne (add_cancel (a := k + 1) (b := 0) n hk)

theorem eq_zero_of_le_zero {n : Nat} (h : n ≤ 0) : n = 0 := by
  obtain ⟨k, hk⟩ := le_dest h
  cases k with
  | zero => exact hk
  | succ k => exact (succ_ne hk).elim

theorem le_of_lt' {a b : Nat} (h : a < b) : a ≤ b := le_trans' (.step .refl) h

theorem lt_of_le_of_lt' {a b c : Nat} (h : a ≤ b) (h' : b < c) : a < c :=
  le_trans' (succ_le_succ' h) h'

theorem lt_or_ge' : ∀ a b : Nat, a < b ∨ b ≤ a
  | a, 0 => .inr (zero_le' a)
  | 0, b + 1 => .inl (succ_pos' b)
  | a + 1, b + 1 =>
    (lt_or_ge' a b).elim (fun h => .inl (succ_le_succ' h)) (fun h => .inr (succ_le_succ' h))

theorem lt_add_of_pos {n k : Nat} (h : 0 < k) : n < n + k := by
  obtain ⟨j, rfl⟩ := le_dest h
  rw [← add_assoc']; exact le_add_right' (n + 1) j

theorem mul_le_mul_left' (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  obtain ⟨j, rfl⟩ := le_dest h
  rw [mul_add']; exact le_add_right' _ _

theorem mul_lt_mul_left' {k a b : Nat} (h : a < b) (hk : 0 < k) : k * a < k * b :=
  le_trans' (lt_add_of_pos hk) (mul_le_mul_left' k h)

theorem le_of_mul_le_mul_left' {a b k : Nat} (h : k * a ≤ k * b) (hk : 0 < k) : a ≤ b :=
  (lt_or_ge' b a).elim
    (fun h' => (lt_irrefl' _ (le_trans' (mul_lt_mul_left' h' hk) h)).elim) id

theorem mul_lt_mul'' {a b c d : Nat} (h : a < c) (h' : b ≤ d) (hd : 0 < d) :
    a * b < c * d := by
  refine lt_of_le_of_lt' (mul_le_mul_left' a h') ?_
  rw [mul_comm' a d, mul_comm' c d]
  exact mul_lt_mul_left' h hd

/-! ### A tiny commutative-semiring normaliser for `Nat` -/

inductive E where
  | v : Nat → E
  | one : E
  | add : E → E → E
  | mul : E → E → E

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩

def E.eval (r : Nat → Nat) : E → Nat
  | .v i => r i
  | .one => 1
  | .add a b => a.eval r + b.eval r
  | .mul a b => a.eval r * b.eval r

/-- value of a monomial -/
def mval (r : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: l => r i * mval r l

/-- value of a polynomial (a list of monomials) -/
def pval (r : Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | m :: l => mval r m + pval r l

def insV (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: l => bif Nat.ble i j then i :: j :: l else j :: insV i l

def mmul : List Nat → List Nat → List Nat
  | [], m => m
  | i :: l, m => insV i (mmul l m)

def mle : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: l, j :: m => bif Nat.beq i j then mle l m else Nat.ble i j

def insM (m : List Nat) : List (List Nat) → List (List Nat)
  | [] => [m]
  | k :: l => bif mle m k then m :: k :: l else k :: insM m l

def padd : List (List Nat) → List (List Nat) → List (List Nat)
  | [], q => q
  | m :: p, q => insM m (padd p q)

def pmul1 (m : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | k :: q => insM (mmul m k) (pmul1 m q)

def pmul : List (List Nat) → List (List Nat) → List (List Nat)
  | [], _ => []
  | m :: p, q => padd (pmul1 m q) (pmul p q)

def E.norm : E → List (List Nat)
  | .v i => [[i]]
  | .one => [[]]
  | .add a b => padd a.norm b.norm
  | .mul a b => pmul a.norm b.norm

theorem insV_val (r : Nat → Nat) (i : Nat) : ∀ l, mval r (insV i l) = r i * mval r l
  | [] => rfl
  | j :: l => by
    show mval r (bif Nat.ble i j then i :: j :: l else j :: insV i l) = _
    cases Nat.ble i j with
    | true => rfl
    | false =>
      show r j * mval r (insV i l) = r i * (r j * mval r l)
      rw [insV_val r i l, mul_left_comm']

theorem mmul_val (r : Nat → Nat) : ∀ l m, mval r (mmul l m) = mval r l * mval r m
  | [], m => (one_mul' _).symm
  | i :: l, m => by
    show mval r (insV i (mmul l m)) = r i * mval r l * mval r m
    rw [insV_val, mmul_val r l m, mul_assoc']

theorem insM_val (r : Nat → Nat) (m : List Nat) :
    ∀ l, pval r (insM m l) = mval r m + pval r l
  | [] => rfl
  | k :: l => by
    show pval r (bif mle m k then m :: k :: l else k :: insM m l) = _
    cases mle m k with
    | true => rfl
    | false =>
      show mval r k + pval r (insM m l) = mval r m + (mval r k + pval r l)
      rw [insM_val r m l, add_left_comm']

theorem padd_val (r : Nat → Nat) : ∀ p q, pval r (padd p q) = pval r p + pval r q
  | [], q => (zero_add' _).symm
  | m :: p, q => by
    show pval r (insM m (padd p q)) = mval r m + pval r p + pval r q
    rw [insM_val, padd_val r p q, add_assoc']

theorem pmul1_val (r : Nat → Nat) (m : List Nat) :
    ∀ q, pval r (pmul1 m q) = mval r m * pval r q
  | [] => rfl
  | k :: q => by
    show pval r (insM (mmul m k) (pmul1 m q)) = mval r m * (mval r k + pval r q)
    rw [insM_val, mmul_val, pmul1_val r m q, mul_add']

theorem pmul_val (r : Nat → Nat) : ∀ p q, pval r (pmul p q) = pval r p * pval r q
  | [], q => (zero_mul' _).symm
  | m :: p, q => by
    show pval r (padd (pmul1 m q) (pmul p q)) = (mval r m + pval r p) * pval r q
    rw [padd_val, pmul1_val, pmul_val r p q, add_mul']

theorem norm_val (r : Nat → Nat) : ∀ e : E, pval r e.norm = e.eval r
  | .v i => by
    show r i * 1 + 0 = r i
    exact mul_one' _
  | .one => rfl
  | .add a b => by
    show pval r (padd a.norm b.norm) = a.eval r + b.eval r
    rw [padd_val, norm_val r a, norm_val r b]
  | .mul a b => by
    show pval r (pmul a.norm b.norm) = a.eval r * b.eval r
    rw [pmul_val, norm_val r a, norm_val r b]

/-- Two expressions with the same normal form are equal. -/
theorem ring (r : Nat → Nat) (e f : E) (h : e.norm = f.norm) : e.eval r = f.eval r := by
  rw [← norm_val r e, ← norm_val r f, h]

def ctx (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

abbrev A : E := .v 0
abbrev B : E := .v 1
abbrev C : E := .v 2
abbrev D : E := .v 3
abbrev two : E := .add .one .one

/-! ### Descent: factorisations of a square -/

theorem sq_zero {y : Nat} (h : 0 = y * y) : y = 0 :=
  (mul_eq_zero' h.symm).elim id id

theorem descent_step {n p q y : Nat}
    (ih : ∀ y p q : Nat, y ≤ n → p * q = y * y →
      ∃ h a b, p = h * (a * a) ∧ q = h * (b * b) ∧ y = h * (a * b))
    (hp : 0 < p) (hy : y ≤ n + 1) (hpy : p ≤ y) (H : p * q = y * y) :
    ∃ h a b, p = h * (a * a) ∧ q = h * (b * b) ∧ y = h * (a * b) := by
  obtain ⟨r, rfl⟩ := le_dest hpy
  have e1 : (p + r) * (p + r) = p * (p + r + r) + r * r :=
    ring (ctx p r 0 0) ((A + B) * (A + B)) (A * (A + B + B) + B * B) rfl
  have hle : p * (p + r + r) ≤ p * q := by
    rw [H, e1]; exact le_add_right' _ _
  obtain ⟨s, rfl⟩ := le_dest (le_of_mul_le_mul_left' hle hp)
  have e2 : p * s = r * r := by
    apply add_cancel (p * (p + r + r))
    rw [← mul_add', H, e1]
  have hr : r ≤ n :=
    le_of_succ_le_succ' (le_trans'
      (by rw [add_comm' p r]; exact lt_add_of_pos hp) hy)
  obtain ⟨h, a, b, h1, h2, h3⟩ := ih r p s hr e2
  refine ⟨h, a, a + b, h1, ?_, ?_⟩
  · rw [h1, h2, h3]
    exact ring (ctx h a b 0) (A * (B * B) + A * (B * C) + A * (B * C) + A * (C * C))
      (A * ((B + C) * (B + C))) rfl
  · rw [h1, h3]
    exact ring (ctx h a b 0) (A * (B * B) + A * (B * C)) (A * (B * (B + C))) rfl

theorem descent : ∀ n y p q : Nat, y ≤ n → p * q = y * y →
    ∃ h a b, p = h * (a * a) ∧ q = h * (b * b) ∧ y = h * (a * b)
  | n, y, 0, q, _, H => by
    rw [zero_mul'] at H
    exact ⟨q, 0, 1, rfl, (mul_one' q).symm, by rw [sq_zero H]; rfl⟩
  | n, y, p + 1, 0, _, H =>
    ⟨p + 1, 1, 0, (mul_one' _).symm, rfl, sq_zero H⟩
  | 0, y, p + 1, q + 1, hy, H => by
    have h0 := eq_zero_of_le_zero hy
    subst h0
    exact (mul_eq_zero' H).elim (fun h => (succ_ne h).elim) (fun h => (succ_ne h).elim)
  | n + 1, y, p + 1, q + 1, hy, H => by
    cases lt_or_ge' y (p + 1) with
    | inr h => exact descent_step (descent n) (succ_pos' p) hy h H
    | inl h =>
      cases lt_or_ge' y (q + 1) with
      | inr h' =>
        obtain ⟨k, a, b, h1, h2, h3⟩ :=
          descent_step (descent n) (succ_pos' q) hy h' ((mul_comm' _ _).trans H)
        exact ⟨k, b, a, h2, h1, by rw [mul_comm' b a]; exact h3⟩
      | inl h' =>
        have := mul_lt_mul'' h (le_of_lt' h') (succ_pos' q)
        rw [H] at this
        exact absurd this (lt_irrefl' _)

theorem parity : ∀ n : Nat, ∃ k, n = k + k ∨ n = k + k + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => by
    obtain ⟨k, h | h⟩ := parity n
    · exact ⟨k, .inr (by rw [h])⟩
    · exact ⟨k + 1, .inl (by rw [h]; exact congrArg Nat.succ (succ_add' k k).symm)⟩

theorem double_inj : ∀ {a b : Nat}, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (succ_ne h.symm).elim
  | _ + 1, 0, h => (succ_ne h).elim
  | a + 1, b + 1, h => by
    rw [← add_assoc', ← add_assoc', succ_add' a, succ_add' b] at h
    exact congrArg Nat.succ (double_inj (Nat.succ.inj (Nat.succ.inj h)))

theorem not_odd : ∀ {a b : Nat}, a + a + 1 = b + b → False
  | _, 0, h => succ_ne h
  | 0, b + 1, h => by
    rw [← add_assoc', succ_add'] at h
    exact succ_ne (Nat.succ.inj h).symm
  | a + 1, b + 1, h => by
    rw [← add_assoc', ← add_assoc', succ_add' a, succ_add' b] at h
    exact not_odd (Nat.succ.inj (Nat.succ.inj h))

/-- Classification over the naturals. -/
theorem nat_class {x y z : Nat} (H : x * x + y * y = z * z) :
    ∃ k m n : Nat,
      ((x + k * (n * n) = k * (m * m) ∧ y = k * (2 * m * n)) ∨
       (x = k * (2 * m * n) ∧ y + k * (n * n) = k * (m * m))) ∧
      z = k * (m * m + n * n) := by
  have hxz : x ≤ z := by
    cases lt_or_ge' z x with
    | inr h => exact h
    | inl h =>
      have h1 := mul_lt_mul'' h (le_of_lt' h)
        (lt_of_le_of_lt' (zero_le' _) h)
      rw [← H] at h1
      exact absurd (lt_of_le_of_lt' (le_add_right' _ _) h1) (lt_irrefl' _)
  obtain ⟨w, rfl⟩ := le_dest hxz
  have H2 : w * (w + x + x) = y * y := by
    apply add_cancel (x * x)
    rw [H]
    exact ring (ctx x w 0 0) (A * A + B * (B + A + A)) ((A + B) * (A + B)) rfl
  obtain ⟨h, a, b, h1, h2, h3⟩ := descent y y w _ (.refl) H2
  rw [h1] at h2
  obtain ⟨k, hk | hk⟩ := parity h
  · -- `h = 2k`
    have h4 : x + k * (a * a) = k * (b * b) := by
      apply double_inj
      rw [hk] at h2
      refine Eq.trans ?_ (h2.trans ?_)
      · exact ring (ctx x k a 0) (A + B * (C * C) + (A + B * (C * C)))
          ((B + B) * (C * C) + A + A) rfl
      · exact add_mul' _ _ _
    refine ⟨k, b, a, .inl ⟨h4, ?_⟩, ?_⟩
    · rw [h3, hk]
      exact ring (ctx k a b 0) ((A + A) * (B * C)) (A * (two * C * B)) rfl
    · rw [h1, hk, mul_add', ← h4]
      exact ring (ctx x k a 0) (A + (B + B) * (C * C))
        (A + B * (C * C) + B * (C * C)) rfl
  · -- `h = 2k + 1`
    have hpos : 0 < h := by rw [hk]; exact succ_pos' _
    have hab : a ≤ b := by
      cases lt_or_ge' b a with
      | inr h' => exact h'
      | inl h' =>
        have h5 := mul_lt_mul'' h' (le_of_lt' h')
          (lt_of_le_of_lt' (zero_le' _) h')
        have h6 := mul_lt_mul_left' h5 hpos
        rw [← h2, add_assoc'] at h6
        exact absurd (lt_of_le_of_lt' (le_add_right' _ _) h6) (lt_irrefl' _)
    obtain ⟨d, rfl⟩ := le_dest hab
    have h7 : x + x = h * (d * (a + a + d)) := by
      apply add_cancel (h * (a * a))
      rw [← add_assoc', h2]
      exact ring (ctx h a d 0) (A * ((B + C) * (B + C)))
        (A * (B * B) + A * (C * (B + B + C))) rfl
    obtain ⟨n, hn | hn⟩ := parity d
    · subst hn
      have h8 : x = h * (2 * (a + n) * n) := by
        apply double_inj
        rw [h7]
        exact ring (ctx h a n 0) (A * ((C + C) * (B + B + (C + C))))
          (A * (two * (B + C) * C) + A * (two * (B + C) * C)) rfl
      refine ⟨h, a + n, n, .inr ⟨h8, ?_⟩, ?_⟩
      · rw [h3]
        exact ring (ctx h a n 0) (A * (B * (B + (C + C))) + A * (C * C))
          (A * ((B + C) * (B + C))) rfl
      · rw [h1, h8]
        exact ring (ctx h a n 0) (A * (two * (B + C) * C) + A * (B * B))
          (A * ((B + C) * (B + C) + C * C)) rfl
    · -- both `h` and `d` odd: impossible
      exfalso
      rw [hk, hn] at h7
      refine not_odd (a := k * ((n + n + 1) * (a + a + (n + n + 1)))
        + (n * (a + a + (n + n + 1)) + (a + n))) (b := x) (Eq.trans ?_ h7.symm)
      exact ring (ctx k n a 0)
        (A * ((B + B + .one) * (C + C + (B + B + .one)))
          + (B * (C + C + (B + B + .one)) + (C + B))
          + (A * ((B + B + .one) * (C + C + (B + B + .one)))
          + (B * (C + C + (B + B + .one)) + (C + B))) + .one)
        ((A + A + .one) * ((B + B + .one) * (C + C + (B + B + .one)))) rfl

/-! ### From `Nat` to `Int` -/

theorem sq_int : ∀ a : Int, a ^ 2 = Int.ofNat (a.natAbs * a.natAbs)
  | .ofNat n => by
    show Int.ofNat (1 * n * n) = Int.ofNat (n * n)
    rw [one_mul']
  | .negSucc n => by
    show Int.ofNat (1 * (n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1))
    rw [one_mul']

theorem mul_self_int (a : Int) : a * a = Int.ofNat (a.natAbs * a.natAbs) := by
  cases a <;> rfl

theorem natAbs_negOfNat : ∀ n : Nat, (Int.negOfNat n).natAbs = n
  | 0 => rfl
  | _ + 1 => rfl

theorem natAbs_neg' : ∀ a : Int, (-a).natAbs = a.natAbs
  | .ofNat n => natAbs_negOfNat n
  | .negSucc _ => rfl

theorem natAbs_mul' : ∀ a b : Int, (a * b).natAbs = a.natAbs * b.natAbs
  | .ofNat _, .ofNat _ => rfl
  | .ofNat _, .negSucc _ => natAbs_negOfNat _
  | .negSucc _, .ofNat _ => natAbs_negOfNat _
  | .negSucc _, .negSucc _ => rfl

theorem sub_self_add : ∀ b d : Nat, Int.subNatNat (b + d) b = Int.ofNat d := by
  intro b d
  have h : b - (b + d) = 0 := sub_add_self_nat b d
  unfold Int.subNatNat
  rw [h]
  show Int.ofNat (b + d - b) = _
  rw [add_sub_self b d]

theorem sub_add_self : ∀ b d : Nat, Int.subNatNat b (b + d) = Int.negOfNat d
  | b, 0 => sub_self_add b 0
  | b, d + 1 => by
    have h : b + (d + 1) - b = d + 1 := add_sub_self _ _
    unfold Int.subNatNat
    rw [h]
    rfl

theorem ofNat_sub : ∀ a b : Nat, Int.ofNat a - Int.ofNat b = Int.subNatNat a b
  | a, 0 => by
    have h := sub_self_add 0 a
    rw [zero_add'] at h
    exact h.symm
  | _, _ + 1 => rfl

theorem ofNat_mul_negOfNat : ∀ a b : Nat,
    Int.ofNat a * Int.negOfNat b = Int.negOfNat (a * b)
  | _, 0 => rfl
  | _, _ + 1 => rfl

theorem negOfNat_mul_ofNat : ∀ a b : Nat,
    Int.negOfNat a * Int.ofNat b = Int.negOfNat (a * b)
  | 0, b => by
    rw [zero_mul']
    show Int.ofNat (0 * b) = _
    rw [zero_mul']; rfl
  | _ + 1, _ => rfl

theorem diff_cases {x k m n : Nat} (h : x + k * n = k * m) :
    Int.ofNat k * (Int.ofNat m - Int.ofNat n) = Int.ofNat x ∧
    Int.ofNat k * (Int.ofNat n - Int.ofNat m) = Int.negOfNat x := by
  rw [ofNat_sub, ofNat_sub]
  cases k with
  | zero =>
    have hx : x = 0 := by
      rw [zero_mul', zero_mul'] at h; exact h
    subst hx
    have z : ∀ i : Int, Int.ofNat 0 * i = Int.ofNat 0 := by
      intro i
      cases i with
      | ofNat j => show Int.ofNat (0 * j) = _; rw [zero_mul']
      | negSucc j => show Int.negOfNat (0 * (j + 1)) = _; rw [zero_mul']; rfl
    exact ⟨z _, z _⟩
  | succ k =>
    have hle : n ≤ m := by
      refine le_of_mul_le_mul_left' (?_ : (k + 1) * n ≤ (k + 1) * m) (succ_pos' k)
      rw [← h]; exact le_add_left' _ _
    obtain ⟨d, rfl⟩ := le_dest hle
    have hx : x = (k + 1) * d := by
      apply add_cancel ((k + 1) * n)
      rw [add_comm', h, mul_add']
    rw [sub_self_add, sub_add_self, ofNat_mul_negOfNat, hx]
    exact ⟨rfl, rfl⟩

theorem sq_ofNat (m : Nat) : (Int.ofNat m) ^ 2 = Int.ofNat (m * m) := sq_int _

theorem sq_negOfNat (m : Nat) : (Int.negOfNat m) ^ 2 = Int.ofNat (m * m) := by
  rw [sq_int, natAbs_negOfNat]

theorem sign_cases : ∀ x : Int, x = Int.ofNat x.natAbs ∨ x = Int.negOfNat x.natAbs
  | .ofNat _ => .inl rfl
  | .negSucc _ => .inr rfl

/-- One leg is `±(m² - n²)k`, the other `±2mnk`: absorb the signs in `m, n`. -/
theorem legs {x y : Int} {k m n : Nat}
    (h1 : x.natAbs + k * (n * n) = k * (m * m)) (h2 : y.natAbs = k * (2 * m * n)) :
    ∃ m' n' : Int, x = Int.ofNat k * (m' ^ 2 - n' ^ 2) ∧ y = Int.ofNat k * (2 * m' * n') ∧
      m' ^ 2 + n' ^ 2 = Int.ofNat (m * m + n * n) := by
  have hd := diff_cases h1
  have e : 2 * n * m = 2 * m * n :=
    ring (ctx m n 0 0) (two * B * A) (two * A * B) rfl
  have t : ∀ a b : Nat, 2 * Int.ofNat a * Int.negOfNat b = Int.negOfNat (2 * a * b) :=
    fun a b => ofNat_mul_negOfNat (2 * a) b
  cases sign_cases x with
  | inl hx =>
    cases sign_cases y with
    | inl hy =>
      refine ⟨Int.ofNat m, Int.ofNat n, ?_, ?_, ?_⟩
      · rw [sq_ofNat, sq_ofNat, hd.1]; exact hx
      · rw [hy, h2]; rfl
      · rw [sq_ofNat, sq_ofNat]; rfl
    | inr hy =>
      refine ⟨Int.ofNat m, Int.negOfNat n, ?_, ?_, ?_⟩
      · rw [sq_ofNat, sq_negOfNat, hd.1]; exact hx
      · rw [t, ofNat_mul_negOfNat, ← h2]; exact hy
      · rw [sq_ofNat, sq_negOfNat]; rfl
  | inr hx =>
    cases sign_cases y with
    | inl hy =>
      refine ⟨Int.ofNat n, Int.ofNat m, ?_, ?_, ?_⟩
      · rw [sq_ofNat, sq_ofNat, hd.2]; exact hx
      · rw [hy, h2, ← e]; rfl
      · rw [sq_ofNat, sq_ofNat, add_comm']; rfl
    | inr hy =>
      refine ⟨Int.ofNat n, Int.negOfNat m, ?_, ?_, ?_⟩
      · rw [sq_ofNat, sq_negOfNat, hd.2]; exact hx
      · rw [t, ofNat_mul_negOfNat, e, ← h2]; exact hy
      · rw [sq_ofNat, sq_negOfNat, add_comm']; rfl

theorem hyp {z : Int} {k s : Nat} (h : z.natAbs = k * s) :
    z = Int.ofNat k * Int.ofNat s ∨ z = -Int.ofNat k * Int.ofNat s := by
  cases sign_cases z with
  | inl hz => exact .inl (by rw [hz, h]; rfl)
  | inr hz =>
    refine .inr ?_
    show z = Int.negOfNat k * Int.ofNat s
    rw [negOfNat_mul_ofNat, ← h]; exact hz

/-- The absolute value of a difference. -/
theorem natAbs_sub_cases (a b : Nat) :
    ∃ d, (Int.ofNat a - Int.ofNat b).natAbs = d ∧ (a = b + d ∨ b = a + d) := by
  rw [ofNat_sub]
  cases lt_or_ge' a b with
  | inr h =>
    obtain ⟨d, rfl⟩ := le_dest h
    exact ⟨d, by rw [sub_self_add]; rfl, .inl rfl⟩
  | inl h =>
    obtain ⟨d, rfl⟩ := le_dest (le_of_lt' h)
    exact ⟨d, by rw [sub_add_self, natAbs_negOfNat], .inr rfl⟩

/-- The identity `(k(m²-n²))² + (k·2mn)² = (k(m²+n²))²` for absolute values. -/
theorem identity (k m n : Int) :
    (k * (m ^ 2 - n ^ 2)).natAbs * (k * (m ^ 2 - n ^ 2)).natAbs +
      (k * (2 * m * n)).natAbs * (k * (2 * m * n)).natAbs =
    (k.natAbs * (m.natAbs * m.natAbs + n.natAbs * n.natAbs)) *
      (k.natAbs * (m.natAbs * m.natAbs + n.natAbs * n.natAbs)) := by
  rw [sq_int, sq_int, natAbs_mul', natAbs_mul', natAbs_mul', natAbs_mul']
  show _ + k.natAbs * (2 * m.natAbs * n.natAbs) * (k.natAbs * (2 * m.natAbs * n.natAbs)) = _
  obtain ⟨d, hd, h⟩ := natAbs_sub_cases (m.natAbs * m.natAbs) (n.natAbs * n.natAbs)
  rw [hd]
  generalize k.natAbs = K at *
  generalize m.natAbs = M at *
  generalize n.natAbs = N at *
  have e : K * (2 * M * N) * (K * (2 * M * N)) = K * K * (2 * 2 * (M * M) * (N * N)) :=
    ring (ctx K M N 0) (A * (two * B * C) * (A * (two * B * C)))
      (A * A * (two * two * (B * B) * (C * C))) rfl
  rw [e]
  cases h with
  | inl h =>
    rw [h]
    generalize N * N = S
    exact ring (ctx K S d 0) (A * C * (A * C) + A * A * (two * two * (B + C) * B))
      (A * (B + C + B) * (A * (B + C + B))) rfl
  | inr h =>
    rw [h]
    generalize M * M = S
    exact ring (ctx K S d 0) (A * C * (A * C) + A * A * (two * two * B * (B + C)))
      (A * (B + (B + C)) * (A * (B + (B + C)))) rfl

end Pyth

open Pyth in
theorem pythagorean_triple_classification (x y z : Int) :
    PythagoreanTriple x y z ↔ ∃ k m n : Int,
      (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨
      x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧
      (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2)) := by
  unfold PythagoreanTriple
  rw [mul_self_int x, mul_self_int y, mul_self_int z]
  constructor
  · intro H
    have H' : x.natAbs * x.natAbs + y.natAbs * y.natAbs = z.natAbs * z.natAbs :=
      Int.ofNat.inj H
    obtain ⟨k, m, n, h, hz⟩ := nat_class H'
    cases h with
    | inl h =>
      obtain ⟨m', n', h1, h2, h3⟩ := legs h.1 h.2
      exact ⟨Int.ofNat k, m', n', .inl ⟨h1, h2⟩, by rw [h3]; exact hyp hz⟩
    | inr h =>
      obtain ⟨m', n', h1, h2, h3⟩ := legs h.2 h.1
      exact ⟨Int.ofNat k, m', n', .inr ⟨h2, h1⟩, by rw [h3]; exact hyp hz⟩
  · intro ⟨k, m, n, hxy, hz⟩
    have hz' : z.natAbs = k.natAbs * (m.natAbs * m.natAbs + n.natAbs * n.natAbs) := by
      rw [sq_int, sq_int] at hz
      cases hz with
      | inl hz => rw [hz, natAbs_mul']; rfl
      | inr hz => rw [hz, natAbs_mul', natAbs_neg']; rfl
    apply congrArg Int.ofNat
    rw [hz', ← identity k m n]
    cases hxy with
    | inl h => rw [h.1, h.2]
    | inr h => rw [h.1, h.2]; exact add_comm' _ _

/-- info: 'pythagorean_triple_classification' does not depend on any axioms -/
#guard_msgs in
#print axioms pythagorean_triple_classification
