def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace TwoSq

/-! ### Arithmetic (where core has these lemmas, its versions depend on `propext`) -/

theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem four_mul (a : Nat) : 4 * a = a + a + a + a :=
  (Nat.mul_comm 4 a).trans (congrArg (· + a + a + a) (Nat.zero_add a))

theorem sq (a : Nat) : a ^ 2 = a * a := congrArg (· * a) (Nat.one_mul a)

theorem add_rc {a b : Nat} : ∀ {c}, a + c = b + c → a = b
  | 0, h => h
  | _ + 1, h => add_rc (Nat.succ.inj h)

/-- With `x = 2k + 1`, `y = a + 1` and `z = b + 1`, we have `x² + 4yz = 4 (N (k, a, b) + 1) + 1`. -/
def N : Nat × Nat × Nat → Nat
  | (k, a, b) => k * k + k + a * b + a + b

/-- Prove a semiring identity by multiplying out and then sorting each side. The sides are handled
separately because letting `simp` close the equation itself would use `propext`. -/
macro "ring" : tactic => `(tactic| conv => congr <;>
  simp only [N, sq, four_mul, add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero,
    Nat.zero_mul, Nat.zero_add] <;>
  simp only [Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])

theorem mod_go {r : Nat} (hr : r < 4) : ∀ q n (h : r + 4 * q < n),
    Nat.modCore.go 4 (Nat.succ_pos 3) n (r + 4 * q) h = r
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => dite_eq_right (Nat.not_le_of_lt hr)
  | q + 1, n + 1, _ => (dite_eq_left (Nat.le_add_left 4 _)).trans (mod_go hr q n _)

theorem mod_four : ∀ q {r : Nat}, r < 4 → (r + 4 * q) % 4 = r
  | 0, 0, _ => rfl
  | 0, _ + 1, hr => ite_eq_right (Nat.not_le_of_lt hr)
  | q + 1, r, hr => by
    show (if 4 ≤ r + 4 * q + 4 then Nat.modCore _ 4 else r + 4 * q + 4) = _
    rw [ite_eq_left (Nat.le_add_left ..)]
    delta Nat.modCore
    exact mod_go hr (q + 1) _ (Nat.lt_succ_self _)

theorem divide : ∀ n, ∃ q r, r < 4 ∧ n = r + 4 * q
  | 0 | 1 | 2 | 3 => ⟨0, _, by decide, rfl⟩
  | n + 4 => let ⟨q, r, hr, e⟩ := divide n; ⟨q + 1, r, hr, congrArg (· + 4) e⟩

theorem parity : ∀ n, ∃ k, n = k + k ∨ n = k + k + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => match parity n with
    | ⟨k, .inl h⟩ => ⟨k, .inr (congrArg (· + 1) h)⟩
    | ⟨k, .inr h⟩ => ⟨k + 1, .inl (by rw [h]; ring)⟩

/-! ### Alternating two involutions -/

section Walk
variable {α : Type}

theorem remove {y : α} : ∀ {l : List α}, y ∈ l →
    ∃ l' : List α, l.length = l'.length + 1 ∧ ∀ z, z ∈ l → z ≠ y → z ∈ l'
  | _ :: l, .head _ => ⟨l, rfl, fun | _, .head _, h => absurd rfl h | _, .tail _ h, _ => h⟩
  | a :: _, .tail _ h => let ⟨l', e, H⟩ := remove h
    ⟨a :: l', congrArg (· + 1) e, fun
      | _, .head _, _ => .head _
      | z, .tail _ h, hz => .tail _ (H z h hz)⟩

theorem ne_or_eq [DecidableEq α] {x y : α} {p : Prop} (h : p) : (p ∧ y ≠ x) ∨ y = x :=
  (Decidable.em (y = x)).elim .inr fun n => .inl ⟨h, n⟩

/-- Starting from `x`, apply `g` and `f` alternately. The set `S` of unvisited points is finite, so
the walk gets stuck, and that can only happen at a fixed point. -/
theorem walk [DecidableEq α] : ∀ (n : Nat) (l : List α) (f g : α → α) (S : α → Prop) (x : α),
    l.length < n → (∀ y, S y → y ∈ l) → ¬ S x → S (g x) ∨ g x = x → g (g x) = x →
    (∀ y, S y → (S (f y) ∧ f (f y) = y) ∧ (S (g y) ∨ g y = x) ∧ g (g y) = y) →
    (∃ y, S y ∧ f y = y) ∨ ∃ y, (S y ∨ y = x) ∧ g y = y
  | 0, _, _, _, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | _ + 1, _, _, _, _, x, _, _, _, .inr h, _, _ => .inr ⟨x, .inr rfl, h⟩
  | n + 1, l, f, g, S, x, hn, hl, hx, .inl hS, gg, H => by
    obtain ⟨l', e, hl'⟩ := remove (hl _ hS)
    obtain ⟨⟨h1, h2⟩, -⟩ := H _ hS
    refine (walk n l' g f (fun z => S z ∧ z ≠ g x) (g x) (Nat.lt_of_succ_lt_succ (by rwa [e] at hn))
      (fun y hy => hl' y (hl y hy.1) hy.2) (fun h => h.2 rfl) (ne_or_eq h1) h2
      fun y ⟨hy, hne⟩ => ?_).elim
      (fun ⟨y, hy, h⟩ => .inr ⟨y, .inl hy.1, h⟩)
      (fun ⟨y, hy, h⟩ => .inl ⟨y, hy.elim And.left (· ▸ hS), h⟩)
    obtain ⟨⟨fy, ffy⟩, gy, ggy⟩ := H y hy
    exact ⟨⟨⟨gy.resolve_right fun h => hne (by rw [← h, ggy]),
      fun h => hx (by rw [← gg, ← h, ggy]; exact hy)⟩, ggy⟩, ne_or_eq fy, ffy⟩

end Walk

theorem mem_map {α β : Type} (g : α → β) {x : α} : ∀ {l : List α}, x ∈ l → g x ∈ l.map g
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map g h)

theorem box : ∀ n, ∃ l : List (Nat × Nat × Nat), ∀ k a b, k + a + b < n → (k, a, b) ∈ l
  | 0 => ⟨[], fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => let ⟨l, H⟩ := box n
    have H k a b h := H k a b (Nat.lt_of_succ_lt_succ h)
    ⟨(0, 0, 0) :: (l.map (fun (k, a, b) => (k + 1, a, b)) ++
        (l.map (fun (k, a, b) => (k, a + 1, b)) ++ l.map fun (k, a, b) => (k, a, b + 1))), fun
      | 0, 0, 0, _ => .head _
      | k + 1, 0, 0, h => .tail _ (List.mem_append_left _ (mem_map _ (H k 0 0 h)))
      | k, a + 1, 0, h =>
        .tail _ (List.mem_append_right _ (List.mem_append_left _ (mem_map _ (H k a 0 h))))
      | k, a, b + 1, h =>
        .tail _ (List.mem_append_right _ (List.mem_append_right _ (mem_map _ (H k a b h))))⟩

/-! ### Zagier's involution -/

/-- Compare `k` and `a`, returning `k - a - 1` or `a - k`. -/
def cmp : Nat → Nat → Nat ⊕ Nat
  | 0, a => .inr a
  | k + 1, 0 => .inl k
  | k + 1, a + 1 => cmp k a

theorem cmp_l (e : Nat) : ∀ a, cmp (e + 1 + a) a = .inl e
  | 0 => rfl
  | a + 1 => cmp_l e a

theorem cmp_r (u : Nat) : ∀ k, cmp k (u + k) = .inr u
  | 0 => rfl
  | k + 1 => cmp_r u k

theorem split : ∀ k a, (∃ e, k = e + 1 + a) ∨ ∃ u, a = u + k
  | 0, a => .inr ⟨a, rfl⟩
  | k + 1, 0 => .inl ⟨k, rfl⟩
  | k + 1, a + 1 => (split k a).imp (fun ⟨e, h⟩ => ⟨e, congrArg (· + 1) h⟩)
      fun ⟨u, h⟩ => ⟨u, congrArg (· + 1) h⟩

def f : Nat × Nat × Nat → Nat × Nat × Nat
  | (k, a, b) => match cmp k a with
    | .inl e => (e, b + 1 + 1 + (e + a) + e, a)
    | .inr u => match cmp u (k + b) with
      | .inl d => (k + 1 + b, b, d - 1)
      | .inr w => (u, a, w)

theorem f1 (e a b : Nat) : f (e + 1 + a, a, b) = (e, b + 1 + 1 + (e + a) + e, a) := by
  rw [f, cmp_l]

theorem f2 (k d b : Nat) : f (k, d + 1 + 1 + (k + b) + k, b) = (k + 1 + b, b, d) := by
  rw [f, cmp_r]; dsimp only; rw [cmp_l]; rfl

theorem f3 {k a b u w : Nat} (ha : a = u + k) (h : k + b = w + u) : f (k, a, b) = (u, a, w) := by
  rw [f, ha, cmp_r]; dsimp only; rw [h, cmp_r]

/-- `4q + 1 = (2k + 1) (2k + 1 + 4c)` can only be prime if `k = 0`. -/
theorem root {q c k : Nat} (hp : IsPrime (1 + 4 * q)) (h : q = k * k + k + (k + k + 1) * c) :
    k = 0 := by
  have e : 1 + 4 * q = (k + k + 1) * (4 * c + (k + k) + 1) := by rw [h]; ring
  match k with
  | 0 => rfl
  | k + 1 => exact (hp.2 _ ⟨_, e⟩).elim (fun h => Nat.noConfusion (Nat.succ.inj h)) fun h =>
      Nat.noConfusion <| Nat.succ.inj <|
        Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) ((Nat.mul_one _).trans (h.trans e))

theorem f_ok : ∀ t, IsPrime (1 + 4 * (N t + 1)) →
    (N (f t) = N t ∧ f (f t) = t) ∧ (f t = t → t = (0, 0, N t)) := by
  intro (k, a, b) hp
  have lt (m n : Nat) : m < m + 1 + n := Nat.le_add_right ..
  obtain ⟨e, rfl⟩ | ⟨u, rfl⟩ := split k a
  · rw [f1]
    exact ⟨⟨by ring, f2 ..⟩, fun h => absurd (congrArg Prod.fst h) (Nat.ne_of_lt (lt ..))⟩
  obtain ⟨_ | d, rfl⟩ | ⟨w, hw⟩ := split u (k + b)
  · exact Nat.noConfusion (root (k := k + b + 1) (c := 0) hp (by ring))
  · rw [f2]
    exact ⟨⟨by ring, f1 ..⟩, fun h => absurd (congrArg Prod.fst h) (Nat.ne_of_gt (lt ..))⟩
  · rw [f3 rfl hw, f3 (Nat.add_comm u k) (by rw [Nat.add_comm u, ← hw, Nat.add_comm])]
    refine ⟨⟨add_rc (c := (u + k + 1) * u) ?_, rfl⟩, fun e => ?_⟩
    · exact (show _ = u * u + u + (u + k) + (u + k + 1) * (w + u) by ring).trans
        (by rw [← hw]; ring)
    · cases show u = k from congrArg Prod.fst e
      cases root (k := k) (c := b + 1) hp (by ring)
      exact congrArg (fun q => (0, 0, q)) (by ring)

theorem exists_rep {q : Nat} (hp : IsPrime (1 + 4 * (q + 1))) :
    ∃ a b, 1 + 4 * (q + 1) = a ^ 2 + b ^ 2 := by
  obtain ⟨l, hl⟩ := box (q + 1)
  have H t (h : N t = q) := f_ok t (h ▸ hp)
  have h0 : N (0, 0, q) = q := by ring
  have hg t (h : N t = q) : N (t.1, t.2.2, t.2.1) = q := Eq.trans (by ring) h
  obtain ⟨y, hy, h⟩ | ⟨⟨k, a, b⟩, hy, h⟩ := walk _ l f (fun t => (t.1, t.2.2, t.2.1))
    (fun t => N t = q ∧ t ≠ (0, 0, q)) (0, 0, q) (Nat.lt_succ_self _)
    (fun (k, a, b) hy => hl k a b (hy.1 ▸ Nat.lt_succ_of_le
      (Nat.le_of_add_eq (show _ + (k * k + a * b) = _ by ring))))
    (fun h => h.2 rfl) (ne_or_eq (hg _ h0)) rfl
    (fun y ⟨hy, n⟩ => have ⟨⟨h1, h2⟩, _⟩ := H y hy
      ⟨⟨⟨h1.trans hy, fun e => n (by rw [← h2, e]; exact f3 rfl (Nat.add_comm 0 q))⟩, h2⟩,
        ne_or_eq (hg y hy), rfl⟩)
  · exact absurd (hy.1 ▸ (H y hy.1).2 h) hy.2
  · cases show b = a from congrArg (·.2.1) h
    have h : N (k, a, a) = q := hy.elim And.left (· ▸ h0)
    have e : q + 1 = k * k + k + (a + 1) * (a + 1) := by rw [← h]; ring
    exact ⟨k + k + 1, a + 1 + (a + 1), by rw [e]; generalize a + 1 = c; ring⟩

theorem mod_of_rep {p a b : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) (h : p = a ^ 2 + b ^ 2) :
    p % 4 = 1 := by
  have not_even n (h : p = n + n) : False :=
    (hp.2 2 ⟨n, h.trans (Nat.two_mul n).symm⟩).elim nofun fun e => hp2 e.symm
  have mod_one k (h : p = 1 + 4 * k) : p % 4 = 1 := h ▸ mod_four k (by decide)
  obtain ⟨⟨k, rfl | rfl⟩, ⟨l, rfl | rfl⟩⟩ := And.intro (parity a) (parity b)
  · exact (not_even (k * k + k * k + (l * l + l * l)) (h.trans (by ring))).elim
  · exact mod_one (k * k + l * l + l) (h.trans (by ring))
  · exact mod_one (k * k + l * l + k) (h.trans (by ring))
  · exact (not_even (k * k + k * k + (l * l + l * l) + k + k + l + l + 1) (h.trans (by ring))).elim

end TwoSq

theorem fermats_theorem_on_sums_of_two_squares (p : Nat)
    (hp : IsPrime p) (hp2 : p ≠ 2) :
      (∃ a b : Nat, p = a ^ 2 + b ^ 2) ↔ p % 4 = 1 := by
  refine ⟨fun ⟨_, _, h⟩ => TwoSq.mod_of_rep hp hp2 h, fun h => ?_⟩
  obtain ⟨q, r, hr, rfl⟩ := TwoSq.divide p
  cases (TwoSq.mod_four q hr).symm.trans h
  match q with
  | 0 => exact absurd hp.1 (by decide)
  | q + 1 => exact TwoSq.exists_rep hp

/-- info: 'fermats_theorem_on_sums_of_two_squares' does not depend on any axioms -/
#guard_msgs in
#print axioms fermats_theorem_on_sums_of_two_squares
