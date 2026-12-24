def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace TwoSq

/-! ### A tiny axiom-free commutative semiring normaliser -/

inductive E where
  | v : Nat → E
  | one : E
  | add : E → E → E
  | mul : E → E → E

instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : OfNat E 1 := ⟨E.one⟩

def den (c : Nat → Nat) : E → Nat
  | .v i => c i
  | .one => 1
  | .add a b => den c a + den c b
  | .mul a b => den c a * den c b

def M (c : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: m => c i * M c m

def S (c : Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | m :: s => M c m + S c s

def insV (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => bif Nat.ble i j then i :: j :: m else j :: insV i m

def mulM : List Nat → List Nat → List Nat
  | [], n => n
  | i :: m, n => insV i (mulM m n)

def leM : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => bif Nat.beq i j then leM m n else Nat.ble i j

def insM (m : List Nat) : List (List Nat) → List (List Nat)
  | [] => [m]
  | n :: s => bif leM m n then m :: n :: s else n :: insM m s

def addS : List (List Nat) → List (List Nat) → List (List Nat)
  | [], t => t
  | m :: s, t => insM m (addS s t)

def mulMS (m : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | n :: s => insM (mulM m n) (mulMS m s)

def mulS : List (List Nat) → List (List Nat) → List (List Nat)
  | [], _ => []
  | m :: s, t => addS (mulMS m t) (mulS s t)

def norm : E → List (List Nat)
  | .v i => [[i]]
  | .one => [[]]
  | .add a b => addS (norm a) (norm b)
  | .mul a b => mulS (norm a) (norm b)

theorem add_lc (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem mul_as (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, mul_as a b c]

theorem mul_lc (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_as, Nat.mul_comm a b, mul_as]

theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem insV_ok (c : Nat → Nat) (i : Nat) : ∀ m, M c (insV i m) = c i * M c m
  | [] => rfl
  | j :: m => by
    show M c (bif Nat.ble i j then i :: j :: m else j :: insV i m) = c i * (c j * M c m)
    cases Nat.ble i j with
    | true => rfl
    | false =>
      show c j * M c (insV i m) = _
      rw [insV_ok c i m, mul_lc]

theorem mulM_ok (c : Nat → Nat) (n : List Nat) : ∀ m, M c (mulM m n) = M c m * M c n
  | [] => (Nat.one_mul _).symm
  | i :: m => by
    show M c (insV i (mulM m n)) = c i * M c m * M c n
    rw [insV_ok, mulM_ok c n m, mul_as]

theorem insM_ok (c : Nat → Nat) (m : List Nat) : ∀ s, S c (insM m s) = M c m + S c s
  | [] => rfl
  | n :: s => by
    show S c (bif leM m n then m :: n :: s else n :: insM m s) = M c m + (M c n + S c s)
    cases leM m n with
    | true => rfl
    | false =>
      show M c n + S c (insM m s) = _
      rw [insM_ok c m s, add_lc]

theorem addS_ok (c : Nat → Nat) (t : List (List Nat)) : ∀ s, S c (addS s t) = S c s + S c t
  | [] => (Nat.zero_add _).symm
  | m :: s => by
    show S c (insM m (addS s t)) = M c m + S c s + S c t
    rw [insM_ok, addS_ok c t s, Nat.add_assoc]

theorem mulMS_ok (c : Nat → Nat) (m : List Nat) : ∀ s, S c (mulMS m s) = M c m * S c s
  | [] => rfl
  | n :: s => by
    show S c (insM (mulM m n) (mulMS m s)) = M c m * (M c n + S c s)
    rw [insM_ok, mulMS_ok c m s, mulM_ok, Nat.left_distrib]

theorem mulS_ok (c : Nat → Nat) (t : List (List Nat)) : ∀ s, S c (mulS s t) = S c s * S c t
  | [] => (Nat.zero_mul _).symm
  | m :: s => by
    show S c (addS (mulMS m t) (mulS s t)) = (M c m + S c s) * S c t
    rw [addS_ok, mulS_ok c t s, mulMS_ok, rdist]

theorem norm_ok (c : Nat → Nat) : ∀ e, S c (norm e) = den c e
  | .v i => by
    show c i * 1 + 0 = c i
    rw [Nat.add_zero, Nat.mul_one]
  | .one => rfl
  | .add a b => by
    show S c (addS (norm a) (norm b)) = den c a + den c b
    rw [addS_ok, norm_ok c a, norm_ok c b]
  | .mul a b => by
    show S c (mulS (norm a) (norm b)) = den c a * den c b
    rw [mulS_ok, norm_ok c a, norm_ok c b]

def ctx (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Prove a semiring identity in (up to) four variables. -/
theorem ring (a b c d : Nat) (f g : E → E → E → E → E)
    (h : norm (f (.v 0) (.v 1) (.v 2) (.v 3)) = norm (g (.v 0) (.v 1) (.v 2) (.v 3))) :
    den (ctx a b c d) (f (.v 0) (.v 1) (.v 2) (.v 3))
      = den (ctx a b c d) (g (.v 0) (.v 1) (.v 2) (.v 3)) := by
  rw [← norm_ok, ← norm_ok, h]

/-! ### Basic lemmas (stated locally so as not to depend on core names or their axioms) -/

theorem ite_t {c : Prop} [h : Decidable c] {α : Type} {a b : α} (hc : c) :
    (if c then a else b) = a :=
  match h with
  | .isTrue _ => rfl
  | .isFalse n => absurd hc n

theorem ite_f {c : Prop} [h : Decidable c] {α : Type} {a b : α} (hc : ¬ c) :
    (if c then a else b) = b :=
  match h with
  | .isTrue p => absurd p hc
  | .isFalse _ => rfl

theorem dite_t {c : Prop} [h : Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} (hc : c) :
    dite c a b = a hc :=
  match h with
  | .isTrue _ => rfl
  | .isFalse n => absurd hc n

theorem dite_f {c : Prop} [h : Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} (hc : ¬ c) :
    dite c a b = b hc :=
  match h with
  | .isTrue p => absurd p hc
  | .isFalse _ => rfl

theorem succ_ne_z (n : Nat) (h : n + 1 = 0) : False := Nat.noConfusion h

theorem le_dest {a b : Nat} (h : a ≤ b) : ∃ k, a + k = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem add_rc {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0, h => h
  | _ + 1, h => add_rc (Nat.succ.inj h)

theorem add_sub (a : Nat) : ∀ b : Nat, b + a - b = a
  | 0 => by rw [Nat.zero_add]; rfl
  | b + 1 => by
    rw [Nat.add_right_comm, Nat.succ_sub_succ]
    exact add_sub a b

theorem lt_dest {a b : Nat} (h : a < b) : ∃ d, 0 < d ∧ b = a + d := by
  obtain ⟨k, hk⟩ := le_dest h
  exact ⟨k + 1, Nat.succ_pos k, by rw [← hk]; exact Nat.succ_add a k⟩

theorem lt_add {a d : Nat} (h : 0 < d) : a < a + d := Nat.add_lt_add_left h a

theorem self_le_mul (a : Nat) {b : Nat} (h : 0 < b) : a ≤ a * b := by
  have := Nat.mul_le_mul_left a h
  rwa [Nat.mul_one] at this

/-! ### Computing `% 4` -/

theorem go_fuel (y : Nat) (hy : 0 < y) : ∀ (f g x : Nat) (h : x < f) (k : x < g),
    Nat.modCore.go y hy f x h = Nat.modCore.go y hy g x k
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, k => absurd k (Nat.not_lt_zero _)
  | f + 1, g + 1, x, h, k => by
    show (if h' : y ≤ x then Nat.modCore.go y hy f (x - y) _ else x)
      = (if h' : y ≤ x then Nat.modCore.go y hy g (x - y) _ else x)
    by_cases h' : y ≤ x
    · rw [dite_t h', dite_t h']
      exact go_fuel y hy f g (x - y) _ _
    · rw [dite_f h', dite_f h']

theorem h4 : 0 < 4 := Nat.succ_pos 3

theorem core_go (n : Nat) :
    Nat.modCore n 4 = Nat.modCore.go 4 h4 (n + 1) n (Nat.lt_succ_self n) := by
  delta Nat.modCore
  exact dite_t h4

theorem core_lt (n : Nat) (h : ¬ 4 ≤ n) : Nat.modCore n 4 = n := by
  rw [core_go]
  exact dite_f h

theorem mod_core : ∀ n : Nat, n % 4 = Nat.modCore n 4
  | 0 => (core_lt 0 (by decide)).symm
  | n + 1 => by
    show (if 4 ≤ n + 1 then Nat.modCore (n + 1) 4 else n + 1) = _
    by_cases h : 4 ≤ n + 1
    · rw [ite_t h]
    · rw [ite_f h, core_lt _ h]

theorem mod_step (n : Nat) : (n + 4) % 4 = n % 4 := by
  rw [mod_core, mod_core, core_go, core_go]
  refine (dite_t (Nat.le_add_left 4 n)).trans ?_
  exact go_fuel 4 h4 (n + 4) (n + 1) n _ _

theorem mod_four (r : Nat) : ∀ q : Nat, (4 * q + r) % 4 = r % 4
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    have e : 4 * (q + 1) + r = 4 * q + r + 4 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [e, mod_step, mod_four r q]

theorem four_cases : ∀ n : Nat, ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => by
    obtain ⟨q, h | h | h | h⟩ := four_cases n
    · exact ⟨q, .inr (.inl (congrArg Nat.succ h))⟩
    · exact ⟨q, .inr (.inr (.inl (congrArg Nat.succ h)))⟩
    · exact ⟨q, .inr (.inr (.inr (congrArg Nat.succ h)))⟩
    · exact ⟨q + 1, .inl (congrArg Nat.succ h)⟩

theorem of_mod {p : Nat} (h : p % 4 = 1) : ∃ q, p = 4 * q + 1 := by
  obtain ⟨q, e | e | e | e⟩ := four_cases p
  · rw [e] at h; exact absurd ((mod_four 0 q).symm.trans h) (by decide)
  · exact ⟨q, e⟩
  · rw [e, mod_four] at h; exact absurd h (by decide)
  · rw [e, mod_four] at h; exact absurd h (by decide)

theorem four_mul (q : Nat) : 4 * q = q + q + q + q := by
  rw [Nat.mul_comm]
  show 0 + q + q + q + q = _
  rw [Nat.zero_add]

theorem parity : ∀ n : Nat, ∃ k, n = k + k ∨ n = k + k + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => by
    obtain ⟨k, h | h⟩ := parity n
    · exact ⟨k, .inr (congrArg Nat.succ h)⟩
    · refine ⟨k + 1, .inl ?_⟩
      rw [h]
      exact ring k 0 0 0 (fun k _ _ _ => k + k + 1 + 1) (fun k _ _ _ => k + 1 + (k + 1)) rfl

theorem sq (a : Nat) : a ^ 2 = a * a := by
  show 1 * a * a = a * a
  rw [Nat.one_mul]

/-! ### Consequences of primality -/

theorem not_even {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) (n : Nat) : p ≠ n + n := by
  intro h
  have : 2 ∣ p := ⟨n, by rw [h, Nat.mul_comm]; show _ = 0 + n + n; rw [Nat.zero_add]⟩
  cases hp.2 2 this with
  | inl h => exact absurd h (by decide)
  | inr h => exact hp2 h.symm

theorem factor {p : Nat} (hp : IsPrime p) {a b : Nat} (h : p = a * b) : a = 1 ∨ b = 1 := by
  cases hp.2 a ⟨b, h⟩ with
  | inl h => exact .inl h
  | inr e =>
    right
    have hpos : 0 < a := by rw [e]; exact Nat.lt_of_lt_of_le (by decide) hp.1
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [← h, Nat.mul_one, e]

theorem not_sq {p : Nat} (hp : IsPrime p) (n : Nat) : p ≠ n * n := by
  intro h
  have : n = 1 := (factor hp h).elim id id
  rw [this] at h
  have := hp.1
  rw [h] at this
  exact absurd this (by decide)

/-! ### Parity of finite sets with an involution -/

section Inv
variable {α : Type}

def ND : List α → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ ND l

theorem mem_cons_cases {a x : α} {l : List α} (h : x ∈ a :: l) : x = a ∨ x ∈ l := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem remove (x : α) : ∀ l : List α, ND l → x ∈ l →
    ∃ l', l.length = l'.length + 1 ∧ ND l' ∧ (∀ y, y ∈ l' → y ∈ l ∧ y ≠ x) ∧
      (∀ y, y ∈ l → y = x ∨ y ∈ l')
  | [], _, h => nomatch h
  | a :: l, hn, h => by
    cases h with
    | head =>
      exact ⟨l, rfl, hn.2, fun y hy => ⟨.tail _ hy, fun e => hn.1 (e ▸ hy)⟩,
        fun y hy => mem_cons_cases hy⟩
    | tail _ h =>
      obtain ⟨l', e, hn', h1, h2⟩ := remove x l hn.2 h
      refine ⟨a :: l', congrArg Nat.succ e, ⟨fun ha => hn.1 (h1 a ha).1, hn'⟩, ?_, ?_⟩
      · intro y hy
        cases mem_cons_cases hy with
        | inl e => exact ⟨e ▸ .head _, fun e' => hn.1 (by rw [← e, e']; exact h)⟩
        | inr hy => exact ⟨.tail _ (h1 y hy).1, (h1 y hy).2⟩
      · intro y hy
        cases mem_cons_cases hy with
        | inl e => exact .inr (e ▸ .head _)
        | inr hy => exact (h2 y hy).imp id (.tail _)

theorem even_of_free (f : α → α) : ∀ (n : Nat) (l : List α), l.length ≤ n → ND l →
    (∀ x, x ∈ l → f x ∈ l) → (∀ x, x ∈ l → f (f x) = x) → (∀ x, x ∈ l → f x ≠ x) →
    ∃ k, l.length = k + k
  | _, [], _, _, _, _, _ => ⟨0, rfl⟩
  | 0, _ :: _, h, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a :: l, h, hn, hc, hi, hf => by
    have ha : a ∈ a :: l := .head _
    have hfa : f a ∈ l := (mem_cons_cases (hc a ha)).elim (fun e => absurd e (hf a ha)) id
    obtain ⟨l', e, hn', h1, h2⟩ := remove (f a) l hn.2 hfa
    have sub : ∀ x, x ∈ l' → x ∈ a :: l := fun x hx => .tail _ (h1 x hx).1
    have hle : l'.length ≤ n := by
      have h' : l.length ≤ n := Nat.le_of_succ_le_succ h
      rw [e] at h'
      exact Nat.le_of_succ_le h'
    obtain ⟨k, hk⟩ := even_of_free f n l' hle hn' (by
      intro x hx
      cases mem_cons_cases (hc x (sub x hx)) with
      | inl e' =>
        exact absurd (by rw [← e', hi x (sub x hx)]) (h1 x hx).2
      | inr h' =>
        cases h2 _ h' with
        | inr h => exact h
        | inl e' =>
          have : x = a := by rw [← hi x (sub x hx), e', hi a ha]
          exact absurd (this ▸ (h1 x hx).1) hn.1)
      (fun x hx => hi x (sub x hx)) (fun x hx => hf x (sub x hx))
    refine ⟨k + 1, ?_⟩
    show l.length + 1 = _
    rw [e, hk]
    exact ring k 0 0 0 (fun k _ _ _ => k + k + 1 + 1) (fun k _ _ _ => k + 1 + (k + 1)) rfl

theorem find [DecidableEq α] (g : α → α) : ∀ l : List α,
    (∃ x, x ∈ l ∧ g x = x) ∨ (∀ x, x ∈ l → g x ≠ x)
  | [] => .inr fun _ h => nomatch h
  | a :: l => by
    by_cases h : g a = a
    · exact .inl ⟨a, .head _, h⟩
    · cases find g l with
      | inl h' => obtain ⟨x, hx, e⟩ := h'; exact .inl ⟨x, .tail _ hx, e⟩
      | inr h' =>
        refine .inr fun x hx => ?_
        cases mem_cons_cases hx with
        | inl e => exact e ▸ h
        | inr hx => exact h' x hx

theorem odd_ne_even : ∀ a b : Nat, a + a + 1 ≠ b + b
  | _, 0, h => succ_ne_z _ h
  | 0, b + 1, h => by
    have h : 0 = b + 1 + b := Nat.succ.inj h
    rw [Nat.succ_add] at h
    exact succ_ne_z _ h.symm
  | a + 1, b + 1, h => by
    refine odd_ne_even a b (Nat.succ.inj (Nat.succ.inj ?_))
    refine Eq.trans ?_ (h.trans ?_)
    · exact ring a 0 0 0 (fun a _ _ _ => a + a + 1 + 1 + 1) (fun a _ _ _ => a + 1 + (a + 1) + 1) rfl
    · exact ring b 0 0 0 (fun k _ _ _ => k + 1 + (k + 1)) (fun k _ _ _ => k + k + 1 + 1) rfl

/-- If `f`, `g` are involutions and `f` has exactly one fixed point, `g` has one too. -/
theorem fixed_point [DecidableEq α] (f g : α → α) (l : List α) (hn : ND l) (x₀ : α) (h0 : x₀ ∈ l)
    (fc : ∀ x, x ∈ l → f x ∈ l) (fi : ∀ x, x ∈ l → f (f x) = x)
    (f0 : f x₀ = x₀) (fu : ∀ x, x ∈ l → f x = x → x = x₀)
    (gc : ∀ x, x ∈ l → g x ∈ l) (gi : ∀ x, x ∈ l → g (g x) = x) :
    ∃ x, x ∈ l ∧ g x = x := by
  cases find g l with
  | inl h => exact h
  | inr h =>
    exfalso
    obtain ⟨b, hb⟩ := even_of_free g _ l (Nat.le_refl _) hn gc gi h
    obtain ⟨l', e, hn', h1, h2⟩ := remove x₀ l hn h0
    obtain ⟨a, ha⟩ := even_of_free f _ l' (Nat.le_refl _) hn' (by
      intro x hx
      cases h2 _ (fc x (h1 x hx).1) with
      | inr h => exact h
      | inl e' =>
        exact absurd (by rw [← fi x (h1 x hx).1, e', f0]) (h1 x hx).2)
      (fun x hx => fi x (h1 x hx).1)
      (fun x hx e' => (h1 x hx).2 (fu x (h1 x hx).1 e'))
    exact odd_ne_even a b (by rw [← ha, ← e, hb])

/-- Filter and deduplicate. -/
theorem collect [DecidableEq α] (P : α → Prop) [DecidablePred P] : ∀ m : List α,
    ∃ l, ND l ∧ (∀ x, x ∈ l → P x) ∧ (∀ x, x ∈ m → P x → x ∈ l)
  | [] => ⟨[], trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | a :: m => by
    obtain ⟨l, hn, h1, h2⟩ := collect P m
    by_cases hP : P a
    · cases find (fun _ => a) l with
      | inl h =>
        obtain ⟨x, hx, e⟩ := h
        refine ⟨l, hn, h1, fun y hy hPy => ?_⟩
        cases mem_cons_cases hy with
        | inl e' => rw [e', show a = x from e]; exact hx
        | inr hy => exact h2 y hy hPy
      | inr h =>
        refine ⟨a :: l, ⟨fun ha => h a ha rfl, hn⟩, ?_, ?_⟩
        · intro y hy
          cases mem_cons_cases hy with
          | inl e => exact e ▸ hP
          | inr hy => exact h1 y hy
        · intro y hy hPy
          cases mem_cons_cases hy with
          | inl e => exact e ▸ .head _
          | inr hy => exact .tail _ (h2 y hy hPy)
    · refine ⟨l, hn, h1, fun y hy hPy => ?_⟩
      cases mem_cons_cases hy with
      | inl e => exact absurd (e ▸ hPy) hP
      | inr hy => exact h2 y hy hPy

theorem cover (Q : Nat → α → Prop) (h : ∀ i, ∃ m : List α, ∀ t, Q i t → t ∈ m) :
    ∀ n : Nat, ∃ m : List α, ∀ i, i < n → ∀ t, Q i t → t ∈ m
  | 0 => ⟨[], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := cover Q h n
    obtain ⟨m', hm'⟩ := h n
    refine ⟨m ++ m', fun i hi t ht => ?_⟩
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => exact List.mem_append_right _ (hm' t (e ▸ ht))
    | inr hi => exact List.mem_append_left _ (hm i hi t ht)

end Inv

/-! ### Zagier's involution -/

abbrev T := Nat × Nat × Nat

theorem box (n : Nat) : ∃ m : List T, ∀ x y z, x < n → y < n → z < n → (x, y, z) ∈ m := by
  obtain ⟨m, hm⟩ := cover (fun x (t : T) => ∃ y z, y < n ∧ z < n ∧ t = (x, y, z)) (fun x => by
    obtain ⟨m, hm⟩ := cover (fun y (t : T) => ∃ z, z < n ∧ t = (x, y, z)) (fun y => by
      obtain ⟨m, hm⟩ := cover (fun z (t : T) => t = (x, y, z))
        (fun z => ⟨[(x, y, z)], fun t ht => ht ▸ .head _⟩) n
      exact ⟨m, fun t ⟨z, hz, e⟩ => hm z hz t e⟩) n
    exact ⟨m, fun t ⟨y, z, hy, hz, e⟩ => hm y hy t ⟨z, hz, e⟩⟩) n
  exact ⟨m, fun x y z hx hy hz => hm x hx _ ⟨y, z, hy, hz, rfl⟩⟩

def P (p : Nat) (t : T) : Prop :=
  t.1 * t.1 + (t.2.1 * t.2.2 + t.2.1 * t.2.2 + t.2.1 * t.2.2 + t.2.1 * t.2.2) = p

instance (p : Nat) : DecidablePred (P p) := fun _ => Nat.decEq _ _

def f (t : T) : T :=
  if t.1 + t.2.2 < t.2.1 then (t.1 + (t.2.2 + t.2.2), t.2.2, t.2.1 - (t.1 + t.2.2))
  else if t.2.1 + t.2.1 < t.1 then
    (t.1 - (t.2.1 + t.2.1), t.1 + t.2.2 - t.2.1, t.2.1)
  else (t.2.1 + t.2.1 - t.1, t.2.1, t.1 + t.2.2 - t.2.1)

def g (t : T) : T := (t.1, t.2.2, t.2.1)

theorem f1 (x z d : Nat) (hd : 0 < d) : f (x, x + z + d, z) = (x + (z + z), z, d) := by
  refine (ite_t (lt_add hd)).trans ?_
  show (x + (z + z), z, x + z + d - (x + z)) = _
  rw [add_sub]

theorem f2 (y e z : Nat) (he : 0 < e) : f (y + y + e, y, z) = (e, y + e + z, y) := by
  have h1 : ¬ (y + y + e + z < y) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.not_lt_of_le (Nat.le_add_right _ _)
  refine (ite_f h1).trans ((ite_t (lt_add he)).trans ?_)
  show (y + y + e - (y + y), y + y + e + z - y, y) = _
  rw [add_sub, Nat.add_assoc y y e, Nat.add_assoc y (y + e) z, add_sub]

theorem f3 (x y z u w : Nat) (hu : y + y = x + u) (hw : x + z = y + w) :
    f (x, y, z) = (u, y, w) := by
  have h1 : ¬ (x + z < y) := by rw [hw]; exact Nat.not_lt_of_le (Nat.le_add_right _ _)
  have h2 : ¬ (y + y < x) := by rw [hu]; exact Nat.not_lt_of_le (Nat.le_add_right _ _)
  refine (ite_f h1).trans ((ite_f h2).trans ?_)
  show (y + y - x, y, x + z - y) = _
  rw [hu, hw, add_sub, add_sub]

/-- Case analysis on a solution. -/
theorem cases3 {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) {x y z : Nat} (h : P p (x, y, z)) :
    0 < x ∧ 0 < y ∧ 0 < z ∧
    ((∃ d, 0 < d ∧ y = x + z + d) ∨ (∃ e, 0 < e ∧ x = y + y + e) ∨
      (∃ u w, 0 < u ∧ 0 < w ∧ y + y = x + u ∧ x + z = y + w)) := by
  have h : x * x + (y * z + y * z + y * z + y * z) = p := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, Nat.zero_mul, Nat.zero_add] at h
    exact not_even hp hp2 (y * z + y * z) (by rw [← h, Nat.add_assoc])
  · refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, Nat.zero_mul] at h
    exact not_sq hp x h.symm
  · refine Nat.pos_of_ne_zero fun e => ?_
    rw [e, Nat.mul_zero] at h
    exact not_sq hp x h.symm
  · rcases Nat.lt_trichotomy (x + z) y with h1 | h1 | h1
    · exact .inl (lt_dest h1)
    · refine absurd ?_ (not_sq hp (x + (z + z)))
      rw [← h, ← h1]
      exact ring x z 0 0 (fun x z _ _ => x * x + ((x+z)*z + (x+z)*z + (x+z)*z + (x+z)*z))
        (fun x z _ _ => (x + (z + z)) * (x + (z + z))) rfl
    · rcases Nat.lt_trichotomy (y + y) x with h2 | h2 | h2
      · exact .inr (.inl (lt_dest h2))
      · refine absurd ?_ (not_even hp hp2 (y * y + y * y + (y * z + y * z)))
        rw [← h, ← h2]
        exact ring y z 0 0 (fun y z _ _ => (y + y) * (y + y) + (y*z + y*z + y*z + y*z))
          (fun y z _ _ => y * y + y * y + (y * z + y * z) + (y * y + y * y + (y * z + y * z))) rfl
      · obtain ⟨u, hu, eu⟩ := lt_dest h2
        obtain ⟨w, hw, ew⟩ := lt_dest h1
        exact .inr (.inr ⟨u, w, hu, hw, eu, ew⟩)

theorem f_closed {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) (t : T) (h : P p t) : P p (f t) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨_, _, _, ⟨d, hd, e⟩ | ⟨e, he, e'⟩ | ⟨u, w, _, _, hu, hw⟩⟩ := cases3 hp hp2 h
  · subst e
    rw [f1 _ _ _ hd]
    refine Eq.trans ?_ h
    exact ring x z d 0
      (fun x z d _ => (x + (z + z)) * (x + (z + z)) + (z * d + z * d + z * d + z * d))
      (fun x z d _ => x * x + ((x+z+d)*z + (x+z+d)*z + (x+z+d)*z + (x+z+d)*z)) rfl
  · subst e'
    rw [f2 _ _ _ he]
    refine Eq.trans ?_ h
    exact ring y e z 0
      (fun y e z _ => e * e + ((y+e+z)*y + (y+e+z)*y + (y+e+z)*y + (y+e+z)*y))
      (fun y e z _ => (y + y + e) * (y + y + e) + (y * z + y * z + y * z + y * z)) rfl
  · rw [f3 _ _ _ _ _ hu hw]
    refine Eq.trans ?_ h
    show u * u + (y * w + y * w + y * w + y * w) = x * x + (y * z + y * z + y * z + y * z)
    -- add `4 y²` on both sides
    refine add_rc (c := (y + y) * (y + y)) ?_
    have s1 : u * u + (y * w + y * w + y * w + y * w) + (y + y) * (y + y)
        = u * u + (y + y) * ((y + w) + (y + w)) :=
      ring u y w 0 (fun u y w _ => u * u + (y * w + y * w + y * w + y * w) + (y + y) * (y + y))
        (fun u y w _ => u * u + (y + y) * ((y + w) + (y + w))) rfl
    have s2 : u * u + (y + y) * ((x + z) + (x + z))
        = u * u + (y + y) * (x + x) + (y * z + y * z + y * z + y * z) :=
      ring u y x z (fun u y x z => u * u + (y + y) * ((x + z) + (x + z)))
        (fun u y x z => u * u + (y + y) * (x + x) + (y * z + y * z + y * z + y * z)) rfl
    rw [s1, ← hw, s2, hu, Nat.add_right_comm (x * x)]
    refine congrArg (· + (y * z + y * z + y * z + y * z)) ?_
    exact ring u x 0 0 (fun u x _ _ => u * u + (x + u) * (x + x))
      (fun u x _ _ => x * x + (x + u) * (x + u)) rfl

theorem f_inv {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) (t : T) (h : P p t) : f (f t) = t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, ⟨d, hd, e⟩ | ⟨e, he, e'⟩ | ⟨u, w, _, _, hu, hw⟩⟩ := cases3 hp hp2 h
  · subst e
    rw [f1 _ _ _ hd, Nat.add_comm x (z + z), f2 _ _ _ hx, Nat.add_comm z x]
  · subst e'
    rw [f2 _ _ _ he, Nat.add_comm y e, f1 _ _ _ hz, Nat.add_comm e (y + y)]
  · rw [f3 _ _ _ _ _ hu hw]
    refine f3 _ _ _ _ _ (hu.trans (Nat.add_comm _ _)) ?_
    refine add_rc (c := x) ?_
    have s1 : u + w + x = (x + u) + w :=
      ring u w x 0 (fun u w x _ => u + w + x) (fun u w x _ => (x + u) + w) rfl
    rw [s1, ← hu, Nat.add_assoc, ← hw]
    exact ring y x z 0 (fun y x z _ => y + (x + z)) (fun y x z _ => y + z + x) rfl

theorem f_fix {q : Nat} (hp : IsPrime (4 * q + 1)) (hp2 : 4 * q + 1 ≠ 2) (t : T)
    (h : P (4 * q + 1) t) (hf : f t = t) : t = (1, 1, q) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, ⟨d, hd, e⟩ | ⟨e, he, e'⟩ | ⟨u, w, _, _, hu, hw⟩⟩ := cases3 hp hp2 h
  · subst e
    rw [f1 _ _ _ hd] at hf
    have h1 : x + (z + z) = x := congrArg Prod.fst hf
    have : x < x + (z + z) := lt_add (Nat.lt_of_lt_of_le hz (Nat.le_add_right _ _))
    rw [h1] at this
    exact absurd this (Nat.lt_irrefl _)
  · subst e'
    rw [f2 _ _ _ he] at hf
    have h1 : e = y + y + e := congrArg Prod.fst hf
    have : e < e + (y + y) := lt_add (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))
    rw [Nat.add_comm, ← h1] at this
    exact absurd this (Nat.lt_irrefl _)
  · rw [f3 _ _ _ _ _ hu hw] at hf
    have h1 : u = x := congrArg Prod.fst hf
    rw [h1] at hu
    have hxy : y = x := by
      rcases Nat.lt_trichotomy y x with l | l | l
      · have := Nat.add_lt_add l l
        rw [hu] at this
        exact absurd this (Nat.lt_irrefl _)
      · exact l
      · have := Nat.add_lt_add l l
        rw [hu] at this
        exact absurd this (Nat.lt_irrefl _)
    subst hxy
    have h : y * y + (y * z + y * z + y * z + y * z) = 4 * q + 1 := h
    have h' : 4 * q + 1 = y * (y + (z + z + z + z)) := by
      rw [← h]
      exact ring y z 0 0 (fun y z _ _ => y * y + (y * z + y * z + y * z + y * z))
        (fun y z _ _ => y * (y + (z + z + z + z))) rfl
    cases factor hp h' with
    | inl e =>
      subst e
      rw [Nat.one_mul, Nat.one_mul, Nat.add_comm, ← four_mul] at h
      have : z = q := Nat.eq_of_mul_eq_mul_left h4 (Nat.succ.inj h)
      rw [this]
    | inr e =>
      have : 1 + 1 ≤ y + (z + z + z + z) := Nat.add_le_add hy (Nat.le_trans hz (Nat.le_add_left _ _))
      rw [e] at this
      exact absurd this (by decide)

theorem bound {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) {x y z : Nat} (h : P p (x, y, z)) :
    x < p + 1 ∧ y < p + 1 ∧ z < p + 1 := by
  obtain ⟨hx, hy, hz, _⟩ := cases3 hp hp2 h
  have h : x * x + (y * z + y * z + y * z + y * z) = p := h
  have hyz : y * z ≤ p := by
    rw [← h]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  refine ⟨Nat.lt_succ_of_le ?_, Nat.lt_succ_of_le ?_, Nat.lt_succ_of_le ?_⟩
  · refine Nat.le_trans (self_le_mul x hx) ?_
    rw [← h]; exact Nat.le_add_right _ _
  · exact Nat.le_trans (self_le_mul y hz) hyz
  · refine Nat.le_trans (self_le_mul z hy) ?_
    rw [Nat.mul_comm]; exact hyz

theorem g_closed {p : Nat} (t : T) (h : P p t) : P p (g t) := by
  obtain ⟨x, y, z⟩ := t
  refine Eq.trans ?_ h
  show x * x + (z * y + z * y + z * y + z * y) = _
  rw [Nat.mul_comm z y]

theorem exists_rep {q : Nat} (hp : IsPrime (4 * q + 1)) (hp2 : 4 * q + 1 ≠ 2) :
    ∃ a b : Nat, 4 * q + 1 = a ^ 2 + b ^ 2 := by
  obtain ⟨m, hm⟩ := box (4 * q + 1 + 1)
  obtain ⟨l, hn, h1, h2⟩ := collect (P (4 * q + 1)) m
  have mem : ∀ t, P (4 * q + 1) t → t ∈ l := fun (x, y, z) h =>
    have b := bound hp hp2 h
    h2 _ (hm x y z b.1 b.2.1 b.2.2) h
  have p0 : P (4 * q + 1) (1, 1, q) := by
    show 1 * 1 + (1 * q + 1 * q + 1 * q + 1 * q) = _
    rw [Nat.one_mul, Nat.one_mul, four_mul, Nat.add_comm]
  obtain ⟨⟨x, y, z⟩, ht, e⟩ := fixed_point f g l hn (1, 1, q) (mem _ p0)
    (fun x hx => mem _ (f_closed hp hp2 x (h1 x hx))) (fun x hx => f_inv hp hp2 x (h1 x hx))
    (f3 1 1 q 1 q rfl rfl) (fun x hx e => f_fix hp hp2 x (h1 x hx) e)
    (fun x hx => mem _ (g_closed x (h1 x hx))) (fun _ _ => rfl)
  have e : z = y := congrArg (fun t : T => t.2.1) e
  subst e
  refine ⟨x, z + z, ?_⟩
  rw [sq, sq, ← h1 _ ht]
  exact ring x z 0 0 (fun x z _ _ => x * x + (z * z + z * z + z * z + z * z))
    (fun x z _ _ => x * x + (z + z) * (z + z)) rfl

theorem mod_of_rep {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) {a b : Nat}
    (h : p = a * a + b * b) : p % 4 = 1 := by
  have key : ∀ k l : Nat, (k + k + 1) * (k + k + 1) + (l + l) * (l + l)
      = 4 * (k * k + k + l * l) + 1 := fun k l => by
    rw [four_mul]
    exact ring k l 0 0 (fun k l _ _ => (k + k + 1) * (k + k + 1) + (l + l) * (l + l))
      (fun k l _ _ => k * k + k + l * l + (k * k + k + l * l) + (k * k + k + l * l)
        + (k * k + k + l * l) + 1) rfl
  obtain ⟨k, hk | hk⟩ := parity a <;> obtain ⟨l, hl | hl⟩ := parity b <;> subst hk <;> subst hl
  · refine absurd (h.trans ?_) (not_even hp hp2 (k * k + k * k + (l * l + l * l)))
    exact ring k l 0 0 (fun k l _ _ => (k + k) * (k + k) + (l + l) * (l + l))
      (fun k l _ _ => k * k + k * k + (l * l + l * l) + (k * k + k * k + (l * l + l * l))) rfl
  · rw [h, Nat.add_comm, key, mod_four]
  · rw [h, key, mod_four]
  · refine absurd (h.trans ?_)
      (not_even hp hp2 (k * k + k * k + k + k + (l * l + l * l + l + l) + 1))
    exact ring k l 0 0 (fun k l _ _ => (k + k + 1) * (k + k + 1) + (l + l + 1) * (l + l + 1))
      (fun k l _ _ => k * k + k * k + k + k + (l * l + l * l + l + l) + 1
        + (k * k + k * k + k + k + (l * l + l * l + l + l) + 1)) rfl

end TwoSq

theorem fermats_theorem_on_sums_of_two_squares (p : Nat)
    (hp : IsPrime p) (hp2 : p ≠ 2) :
      (∃ a b : Nat, p = a ^ 2 + b ^ 2) ↔ p % 4 = 1 := by
  constructor
  · intro ⟨a, b, h⟩
    rw [TwoSq.sq, TwoSq.sq] at h
    exact TwoSq.mod_of_rep hp hp2 h
  · intro h
    obtain ⟨q, e⟩ := TwoSq.of_mod h
    subst e
    exact TwoSq.exists_rep hp hp2

/-- info: 'fermats_theorem_on_sums_of_two_squares' does not depend on any axioms -/
#guard_msgs in
#print axioms fermats_theorem_on_sums_of_two_squares
