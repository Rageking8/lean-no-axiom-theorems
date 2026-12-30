namespace F4

/-! ### Semiring identities -/

theorem add_mul (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem mul_left_comm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc, Nat.mul_comm a b, mul_assoc]

theorem four_mul (x : Nat) : 4*x = (x+x)+(x+x) := by
  rw [show 4*x = (2+2)*x from rfl, add_mul, Nat.two_mul]

theorem mul_four (x : Nat) : x*4 = (x+x)+(x+x) := (Nat.mul_comm _ _).trans (four_mul x)

/-- Normalise both sides separately: closing `a = a` inside `simp` would use `propext`. -/
macro "nring" : tactic => `(tactic| (
  conv => lhs; simp only [four_mul, mul_four, Nat.two_mul, Nat.mul_two, Nat.mul_one, Nat.one_mul,
    Nat.add_zero, Nat.mul_add, add_mul, mul_assoc, mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  conv => rhs; simp only [four_mul, mul_four, Nat.two_mul, Nat.mul_two, Nat.mul_one, Nat.one_mul,
    Nat.add_zero, Nat.mul_add, add_mul, mul_assoc, mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]))

/-! ### Cancellation, order and divisibility -/

theorem add_left_cancel {n m k : Nat} (h : n + m = n + k) : m = k := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem le_dest {a b : Nat} (h : a ≤ b) : ∃ k, a + k = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => cases ih with | intro k hk => exact ⟨k+1, congrArg (·+1) hk⟩

theorem pos_left {a b : Nat} (h : 0 < a*b) : 0 < a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ n => exact Nat.succ_pos n

theorem pos_right {a b : Nat} (h : 0 < a*b) : 0 < b := by
  rw [Nat.mul_comm] at h; exact pos_left h

theorem dvd_refl (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem dvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  cases h1 with | intro p hp =>
  cases h2 with | intro q hq =>
  exact ⟨p*q, by rw [hq, hp, mul_assoc]⟩

theorem dvd_add {d a b : Nat} (h1 : d ∣ a) (h2 : d ∣ b) : d ∣ a + b := by
  cases h1 with | intro p hp =>
  cases h2 with | intro q hq =>
  exact ⟨p+q, by rw [hp, hq, Nat.mul_add]⟩

theorem dvd_add_cancel {d a b : Nat} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  cases h1 with | intro p hp =>
  cases h2 with | intro q hq =>
  cases Nat.le_total p q with
  | inl h =>
    cases le_dest h with | intro r hr =>
    refine ⟨r, add_left_cancel (n := a) ?_⟩
    rw [hq, ← hr, Nat.mul_add, hp]
  | inr h =>
    have h3 : a + b ≤ a + 0 := by
      rw [hq, Nat.add_zero, hp]; exact Nat.mul_le_mul_left d h
    have h4 : a + b = a + 0 := Nat.le_antisymm h3 (Nat.le_add_right a b)
    exact ⟨0, add_left_cancel h4⟩

theorem dvd_mul_of_dvd {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a*b :=
  dvd_trans h ⟨b, rfl⟩

theorem le_of_dvd {a b : Nat} (hb : 0 < b) (h : a ∣ b) : a ≤ b := by
  cases h with | intro q hq =>
  rw [hq] at hb ⊢
  exact Nat.le_mul_of_pos_right a (pos_right hb)

theorem dvd_antisymm {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h1 : a ∣ b) (h2 : b ∣ a) : a = b :=
  Nat.le_antisymm (le_of_dvd hb h1) (le_of_dvd ha h2)

theorem eq_one {d : Nat} (h : d ∣ 1) : d = 1 := by
  cases d with
  | zero => exact absurd (le_of_dvd (Nat.succ_pos 0) h) (by cases h with | intro q hq =>
      rw [Nat.zero_mul] at hq; exact absurd hq (by decide))
  | succ n => exact dvd_antisymm (Nat.succ_pos n) (Nat.succ_pos 0) h ⟨n+1, (Nat.one_mul _).symm⟩

theorem sq_inj {a b : Nat} (h : a*a = b*b) : a = b := by
  have key : ∀ {a b : Nat}, a < b → a*a < b*b := fun {a b} h1 =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h1))
      (Nat.mul_lt_mul_of_pos_right h1 (Nat.lt_of_le_of_lt (Nat.zero_le a) h1))
  cases Nat.lt_or_ge a b with
  | inl h1 => exact absurd h (Nat.ne_of_lt (key h1))
  | inr h1 =>
    cases Nat.eq_or_lt_of_le h1 with
    | inl h2 => exact h2.symm
    | inr h2 => exact absurd h.symm (Nat.ne_of_lt (key h2))

/-! ### Greatest common divisors -/

/-- Existence of gcds, with the strong property that yields Euclid's lemma. -/
theorem gcd_ex (N : Nat) : ∀ a b : Nat, a + b ≤ N →
    ∃ g, g ∣ a ∧ g ∣ b ∧ ∀ c d, d ∣ c*a → d ∣ c*b → d ∣ c*g := by
  induction N with
  | zero =>
    intro a b h
    cases a with
    | zero => exact ⟨b, ⟨0, rfl⟩, dvd_refl b, fun _ _ _ h => h⟩
    | succ a => rw [Nat.succ_add] at h; exact absurd h (Nat.not_succ_le_zero _)
  | succ N ih =>
    -- one subtraction step
    have key : ∀ a r : Nat, 0 < a → a + (a + r) ≤ N+1 →
        ∃ g, g ∣ a ∧ g ∣ a+r ∧ ∀ c d, d ∣ c*a → d ∣ c*(a+r) → d ∣ c*g := by
      intro a r ha h
      have h1 : a + r < a + (a + r) := by
        rw [Nat.add_comm a (a+r)]; exact Nat.lt_add_of_pos_right ha
      cases ih a r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 h)) with | intro g hg =>
      refine ⟨g, hg.1, dvd_add hg.1 hg.2.1, fun c d h2 h3 => hg.2.2 c d h2 ?_⟩
      rw [Nat.mul_add] at h3
      exact dvd_add_cancel h2 h3
    intro a b h
    cases a with
    | zero => exact ⟨b, ⟨0, rfl⟩, dvd_refl b, fun _ _ _ h => h⟩
    | succ a =>
      cases b with
      | zero => exact ⟨a+1, dvd_refl _, ⟨0, rfl⟩, fun _ _ h _ => h⟩
      | succ b =>
        cases Nat.le_total (a+1) (b+1) with
        | inl hab =>
          cases le_dest hab with | intro r hr =>
          rw [← hr] at h ⊢
          exact key (a+1) r (Nat.succ_pos a) h
        | inr hab =>
          cases le_dest hab with | intro r hr =>
          rw [← hr] at h ⊢
          rw [Nat.add_comm] at h
          cases key (b+1) r (Nat.succ_pos b) h with | intro g hg =>
          exact ⟨g, hg.2.1, hg.1, fun c d h1 h2 => hg.2.2 c d h2 h1⟩

/-- `a` and `b` are coprime. -/
def Cop (a b : Nat) : Prop := ∀ d, d ∣ a → d ∣ b → d ∣ 1

theorem Cop.symm {a b : Nat} (h : Cop a b) : Cop b a := fun d h1 h2 => h d h2 h1

/-- Euclid's lemma. -/
theorem euclid {k m b : Nat} (h : Cop k b) (h1 : k ∣ m*b) : k ∣ m := by
  cases gcd_ex _ k b (Nat.le_refl _) with | intro g hg =>
  have h2 := hg.2.2 m k ⟨m, Nat.mul_comm _ _⟩ h1
  rw [eq_one (h g hg.1 hg.2.1), Nat.mul_one] at h2
  exact h2

theorem dvd1 {a b d : Nat} (h : Cop a b) (ha : d ∣ a) (hb : d ∣ b*b) : d ∣ 1 :=
  h d ha (euclid (fun e h1 h2 => h e (dvd_trans h1 ha) h2) hb)

/-- Divide out the gcd. -/
theorem reduce {a b : Nat} (ha : 0 < a) :
    ∃ g a' b', 0 < g ∧ a = g*a' ∧ b = g*b' ∧ Cop a' b' := by
  cases gcd_ex _ a b (Nat.le_refl _) with | intro g hg =>
  cases hg with | intro h1 hg =>
  cases hg with | intro h2 h3 =>
  cases h1 with | intro a' h1 =>
  cases h2 with | intro b' h2 =>
  have hg0 : 0 < g := by rw [h1] at ha; exact pos_left ha
  refine ⟨g, a', b', hg0, h1, h2, fun d hd1 hd2 => ?_⟩
  have h4 : g*d ∣ 1*g := by
    refine h3 1 (g*d) ?_ ?_
    · cases hd1 with | intro p hp => exact ⟨p, by rw [Nat.one_mul, mul_assoc, ← hp]; exact h1⟩
    · cases hd2 with | intro p hp => exact ⟨p, by rw [Nat.one_mul, mul_assoc, ← hp]; exact h2⟩
  cases h4 with | intro e he =>
  refine ⟨e, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
  rw [Nat.mul_one, ← mul_assoc, ← he, Nat.one_mul]

/-! ### Parity -/

theorem two_mul_ne (a : Nat) : ∀ b, 2*a ≠ 2*b+1 := by
  induction a with
  | zero => exact fun b h => Nat.noConfusion h
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact Nat.noConfusion (Nat.succ.inj h)
    | succ b => exact ih b (Nat.succ.inj (Nat.succ.inj h))

theorem eo (n : Nat) : (∃ k, n = 2*k) ∨ ∃ k, n = 2*k+1 := by
  induction n with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h => cases h with | intro k h => exact .inr ⟨k, congrArg (·+1) h⟩
    | inr h => cases h with | intro k h => exact .inl ⟨k+1, congrArg (·+1) h⟩

/-! ### The descent -/

/-- the sum of two odd squares is not a square -/
theorem odd_sq {a b z : Nat} (h : (2*a+1)*(2*a+1) + (2*b+1)*(2*b+1) = z*z) : False := by
  have e : (2*a+1)*(2*a+1) + (2*b+1)*(2*b+1) = 4*(a*a+a+b*b+b)+2 := by nring
  cases eo z with
  | inl hz =>
    cases hz with | intro c hc =>
    have e2 : (2*c)*(2*c) = 4*(c*c) := by nring
    rw [hc, e, e2] at h
    refine two_mul_ne (c*c) (a*a+a+b*b+b) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) ?_)
    show 2*(2*(c*c)) = 2*(2*(a*a+a+b*b+b)+1)
    have e3 : 2*(2*(c*c)) = 4*(c*c) := by nring
    have e4 : 2*(2*(a*a+a+b*b+b)+1) = 4*(a*a+a+b*b+b)+2 := by nring
    rw [e3, e4]; exact h.symm
  | inr hz =>
    cases hz with | intro c hc =>
    have e2 : (2*c+1)*(2*c+1) = 4*(c*c+c)+1 := by nring
    rw [hc, e, e2] at h
    refine two_mul_ne (2*(a*a+a+b*b+b)+1) (2*(c*c+c)) ?_
    have e3 : 2*(2*(a*a+a+b*b+b)+1) = 4*(a*a+a+b*b+b)+2 := by nring
    have e4 : 2*(2*(c*c+c)) = 4*(c*c+c) := by nring
    rw [e3, e4]; exact h

/-- coprime factors of a square are squares -/
theorem sq_of_mul {a b c : Nat} (ha : 0 < a) (h : a*b = c*c) (hc : Cop a b) :
    ∃ d, a = d*d := by
  cases reduce (b := c) ha with | intro g h1 =>
  cases h1 with | intro a' h1 =>
  cases h1 with | intro c' h1 =>
  cases h1 with | intro hg h1 =>
  cases h1 with | intro h1 h2 =>
  cases h2 with | intro h2 h3 =>
  have h4 : a'*b = g*(c'*c') := by
    refine Nat.eq_of_mul_eq_mul_left hg ?_
    have e1 : g*(a'*b) = (g*a')*b := by nring
    have e2 : g*(g*(c'*c')) = (g*c')*(g*c') := by nring
    rw [e1, e2, ← h1, ← h2]; exact h
  have h5 : a' ∣ g := by
    have h6 : a' ∣ (g*c')*c' := ⟨b, by rw [mul_assoc]; exact h4.symm⟩
    exact euclid h3 (euclid h3 h6)
  have h7 : g ∣ a' := by
    have h8 : Cop g b :=
      fun d hd1 hd2 => hc d (dvd_trans hd1 ⟨a', h1⟩) hd2
    exact euclid h8 ⟨c'*c', h4⟩
  have ha' : 0 < a' := by rw [h1] at ha; exact pos_right ha
  have h9 : a' = g := dvd_antisymm ha' hg h5 h7
  exact ⟨g, by rw [h9] at h1; exact h1⟩

theorem dvd_of_sq {a z : Nat} (ha : 0 < a) (h : a*a ∣ z*z) : a ∣ z := by
  cases reduce (b := z) ha with | intro g h1 =>
  cases h1 with | intro a' h1 =>
  cases h1 with | intro z' h1 =>
  cases h1 with | intro hg h1 =>
  cases h1 with | intro h1 h2 =>
  cases h2 with | intro h2 h3 =>
  cases h with | intro k hk =>
  have h4 : z'*z' = a'*(a'*k) := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg) ?_
    have e1 : (g*g)*(z'*z') = (g*z')*(g*z') := by nring
    have e2 : (g*g)*(a'*(a'*k)) = (g*a')*(g*a')*k := by nring
    rw [e1, e2, ← h1, ← h2]; exact hk
  have h5 : a' = 1 := eq_one (dvd1 h3 (dvd_refl a') ⟨_, h4⟩)
  rw [h5, Nat.mul_one] at h1
  exact ⟨z', by rw [h1]; exact h2⟩

/-- parametrization of primitive Pythagorean triples -/
theorem param {x w z : Nat} (hw : 0 < w) (h : x*x + (2*w)*(2*w) = z*z)
    (hc : Cop x (2*w)) :
    ∃ m n, x + n*n = m*m ∧ w = m*n ∧ z = m*m + n*n ∧ Cop m n := by
  have hxz : x ≤ z := by
    cases Nat.lt_or_ge z x with
    | inr h1 => exact h1
    | inl h1 =>
      have h2 : z*z ≤ x*x := Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h1)
      have h3 : 0 < (2*w)*(2*w) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hw) (Nat.mul_pos (Nat.succ_pos 1) hw)
      rw [← h] at h2
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3) h2) (Nat.lt_irrefl _)
  cases le_dest hxz with | intro t ht =>
  have h1 : (2*w)*(2*w) = 2*(x*t) + t*t := by
    refine add_left_cancel (n := x*x) ?_
    have e : x*x + (2*(x*t) + t*t) = (x+t)*(x+t) := by nring
    rw [h, e, ← ht]
  cases eo t with
  | inr h2 =>
    cases h2 with | intro v hv =>
    have e1 : (2*w)*(2*w) = 2*(2*(w*w)) := by nring
    have e2 : 2*(x*(2*v+1)) + (2*v+1)*(2*v+1) = 2*(x*(2*v+1) + 2*(v*v) + 2*v) + 1 := by nring
    rw [hv, e1, e2] at h1
    exact (two_mul_ne _ _ h1).elim
  | inl h2 =>
    cases h2 with | intro v hv =>
    have h3 : v*(x+v) = w*w := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 3) ?_
      have e1 : 4*(v*(x+v)) = 2*(x*(2*v)) + (2*v)*(2*v) := by nring
      have e2 : 4*(w*w) = (2*w)*(2*w) := by nring
      show 4*(v*(x+v)) = 4*(w*w)
      rw [e1, e2, h1, hv]
    have hp : 0 < v*(x+v) := h3 ▸ Nat.mul_pos hw hw
    have h4 : ∀ d, d ∣ v → d ∣ x+v → d ∣ 1 := fun d hd1 hd2 => by
      have h5 : d ∣ x := by
        rw [Nat.add_comm] at hd2
        exact dvd_add_cancel hd1 hd2
      have h6 : d ∣ (2*w)*(2*w) := by
        have e : (2*w)*(2*w) = (w*w)*4 := by nring
        rw [e, ← h3, mul_assoc]
        exact dvd_trans hd1 ⟨_, rfl⟩
      exact dvd1 hc h5 h6
    cases sq_of_mul (pos_left hp) h3 h4 with | intro n hn =>
    cases sq_of_mul (pos_right hp) ((Nat.mul_comm _ _).trans h3) (Cop.symm h4) with | intro m hm =>
    refine ⟨m, n, ?_, ?_, ?_, ?_⟩
    · rw [← hn]; exact hm
    · refine sq_inj ?_
      have e : (m*n)*(m*n) = (n*n)*(m*m) := by nring
      rw [e, ← hn, ← hm]; exact h3.symm
    · rw [← hn, ← hm, ← ht, hv]; nring
    · refine fun d a b => h4 d ?_ ?_
      · rw [hn]; exact dvd_trans b ⟨_, rfl⟩
      · rw [hm]; exact dvd_trans a ⟨_, rfl⟩

/-- one descent step, from a primitive solution with `x` odd and `y` even -/
theorem step {x w z : Nat} (hx : ∃ a, x = 2*a+1) (hw : 0 < w)
    (h : (x*x)*(x*x) + ((2*w)*(2*w))*((2*w)*(2*w)) = z*z) (hc : Cop x (2*w)) :
    ∃ u v k, 0 < u ∧ 0 < v ∧ k < z ∧ (u*u)*(u*u) + (v*v)*(v*v) = k*k := by
  have e0 : (2*w)*(2*w) = 2*(2*(w*w)) := by nring
  have hc1 : Cop (x*x) (2*(2*(w*w))) := by
    rw [← e0]
    refine fun d h1 h2 => ?_
    have h3 : Cop d x := fun e h3 h4 => dvd1 hc h4 (dvd_trans h3 h2)
    exact dvd1 h3 (dvd_refl d) h1
  rw [e0] at h
  cases param (Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos hw hw)) h hc1 with | intro m h1 =>
  cases h1 with | intro n h1 =>
  cases h1 with | intro h1 h2 =>
  cases h2 with | intro h2 h3 =>
  cases h3 with | intro h3 h4 =>
  -- h1 : x*x + n*n = m*m, h2 : 2*(w*w) = m*n, h3 : z = m*m+n*n
  have hmn : 0 < m*n := h2 ▸ Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos hw hw)
  have hm : 0 < m := pos_left hmn
  have hn : 0 < n := pos_right hmn
  cases eo n with
  | inr h5 =>
    cases h5 with | intro b hb =>
    cases hx with | intro a ha =>
    rw [ha, hb] at h1
    exact (odd_sq h1).elim
  | inl h5 =>
    cases h5 with | intro q hq =>
    have hq0 : 0 < q := by rw [hq] at hn; exact pos_right hn
    have hc2 : Cop x (2*q) := by
      refine fun d hd1 hd2 => ?_
      rw [← hq] at hd2
      have h6 : d ∣ m*m := by
        rw [← h1]
        exact dvd_add (dvd_trans hd1 ⟨_, rfl⟩) (dvd_trans hd2 ⟨_, rfl⟩)
      have h7 : Cop n m := fun e a b => h4 e b a
      exact dvd1 h7 hd2 h6
    rw [hq] at h1
    cases param hq0 h1 hc2 with | intro r h6 =>
    cases h6 with | intro s h6 =>
    cases h6 with | intro _ h6 =>
    cases h6 with | intro h6 h7 =>
    cases h7 with | intro h7 h8 =>
    -- h6 : q = r*s, h7 : m = r*r+s*s
    have h9 : m*q = w*w := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) ?_
      show 2*(m*q) = 2*(w*w)
      have e : 2*(m*q) = m*(2*q) := by nring
      rw [e, ← hq]; exact h2.symm
    have h10 : ∀ d, d ∣ m → d ∣ q → d ∣ 1 := fun d a b =>
      h4 d a (by rw [hq, Nat.mul_comm]; exact dvd_trans b ⟨_, rfl⟩)
    cases sq_of_mul hm h9 h10 with | intro k hk =>
    cases sq_of_mul hq0 ((Nat.mul_comm _ _).trans h9) (Cop.symm h10)
      with | intro l hl =>
    have hrs : 0 < r*s := h6 ▸ hq0
    cases sq_of_mul (pos_left hrs) (h6.symm.trans hl) h8 with | intro u hu =>
    cases sq_of_mul (pos_right hrs) ((Nat.mul_comm _ _).trans (h6.symm.trans hl))
      (Cop.symm h8) with | intro v hv =>
    refine ⟨u, v, k, ?_, ?_, ?_, ?_⟩
    · exact pos_left (b := u) (hu ▸ pos_left hrs)
    · exact pos_left (b := v) (hv ▸ pos_right hrs)
    · have i1 : k ≤ k*k := Nat.le_mul_of_pos_left k (pos_left (b := k) (hk ▸ hm))
      have i2 : m ≤ m*m := Nat.le_mul_of_pos_left m hm
      have i3 : m*m < z := by rw [h3]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hn hn)
      rw [← hk] at i1
      exact Nat.lt_of_le_of_lt (Nat.le_trans i1 i2) i3
    · rw [← hu, ← hv, ← hk]; exact h7.symm

/-- `x^4 + y^4 = z^2` has no positive solution, by infinite descent -/
theorem descent (N : Nat) : ∀ x y z : Nat, z < N → 0 < x → 0 < y →
    (x*x)*(x*x) + (y*y)*(y*y) = z*z → False := by
  induction N with
  | zero => exact fun _ _ z hz => absurd hz (Nat.not_lt_zero z)
  | succ N ih =>
    intro x y z hz hx hy h
    cases reduce (b := y) hx with | intro g h1 =>
    cases h1 with | intro x' h1 =>
    cases h1 with | intro y' h1 =>
    cases h1 with | intro hg h1 =>
    cases h1 with | intro h1 h2 =>
    cases h2 with | intro h2 hc =>
    have hx' : 0 < x' := by rw [h1] at hx; exact pos_right hx
    have hy' : 0 < y' := by rw [h2] at hy; exact pos_right hy
    have hgg : 0 < g*g := Nat.mul_pos hg hg
    have e1 : (g*g)*(g*g)*((x'*x')*(x'*x') + (y'*y')*(y'*y')) = z*z := by
      rw [← h, h1, h2]; nring
    cases dvd_of_sq hgg ⟨_, e1.symm⟩ with | intro z' hz' =>
    have h3 : (x'*x')*(x'*x') + (y'*y')*(y'*y') = z'*z' := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hgg hgg) ?_
      have e2 : (g*g)*(g*g)*(z'*z') = (g*g*z')*(g*g*z') := by nring
      rw [e1, e2, ← hz']
    have hle : z' ≤ z := by rw [hz']; exact Nat.le_mul_of_pos_left z' hgg
    have key : ∀ p q : Nat, 0 < q → (∃ a, p = 2*a+1) → (∃ b, q = 2*b) → Cop p q →
        (p*p)*(p*p) + (q*q)*(q*q) = z'*z' → False := by
      intro p q hq0 hp hq hpq hs
      cases hq with | intro w hw =>
      rw [hw] at hq0 hpq hs
      cases step hp (pos_right hq0) hs hpq with | intro u h4 =>
      cases h4 with | intro v h4 =>
      cases h4 with | intro k h4 =>
      cases h4 with | intro hu h4 =>
      cases h4 with | intro hv h4 =>
      cases h4 with | intro hk h4 =>
      exact ih u v k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk hle) (Nat.le_of_lt_succ hz)) hu hv h4
    cases eo x' with
    | inl hx2 =>
      cases eo y' with
      | inl hy2 =>
        cases hx2 with | intro a ha =>
        cases hy2 with | intro b hb =>
        have h4 : 2 ∣ 1 := hc 2 ⟨a, ha⟩ ⟨b, hb⟩
        exact absurd (eq_one h4) (by decide)
      | inr hy2 =>
        exact key y' x' hx' hy2 hx2 (Cop.symm hc)
          ((Nat.add_comm _ _).trans h3)
    | inr hx2 =>
      cases eo y' with
      | inl hy2 => exact key x' y' hy' hx2 hy2 hc h3
      | inr hy2 =>
        cases hx2 with | intro a ha =>
        cases hy2 with | intro b hb =>
        have o : ∀ c, (2*c+1)*(2*c+1) = 2*(2*(c*c)+2*c)+1 := fun c => by nring
        rw [ha, hb, o a, o b] at h3
        exact odd_sq h3

end F4

theorem fermats_last_theorem_n_4 (a b c : Nat) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : a ^ 4 + b ^ 4 ≠ c ^ 4 := by
  have _ := hc -- positivity of `c` is not actually needed
  intro h
  have e : ∀ n : Nat, n^4 = (n*n)*(n*n) := fun n => by
    show 1*n*n*n*n = (n*n)*(n*n)
    rw [Nat.one_mul, F4.mul_assoc (n*n) n n]
  rw [e a, e b, e c] at h
  exact F4.descent (c*c+1) a b (c*c) (Nat.lt_succ_self _) ha hb h

/-- info: 'fermats_last_theorem_n_4' does not depend on any axioms -/
#guard_msgs in
#print axioms fermats_last_theorem_n_4
