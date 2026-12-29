def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Transitivity of divisibility, reproved to avoid `propext`. -/
theorem ip_dvd_trans : ∀ {a b c : Nat}, a ∣ b → b ∣ c → a ∣ c
  | a, _, _, ⟨x, rfl⟩, ⟨y, rfl⟩ => ⟨x * y, by
    induction y with
    | zero => rfl
    | succ y ih => exact (congrArg (· + a * x) ih).trans (Nat.mul_add a (x * y) x).symm⟩

/-- Search below `k` for the least number satisfying a decidable predicate. -/
theorem ip_search {P : Nat → Prop} (em : ∀ i, P i ∨ ¬ P i) : ∀ k : Nat,
    (∃ i, P i ∧ ∀ j, j < i → ¬ P j) ∨ ∀ i, i < k → ¬ P i
  | 0 => .inr fun i hi => absurd hi (Nat.not_lt_zero i)
  | k + 1 =>
    match ip_search em k, em k with
    | .inl h, _ => .inl h
    | .inr h, .inl hk => .inl ⟨k, hk, h⟩
    | .inr h, .inr hk => .inr fun i hi =>
      match Nat.lt_add_one_iff_lt_or_eq.1 hi with
      | .inl hlt => h i hlt
      | .inr heq => heq ▸ hk

/-- Divisibility by `d + 1` is decidable. -/
theorem ip_dvd_em (d m : Nat) : d + 1 ∣ m ∨ ¬ d + 1 ∣ m :=
  match ip_search (P := fun q => m = (d + 1) * q) (fun _ => Decidable.em _) (m + 1) with
  | .inl ⟨q, hq, _⟩ => .inl ⟨q, hq⟩
  | .inr h => .inr fun ⟨q, hq⟩ =>
    h q (Nat.lt_succ_of_le (hq ▸ Nat.le_mul_of_pos_left q (Nat.succ_pos d))) hq

/-- Every number of the form `m + 2` has a prime divisor. -/
theorem ip_prime_dvd (m : Nat) : ∃ p, IsPrime p ∧ p ∣ m + 2 :=
  match ip_search (fun i => ip_dvd_em (i + 1) (m + 2)) (m + 1) with
  | .inr h => absurd ⟨1, (Nat.mul_one _).symm⟩ (h m (Nat.lt_succ_self m))
  | .inl ⟨i, hi, hmin⟩ => ⟨i + 2, ⟨Nat.le_add_left 2 i, fun
    | 0, hd => absurd (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)) (Nat.lt_irrefl 0)
    | 1, _ => .inl rfl
    | d + 2, hd => .inr (Nat.le_antisymm
        (Nat.le_of_not_lt fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) h hd)
        (Nat.add_le_add_right (Nat.le_of_not_lt fun h => hmin d h (ip_dvd_trans hd hi)) 2))⟩, hi⟩

/-- Some positive number is divisible by each of `1, …, n` (namely `n!`). -/
theorem ip_fact : ∀ n : Nat, ∃ F, ∀ k, 0 < k → k ≤ n → k ∣ F + 1
  | 0 => ⟨0, fun _ h0 hk => absurd h0 (Nat.not_lt_of_le hk)⟩
  | n + 1 =>
    let ⟨F, h⟩ := ip_fact n
    ⟨(F + 1) * n + F, fun k h0 hk =>
      match Nat.le_or_eq_of_le_succ hk with
      | .inl hle => ip_dvd_trans (h k h0 hle) ⟨n + 1, rfl⟩
      | .inr heq => heq ▸ Nat.dvd_mul_left (n + 1) (F + 1)⟩

/-- A number that is at least 2 cannot divide both `F` and `F + 1`. -/
theorem ip_not_dvd_succ {p : Nat} (hp : 2 ≤ p) : ∀ {F : Nat}, p ∣ F → ¬ p ∣ F + 1
  | _, ⟨a, rfl⟩, ⟨b, hb⟩ =>
    match Nat.lt_or_ge a b with
    | .inl h => Nat.not_succ_le_self _
        (Nat.le_trans (Nat.add_le_add_left hp _) (hb ▸ Nat.mul_le_mul_left p h))
    | .inr h => Nat.not_succ_le_self _ (hb ▸ Nat.mul_le_mul_left p h)

theorem euclids_theorem (n : Nat) :
    ∃ p : Nat, n ≤ p ∧ IsPrime p := by
  obtain ⟨F, hF⟩ := ip_fact n
  obtain ⟨p, hp, hpd⟩ := ip_prime_dvd F
  exact ⟨p, Nat.le_of_not_lt fun h =>
    ip_not_dvd_succ hp.1 (hF p (Nat.zero_lt_of_lt hp.1) (Nat.le_of_lt h)) hpd, hp⟩

/-- info: 'euclids_theorem' does not depend on any axioms -/
#guard_msgs in
#print axioms euclids_theorem
