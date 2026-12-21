/-
Checked using live.lean-lang.org
Nightly Testing (2026-12-21 without mathlib)

Lean version: 4.39.0-nightly-2026-12-21
Lean git hash: e298474de5c646b6a527cd76f5c1588b7d55ae66
-/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Associativity of multiplication, reproved to avoid `propext`. -/
theorem ip_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * b * c + a * b = a * (b * c + b)
    rw [ih]
    exact (Nat.left_distrib a (b * c) b).symm

/-- Transitivity of divisibility. -/
theorem ip_dvd_trans {a b c : Nat} (h₁ : a ∣ b) (h₂ : b ∣ c) : a ∣ c :=
  match h₁, h₂ with
  | ⟨x, hx⟩, ⟨y, hy⟩ => ⟨x * y, by rw [hy, hx]; exact ip_mul_assoc a x y⟩

/-- A divisor of a positive number is at most that number. -/
theorem ip_le_of_dvd {d m : Nat} (hm : 0 < m) (h : d ∣ m) : d ≤ m :=
  match h with
  | ⟨0, hq⟩ => absurd (hq ▸ hm : 0 < d * 0) (Nat.lt_irrefl 0)
  | ⟨q + 1, hq⟩ => by
    rw [hq]
    exact Nat.le_add_left d (d * q)

/-- Bounded search for a quotient. -/
theorem ip_search (d m : Nat) : ∀ k : Nat,
    (∃ q, m = d * q) ∨ (∀ q, q < k → m ≠ d * q)
  | 0 => Or.inr fun q hq => absurd hq (Nat.not_lt_zero q)
  | k + 1 =>
    match ip_search d m k with
    | Or.inl h => Or.inl h
    | Or.inr h =>
      match Nat.decEq m (d * k) with
      | isTrue e => Or.inl ⟨k, e⟩
      | isFalse ne => Or.inr fun q hq =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with
        | Or.inl hlt => h q hlt
        | Or.inr heq => fun e => ne (heq ▸ e)

/-- Divisibility by a positive number is decidable. -/
theorem ip_dvd_em (d m : Nat) (hd : 0 < d) : d ∣ m ∨ ¬ d ∣ m :=
  match ip_search d m (m + 1) with
  | Or.inl ⟨q, hq⟩ => Or.inl ⟨q, hq⟩
  | Or.inr h => Or.inr fun ⟨q, hq⟩ => by
    have h1 : 1 * q ≤ d * q := Nat.mul_le_mul_right q hd
    rw [Nat.one_mul, ← hq] at h1
    exact h q (Nat.lt_succ_of_le h1) hq

/-- Search below `k` for the least divisor of `m` that is at least 2. -/
theorem ip_least (m : Nat) : ∀ k : Nat,
    (∃ d, 2 ≤ d ∧ d ∣ m ∧ ∀ e, 2 ≤ e → e ∣ m → d ≤ e) ∨
    (∀ d, 2 ≤ d → d < k → ¬ d ∣ m)
  | 0 => Or.inr fun d _ hd => absurd hd (Nat.not_lt_zero d)
  | k + 1 =>
    match ip_least m k with
    | Or.inl h => Or.inl h
    | Or.inr h =>
      have step (hn : 2 ≤ k → ¬ k ∣ m) : ∀ d, 2 ≤ d → d < k + 1 → ¬ d ∣ m :=
        fun d h2 hd =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
          | Or.inl hlt => h d h2 hlt
          | Or.inr heq => fun hdm => hn (heq ▸ h2) (heq ▸ hdm)
      match Nat.lt_or_ge k 2 with
      | Or.inl hk => Or.inr (step fun h2 => absurd hk (Nat.not_lt_of_le h2))
      | Or.inr hk =>
        match ip_dvd_em k m (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk) with
        | Or.inr hn => Or.inr (step fun _ => hn)
        | Or.inl hy => Or.inl ⟨k, hk, hy, fun e he hem =>
          match Nat.lt_or_ge e k with
          | Or.inl hlt => absurd hem (h e he hlt)
          | Or.inr hge => hge⟩

/-- Every number that is at least 2 has a prime divisor. -/
theorem ip_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m :=
  match ip_least m (m + 1) with
  | Or.inr h => absurd ⟨1, (Nat.mul_one m).symm⟩ (h m hm (Nat.lt_succ_self m))
  | Or.inl ⟨p, h2, hpm, hmin⟩ =>
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
    ⟨p, ⟨h2, fun d hd =>
      match d, hd with
      | 0, ⟨q, hq⟩ => by
        rw [Nat.zero_mul] at hq
        exact absurd (hq ▸ hp0) (Nat.lt_irrefl 0)
      | 1, _ => Or.inl rfl
      | d + 2, hd => Or.inr (Nat.le_antisymm (ip_le_of_dvd hp0 hd)
          (hmin (d + 2) (Nat.le_add_left 2 d) (ip_dvd_trans hd hpm)))⟩, hpm⟩

/-- Some positive number is divisible by each of `1, …, n` (namely `n!`). -/
theorem ip_fact : ∀ n : Nat, ∃ F, 0 < F ∧ ∀ k, 0 < k → k ≤ n → k ∣ F
  | 0 => ⟨1, Nat.zero_lt_succ 0, fun _ h0 hk =>
      absurd (Nat.lt_of_lt_of_le h0 hk) (Nat.lt_irrefl 0)⟩
  | n + 1 =>
    match ip_fact n with
    | ⟨F, hF, h⟩ => ⟨F * (n + 1), Nat.mul_pos hF (Nat.zero_lt_succ n), fun k h0 hk =>
      match Nat.lt_or_eq_of_le hk with
      | Or.inl hlt => ip_dvd_trans (h k h0 (Nat.le_of_lt_succ hlt)) ⟨n + 1, rfl⟩
      | Or.inr heq => ⟨F, by rw [heq]; exact Nat.mul_comm F (n + 1)⟩⟩

/-- A number that is at least 2 cannot divide both `F` and `F + 1`. -/
theorem ip_not_dvd_succ {p F : Nat} (hp : 2 ≤ p) (h₁ : p ∣ F) (h₂ : p ∣ F + 1) : False :=
  match h₁, h₂ with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    match Nat.lt_or_ge a b with
    | Or.inl hab => by
      have h : p * a + p ≤ p * b := Nat.mul_le_mul_left p hab
      rw [← ha, ← hb] at h
      exact Nat.lt_irrefl (F + 1) (Nat.le_trans (Nat.add_le_add_left hp F) h)
    | Or.inr hba => by
      have h : p * b ≤ p * a := Nat.mul_le_mul_left p hba
      rw [← ha, ← hb] at h
      exact Nat.lt_irrefl F h

theorem exists_infinite_primes (n : Nat) :
    ∃ p : Nat, n ≤ p ∧ IsPrime p := by
  obtain ⟨F, hF, hdiv⟩ := ip_fact n
  obtain ⟨p, hp, hpd⟩ := ip_prime_dvd (F + 1) (Nat.succ_le_succ hF)
  refine ⟨p, ?_, hp⟩
  cases Nat.lt_or_ge p n with
  | inr h => exact h
  | inl h =>
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
    exact (ip_not_dvd_succ hp.1 (hdiv p hp0 (Nat.le_of_lt h)) hpd).elim

/-- info: 'exists_infinite_primes' does not depend on any axioms -/
#guard_msgs in
#print axioms exists_infinite_primes
