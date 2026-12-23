import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[(n+1)/((2*n+1)%7)!]` -/
theorem A047346.P5669268180630416510.correct : A047346.P5669268180630416510.Spec := by
  have hf_eq : ∀ j, P5669268180630416510.f1 j =
        ((j : ℚ) + 1) / (Nat.factorial ((2 * j + 1) % 7) : ℚ) := by
    intro j
    simp only [P5669268180630416510.f1, SequenceMachineLib.memo_apply]
  have hf03 : ∀ j, j % 7 = 0 ∨ j % 7 = 3 →
      P5669268180630416510.f1 j = (j : ℚ) + 1 := by
    intro j hj
    rcases hj with hj | hj
    · have hk : (2 * j + 1) % 7 = 1 := by omega
      rw [hf_eq, hk]
      simp
    · have hk : (2 * j + 1) % 7 = 0 := by omega
      rw [hf_eq, hk]
      simp
  have hf_val : ∀ (j k C : ℕ), (2 * j + 1) % 7 = k → Nat.factorial k = C →
      P5669268180630416510.f1 j = ((j : ℚ) + 1) / (C : ℚ) := by
    intro j k C hk hC
    rw [hf_eq, hk, hC]
  have hf1_le : ∀ j, P5669268180630416510.f1 j ≤ (j : ℚ) + 1 := by
    intro j
    rw [hf_eq]
    have hfact1_nat : 1 ≤ Nat.factorial ((2 * j + 1) % 7) :=
      Nat.factorial_pos _
    have hfact1 : (1 : ℚ) ≤ (Nat.factorial ((2 * j + 1) % 7) : ℚ) := by
      exact_mod_cast hfact1_nat
    have hfactpos : (0 : ℚ) < (Nat.factorial ((2 * j + 1) % 7) : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    have hnonneg : (0 : ℚ) ≤ (j : ℚ) + 1 := by positivity
    rw [div_le_iff₀ hfactpos]
    exact le_mul_of_one_le_right hnonneg hfact1
  have hrec_iff : ∀ j, (∀ l < j, P5669268180630416510.f1 l < P5669268180630416510.f1 j) ↔
      j % 7 = 0 ∨ j % 7 = 3 := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      have hr : j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt := Nat.mod_lt j (show (0 : ℕ) < 7 by norm_num)
        omega
      rcases hr with hj | hj | hj | hj | hj
      · have hl := hrec (j - 1) (by omega)
        have hfl := hf03 (j - 1) (Or.inl (by omega))
        have hfj := hf_val j 3 6 (by omega) (by decide)
        rw [hfl, hfj] at hl
        have hnat : j + 1 ≤ 6 * ((j - 1) + 1) := by omega
        have hQ : (j : ℚ) + 1 ≤ (6 : ℚ) * (((j - 1 : ℕ) : ℚ) + 1) := by
          exact_mod_cast hnat
        push_cast at hl hQ
        linarith
      · have hl := hrec (j - 2) (by omega)
        have hfl := hf03 (j - 2) (Or.inl (by omega))
        have hfj := hf_val j 5 120 (by omega) (by decide)
        rw [hfl, hfj] at hl
        have hnat : j + 1 ≤ 120 * ((j - 2) + 1) := by omega
        have hQ : (j : ℚ) + 1 ≤ (120 : ℚ) * (((j - 2 : ℕ) : ℚ) + 1) := by
          exact_mod_cast hnat
        push_cast at hl hQ
        linarith
      · have hl := hrec (j - 1) (by omega)
        have hfl := hf03 (j - 1) (Or.inr (by omega))
        have hfj := hf_val j 2 2 (by omega) (by decide)
        rw [hfl, hfj] at hl
        have hnat : j + 1 ≤ 2 * ((j - 1) + 1) := by omega
        have hQ : (j : ℚ) + 1 ≤ (2 : ℚ) * (((j - 1 : ℕ) : ℚ) + 1) := by
          exact_mod_cast hnat
        push_cast at hl hQ
        linarith
      · have hl := hrec (j - 2) (by omega)
        have hfl := hf03 (j - 2) (Or.inr (by omega))
        have hfj := hf_val j 4 24 (by omega) (by decide)
        rw [hfl, hfj] at hl
        have hnat : j + 1 ≤ 24 * ((j - 2) + 1) := by omega
        have hQ : (j : ℚ) + 1 ≤ (24 : ℚ) * (((j - 2 : ℕ) : ℚ) + 1) := by
          exact_mod_cast hnat
        push_cast at hl hQ
        linarith
      · have hl := hrec (j - 3) (by omega)
        have hfl := hf03 (j - 3) (Or.inr (by omega))
        have hfj := hf_val j 6 720 (by omega) (by decide)
        rw [hfl, hfj] at hl
        have hnat : j + 1 ≤ 720 * ((j - 3) + 1) := by omega
        have hQ : (j : ℚ) + 1 ≤ (720 : ℚ) * (((j - 3 : ℕ) : ℚ) + 1) := by
          exact_mod_cast hnat
        push_cast at hl hQ
        linarith
    · intro hj l hl
      rw [hf03 j hj]
      have hle := hf1_le l
      have hlQ : (l : ℚ) + 1 ≤ (j : ℚ) := by
        exact_mod_cast (show l + 1 ≤ j by omega)
      linarith
  have hcount_formula : ∀ m, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3) m =
      2 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 ≤ 3 then 1 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmodsucc : (m + 1) % 7 = (m % 7 + 1) % 7 := by omega
      have hdivsucc : (m + 1) / 7 = m / 7 + (m % 7 + 1) / 7 := by omega
      have hr : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨
          m % 7 = 5 ∨ m % 7 = 6 := by
        have hlt := Nat.mod_lt m (show (0 : ℕ) < 7 by norm_num)
        omega
      rcases hr with hj | hj | hj | hj | hj | hj | hj <;>
        simp [Nat.count_succ, ih, hj, hmodsucc, hdivsucc] <;> omega
  have hcount7 : ∀ t, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t) = 2 * t := by
    intro t
    rw [hcount_formula]
    have h1 : (7 * t) / 7 = t := by omega
    have h2 : (7 * t) % 7 = 0 := by omega
    rw [h1, h2]
    simp
  have hcount7p3 : ∀ t, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t + 3) = 2 * t + 1 := by
    intro t
    rw [hcount_formula]
    have h1 : (7 * t + 3) / 7 = t := by omega
    have h2 : (7 * t + 3) % 7 = 3 := by omega
    rw [h1, h2]
    simp
  have hinf : {j | j % 7 = 0 ∨ j % 7 = 3}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hmem : 7 * (B + 1) ∈ {j | j % 7 = 0 ∨ j % 7 = 3} :=
      Or.inl (by omega)
    have hle : 7 * (B + 1) ≤ B := hB hmem
    omega
  have hnth_even : ∀ t, Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3) (2 * t) = 7 * t := by
    intro t
    have hp : (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t) := Or.inl (by omega)
    have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3)
        (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t)) = 7 * t := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount7 t] at h1
    exact h1
  have hnth_odd : ∀ t, Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3) (2 * t + 1) = 7 * t + 3 := by
    intro t
    have hp : (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t + 3) := Or.inr (by omega)
    have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3)
        (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3) (7 * t + 3)) = 7 * t + 3 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount7p3 t] at h1
    exact h1
  have hfun : (fun j => ∀ l < j, P5669268180630416510.f1 l < P5669268180630416510.f1 j) =
      (fun j => j % 7 = 0 ∨ j % 7 = 3) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
    simp only [P5669268180630416510.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun, hnth_even]
    rw [hf03 (7 * t) (Or.inl (by omega))]
    simp only [A047346, A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [show 2 * t + 1 - 1 = 2 * t by omega]
    have htQ : (0 : ℚ) ≤ (t : ℚ) := by positivity
    have hcast : ((7 * t : ℕ) : ℚ) + 1 = (((7 * t + 1 : ℕ) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hcast]
    symm
    rw [Int.cast_inj, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    simp only [P5669268180630416510.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun, hnth_odd]
    rw [hf03 (7 * t + 3) (Or.inr (by omega))]
    simp only [A047346, A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply]
    rw [show 2 * t + 1 + 1 - 1 = 2 * t + 1 by omega]
    have htQ : (0 : ℚ) ≤ (t : ℚ) := by positivity
    have hcast : ((7 * t + 3 : ℕ) : ℚ) + 1 = (((7 * t + 4 : ℕ) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hcast]
    symm
    rw [Int.cast_inj, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
