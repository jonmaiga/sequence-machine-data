import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n+1)%(4/gcd(4, n))]+n` -/
theorem A047328.P8415294128399336772.correct : A047328.P8415294128399336772.Spec := by
  intro n
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway (m : ℚ) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf_r0 : ∀ q : ℕ, P8415294128399336772.f1 (4 * q) = 0 := by
    intro q
    have hgcd : Nat.gcd 4 (4 * q) = 4 := by
      rw [Nat.gcd_rec, show (4 * q) % 4 = 0 by omega]
      decide
    simp only [P8415294128399336772.f1, SequenceMachineLib.memo_apply]
    rw [hgcd]
    have e : (4 : ℚ) / (((4 : ℕ) : ℚ)) = ((1 : ℕ) : ℚ) := by norm_num
    rw [e, hround 1]
    show (((4 * q + 1) % 1 : ℕ) : ℤ) = 0
    rw [show (4 * q + 1) % 1 = 0 by omega]
    norm_num
  have hf_r1 : ∀ q : ℕ, P8415294128399336772.f1 (4 * q + 1) = 2 := by
    intro q
    have hgcd : Nat.gcd 4 (4 * q + 1) = 1 := by
      rw [Nat.gcd_rec, show (4 * q + 1) % 4 = 1 by omega]
      decide
    simp only [P8415294128399336772.f1, SequenceMachineLib.memo_apply]
    rw [hgcd]
    have e : (4 : ℚ) / (((1 : ℕ) : ℚ)) = ((4 : ℕ) : ℚ) := by norm_num
    rw [e, hround 4]
    show (((4 * q + 2) % 4 : ℕ) : ℤ) = 2
    rw [show (4 * q + 2) % 4 = 2 by omega]
    norm_num
  have hf_r2 : ∀ q : ℕ, P8415294128399336772.f1 (4 * q + 2) = 1 := by
    intro q
    have hgcd : Nat.gcd 4 (4 * q + 2) = 2 := by
      rw [Nat.gcd_rec, show (4 * q + 2) % 4 = 2 by omega]
      decide
    simp only [P8415294128399336772.f1, SequenceMachineLib.memo_apply]
    rw [hgcd]
    have e : (4 : ℚ) / (((2 : ℕ) : ℚ)) = ((2 : ℕ) : ℚ) := by norm_num
    rw [e, hround 2]
    show (((4 * q + 3) % 2 : ℕ) : ℤ) = 1
    rw [show (4 * q + 3) % 2 = 1 by omega]
    norm_num
  have hf_r3 : ∀ q : ℕ, P8415294128399336772.f1 (4 * q + 3) = 0 := by
    intro q
    have hgcd : Nat.gcd 4 (4 * q + 3) = 1 := by
      rw [Nat.gcd_rec, show (4 * q + 3) % 4 = 3 by omega]
      decide
    simp only [P8415294128399336772.f1, SequenceMachineLib.memo_apply]
    rw [hgcd]
    have e : (4 : ℚ) / (((1 : ℕ) : ℚ)) = ((4 : ℕ) : ℚ) := by norm_num
    rw [e, hround 4]
    show (((4 * q + 4) % 4 : ℕ) : ℤ) = 0
    rw [show (4 * q + 4) % 4 = 0 by omega]
    norm_num
  have hrepr : ∀ k : ℕ, ∃ q r, r < 4 ∧ k = 4 * q + r := by
    intro k
    exact ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hf_period : ∀ k : ℕ, P8415294128399336772.f1 (k + 4) = P8415294128399336772.f1 k := by
    intro k
    obtain ⟨q, r, hr, rfl⟩ := hrepr k
    interval_cases r
    · simp only [Nat.add_zero]
      rw [show 4 * q + 4 = 4 * (q + 1) by ring, hf_r0, hf_r0]
    · rw [show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring, hf_r1, hf_r1]
    · rw [show 4 * q + 2 + 4 = 4 * (q + 1) + 2 by ring, hf_r2, hf_r2]
    · rw [show 4 * q + 3 + 4 = 4 * (q + 1) + 3 by ring, hf_r3, hf_r3]
  have hf_period_sub : ∀ k : ℕ, 4 ≤ k → P8415294128399336772.f1 k = P8415294128399336772.f1 (k - 4) := by
    intro k hk
    have h := hf_period (k - 4)
    rwa [show k - 4 + 4 = k by omega] at h
  have hf_val0 : P8415294128399336772.f1 0 = 0 := by
    have h := hf_r0 0
    simpa using h
  have hf_val1 : P8415294128399336772.f1 1 = 2 := by
    have h := hf_r1 0
    simpa using h
  have hf_val2 : P8415294128399336772.f1 2 = 1 := by
    have h := hf_r2 0
    simpa using h
  have hf_val3 : P8415294128399336772.f1 3 = 0 := by
    have h := hf_r3 0
    simpa using h
  have hf_val4 : P8415294128399336772.f1 4 = 0 := by
    have h := hf_r0 1
    simpa using h
  have ha_eq : ∀ k : ℕ, P8415294128399336772.a k =
      ∑ j ∈ Finset.range (k + 1), P8415294128399336772.f1 j + (k : ℤ) := by
    intro k
    simp only [P8415294128399336772.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ k : ℕ, P8415294128399336772.a (k + 1) =
      P8415294128399336772.a k + P8415294128399336772.f1 (k + 1) + 1 := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
    push_cast
    ring
  have ha_prev : ∀ k : ℕ, 1 ≤ k → P8415294128399336772.a k =
      P8415294128399336772.a (k - 1) + P8415294128399336772.f1 k + 1 := by
    intro k hk
    have h := ha_succ (k - 1)
    rwa [Nat.sub_add_cancel hk] at h
  have ha_val0 : P8415294128399336772.a 0 = 0 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hf_val0]
  have ha_val1 : P8415294128399336772.a 1 = 3 := by
    rw [ha_eq 1]
    norm_num [Finset.sum_range_succ, hf_val0, hf_val1]
  have ha_val2 : P8415294128399336772.a 2 = 5 := by
    rw [ha_eq 2]
    norm_num [Finset.sum_range_succ, hf_val0, hf_val1, hf_val2]
  have ha_val3 : P8415294128399336772.a 3 = 6 := by
    rw [ha_eq 3]
    norm_num [Finset.sum_range_succ, hf_val0, hf_val1, hf_val2, hf_val3]
  have ha_val4 : P8415294128399336772.a 4 = 7 := by
    rw [ha_eq 4]
    norm_num [Finset.sum_range_succ, hf_val0, hf_val1, hf_val2, hf_val3, hf_val4]
  have hb_val0 : A047328.P9193013736749707495.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := 0) (by simp)
    simp only [A047328.P9193013736749707495.a]
    simpa using h
  have hb_val1 : A047328.P9193013736749707495.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := 1) (by simp)
    simp only [A047328.P9193013736749707495.a]
    simpa using h
  have hb_val2 : A047328.P9193013736749707495.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := 2) (by simp)
    simp only [A047328.P9193013736749707495.a]
    simpa using h
  have hb_val3 : A047328.P9193013736749707495.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := 3) (by simp)
    simp only [A047328.P9193013736749707495.a]
    simpa using h
  have hb_val4 : A047328.P9193013736749707495.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := 4) (by simp)
    simp only [A047328.P9193013736749707495.a]
    simpa using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k →
      A047328.P9193013736749707495.a k =
        A047328.P9193013736749707495.a (k - 1) +
          A047328.P9193013736749707495.a (k - 4) -
            A047328.P9193013736749707495.a (k - 5) := by
    intro k hk
    have hlt1 : k - 1 < k := by omega
    have hlt4 : k - 4 < k := by omega
    have hlt5 : k - 5 < k := by omega
    have h := SequenceMachineLib.rec_of_le (seeds := [(0 : ℤ), 3, 5, 6, 7])
      (step := fun n aa => aa (n - 1) + aa (n - 4) - aa (n - 5)) (n := k) (by simpa using hk)
    simp only [A047328.P9193013736749707495.a]
    simpa [hlt1, hlt4, hlt5] using h
  have hb_eq : ∀ k : ℕ, A047328 (k + 1) =
      A047328.P9193013736749707495.a k := by
    intro k
    simp only [A047328, Nat.add_sub_cancel]
  have key : ∀ n : ℕ, P8415294128399336772.a n =
      A047328.P9193013736749707495.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp only [ha_val0, ha_val1, ha_val2, ha_val3, ha_val4,
          hb_val0, hb_val1, hb_val2, hb_val3, hb_val4]
      · have hn5 : 5 ≤ n := by omega
        have step_n := ha_prev n (by omega)
        have step_n4 := ha_prev (n - 4) (by omega)
        have hsub_eq : (n - 4) - 1 = n - 5 := by omega
        rw [hsub_eq] at step_n4
        have hper : P8415294128399336772.f1 n = P8415294128399336772.f1 (n - 4) :=
          hf_period_sub n (by omega)
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        rw [step_n, hb_rec n hn5, ← ih1, ← ih4, ← ih5, step_n4, hper]
        ring
  rw [hb_eq n]
  exact key n
