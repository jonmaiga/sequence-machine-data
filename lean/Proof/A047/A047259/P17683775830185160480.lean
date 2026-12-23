import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[round((1/6+n)²)]` -/
theorem A047259.P17683775830185160480.correct : A047259.P17683775830185160480.Spec := by
  have hf_eq : ∀ m : ℕ, P17683775830185160480.f1 m =
      ⌊(((1 : ℚ) / 6 + (m : ℚ)) ^ 2 + 1 / 2)⌋ := by
    intro m
    simp only [P17683775830185160480.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
  have hf_add3 : ∀ m : ℕ, P17683775830185160480.f1 (m + 3) =
      P17683775830185160480.f1 m + (6 * (m : ℤ) + 10) := by
    intro m
    rw [hf_eq (m + 3), hf_eq m]
    have heq : ((1 : ℚ) / 6 + ((m + 3 : ℕ) : ℚ)) ^ 2 + 1 / 2 =
        (((1 : ℚ) / 6 + (m : ℚ)) ^ 2 + 1 / 2) +
          ((6 * (m : ℤ) + 10 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    have h1 := Int.floor_le (((1 : ℚ) / 6 + (m : ℚ)) ^ 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one (((1 : ℚ) / 6 + (m : ℚ)) ^ 2 + 1 / 2)
    constructor <;> push_cast <;> linarith
  have hf0 : P17683775830185160480.f1 0 = 0 := by
    rw [hf_eq 0, Int.floor_eq_iff]
    constructor <;> norm_num
  have hf1 : P17683775830185160480.f1 1 = 1 := by
    rw [hf_eq 1, Int.floor_eq_iff]
    constructor <;> norm_num
  have hf2 : P17683775830185160480.f1 2 = 5 := by
    rw [hf_eq 2, Int.floor_eq_iff]
    constructor <;> norm_num
  have hf3val : P17683775830185160480.f1 3 = 10 := by
    rw [hf_eq 3, Int.floor_eq_iff]
    constructor <;> norm_num
  have hL0 : P17683775830185160480.a 0 = 1 := by
    simp only [P17683775830185160480.a, SequenceMachineLib.memo_apply]
    show P17683775830185160480.f1 1 - P17683775830185160480.f1 0 = 1
    norm_num [hf1, hf0]
  have hL1 : P17683775830185160480.a 1 = 4 := by
    simp only [P17683775830185160480.a, SequenceMachineLib.memo_apply]
    show P17683775830185160480.f1 2 - P17683775830185160480.f1 1 = 4
    norm_num [hf2, hf1]
  have hL2 : P17683775830185160480.a 2 = 5 := by
    simp only [P17683775830185160480.a, SequenceMachineLib.memo_apply]
    show P17683775830185160480.f1 3 - P17683775830185160480.f1 2 = 5
    norm_num [hf3val, hf2]
  have hb0 : P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 0) (by decide)
    simpa [P9768234234403488961.a] using h
  have hb1 : P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 1) (by decide)
    simpa [P9768234234403488961.a] using h
  have hb2 : P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 2) (by decide)
    simpa [P9768234234403488961.a] using h
  have hb_step : ∀ k : ℕ, P9768234234403488961.a (k + 3) =
      P9768234234403488961.a k + 6 := by
    intro k
    have hle : ([1, 4, 5] : List ℕ).length ≤ k + 3 := by
      show 3 ≤ k + 3
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := k + 3) hle
    simp only [P9768234234403488961.a]
    rw [h]
    simp [show k + 3 - 3 = k by omega, show k < k + 3 by omega]
  have hR : ∀ k : ℕ, A047259 (k + 1) = (P9768234234403488961.a k : ℤ) := by
    intro k
    simp [A047259]
  have hLstep : ∀ m : ℕ, P17683775830185160480.a (m + 3) =
      P17683775830185160480.a m + 6 := by
    intro m
    simp only [P17683775830185160480.a, SequenceMachineLib.memo_apply]
    have e1 : m + 3 + 1 = (m + 1) + 3 := by omega
    rw [e1, hf_add3 (m + 1), hf_add3 m]
    push_cast
    ring
  have hmain : ∀ n : ℕ, P17683775830185160480.a n = A047259 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with
        rfl | rfl | rfl | hn
      · simp [hR 0, hb0, hL0]
      · simp [hR 1, hb1, hL1]
      · simp [hR 2, hb2, hL2]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        rw [hLstep k, hR (k + 3), hb_step k]
        have hik := ih k (by omega)
        rw [hR k] at hik
        rw [hik]
        push_cast <;> ring
  intro n
  exact hmain n
