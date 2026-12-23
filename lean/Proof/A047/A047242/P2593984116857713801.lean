import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=6` -/
theorem A047242.P2593984116857713801.correct : A047242.P2593984116857713801.Spec := by
  have harg : ∀ m : ℕ, (((2 * (m + 1) : ℤ) - 2 : ℚ) / 3) = (2 * (m : ℚ)) / 3 := by
    intro m
    push_cast
    ring
  have hform : ∀ m : ℕ, A047242 (m + 1) =
      (m : ℤ) + ⌊(m : ℚ) / 3⌋ + ⌊(2 * (m : ℚ)) / 3⌋ := by
    intro m
    have hm : A047242 (m + 1) = A047242.P3888921886104642664.a m := by
      simp [A047242]
    rw [hm]
    simp only [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply, harg]
  have hval : ∀ m : ℕ, (m : ℤ) + ⌊(m : ℚ) / 3⌋ + ⌊(2 * (m : ℚ)) / 3⌋ =
      if 3 ∣ m then 2 * (m : ℤ) else 2 * (m : ℤ) - 1 := by
    intro m
    obtain ⟨k, r, hr, hrlt⟩ : ∃ k r : ℕ, m = 3 * k + r ∧ r < 3 :=
      ⟨m / 3, m % 3, by omega, by omega⟩
    rw [hr]
    have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr012 with rfl | rfl | rfl
    · simp only [add_zero]
      push_cast
      have hf1 : ⌊((3 * (k : ℚ)) / 3)⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf2 : ⌊((2 * (3 * (k : ℚ))) / 3)⌋ = 2 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf1, hf2, if_pos (by omega)]
      ring
    · push_cast
      have hf1 : ⌊((3 * (k : ℚ) + 1) / 3)⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf2 : ⌊((2 * (3 * (k : ℚ) + 1)) / 3)⌋ = 2 * (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf1, hf2, if_neg (by omega)]
      ring
    · push_cast
      have hf1 : ⌊((3 * (k : ℚ) + 2) / 3)⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf2 : ⌊((2 * (3 * (k : ℚ) + 2)) / 3)⌋ = 2 * (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf1, hf2, if_neg (by omega)]
      ring
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 4
  · interval_cases n
    · have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
      show SequenceMachineLib.rec ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = A047242 (0 + 1)
      rw [h]
      show (0 : ℤ) = _
      rw [hform]
      norm_num
    · have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
      show SequenceMachineLib.rec ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = A047242 (1 + 1)
      rw [h]
      show (1 : ℤ) = _
      rw [hform]
      norm_num
    · have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
      show SequenceMachineLib.rec ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = A047242 (2 + 1)
      rw [h]
      show (3 : ℤ) = _
      rw [hform]
      norm_num
    · have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
      show SequenceMachineLib.rec ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = A047242 (3 + 1)
      rw [h]
      show (6 : ℤ) = _
      rw [hform]
      norm_num
  · push_neg at hn
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)
    have ha : A047242.P2593984116857713801.a n =
        A047242 ((n - 1) + 1) + A047242 ((n - 3) + 1) - A047242 ((n - 4) + 1) := by
      show SequenceMachineLib.rec ([0, 1, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n = _
      rw [hrec]
      dsimp only
      rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
        if_pos (show n - 4 < n by omega)]
      show A047242.P2593984116857713801.a (n - 1) +
        A047242.P2593984116857713801.a (n - 3) -
        A047242.P2593984116857713801.a (n - 4) = _
      rw [ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
    have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    rw [ha, hform (n - 1), hform (n - 3), hform (n - 4), hform n,
      hval (n - 1), hval (n - 3), hval (n - 4), hval n, c1, c3, c4]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have d0 : 3 ∣ n := by omega
      have d1 : ¬ 3 ∣ n - 1 := by omega
      have d3 : 3 ∣ n - 3 := by omega
      have d4 : ¬ 3 ∣ n - 4 := by omega
      rw [if_neg d1, if_pos d3, if_neg d4, if_pos d0]
      ring
    · have d0 : ¬ 3 ∣ n := by omega
      have d1 : 3 ∣ n - 1 := by omega
      have d3 : ¬ 3 ∣ n - 3 := by omega
      have d4 : 3 ∣ n - 4 := by omega
      rw [if_pos d1, if_neg d3, if_pos d4, if_neg d0]
      ring
    · have d0 : ¬ 3 ∣ n := by omega
      have d1 : ¬ 3 ∣ n - 1 := by omega
      have d3 : ¬ 3 ∣ n - 3 := by omega
      have d4 : ¬ 3 ∣ n - 4 := by omega
      rw [if_neg d1, if_neg d3, if_neg d4, if_neg d0]
      ring
