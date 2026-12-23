import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[xor(1, 3*n)+3]` -/
theorem A047246.P5753563708015739604.correct : A047246.P5753563708015739604.Spec := by
  intro n
  classical
  have hf_even : ∀ m : ℕ, P5753563708015739604.f1 (2 * m) = 6 * m + 4 := by
    intro m
    simp only [P5753563708015739604.f1, SequenceMachineLib.memo_apply]
    have hev : Even (3 * (2 * m)) := ⟨3 * m, by ring⟩
    first
    | omega
    | (rw [Nat.xor_comm, Nat.xor_one_of_even hev]; omega)
    | (rw [Nat.one_xor_of_even hev]; omega)
    | (show ((1 : ℕ) ^^^ (3 * (2 * m))) + 3 = 6 * m + 4
       rw [Nat.xor_comm, Nat.xor_one_of_even hev]; omega)
  have hf_odd : ∀ m : ℕ, P5753563708015739604.f1 (2 * m + 1) = 6 * m + 5 := by
    intro m
    simp only [P5753563708015739604.f1, SequenceMachineLib.memo_apply]
    have hodd : Odd (3 * (2 * m + 1)) := ⟨3 * m + 1, by ring⟩
    first
    | omega
    | (rw [Nat.xor_comm, Nat.xor_one_of_odd hodd]; omega)
    | (rw [Nat.one_xor_of_odd hodd]; omega)
    | (show ((1 : ℕ) ^^^ (3 * (2 * m + 1))) + 3 = 6 * m + 5
       rw [Nat.xor_comm, Nat.xor_one_of_odd hodd]; omega)
  have hf_cases : ∀ j : ℕ, (∃ m, P5753563708015739604.f1 j = 6 * m + 4) ∨ (∃ m, P5753563708015739604.f1 j = 6 * m + 5) := by
    intro j
    rcases (show j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 by omega) with h | h
    · left
      refine ⟨j / 2, ?_⟩
      have he := hf_even (j / 2)
      rw [← h] at he
      exact he
    · right
      refine ⟨j / 2, ?_⟩
      have ho := hf_odd (j / 2)
      rw [← h] at ho
      exact ho
  have hp_iff : ∀ x : ℕ, (∀ j, P5753563708015739604.f1 j ≠ x) ↔ x % 6 < 4 := by
    intro x
    constructor
    · intro h
      by_contra hlt
      have hmod : x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hmod with hx | hx
      · apply h (2 * (x / 6))
        rw [hf_even]
        omega
      · apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        omega
    · intro hx j hj
      rcases hf_cases j with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm] at hj
        omega
      · rw [hm] at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P5753563708015739604.f1 j ≠ x) m = (m / 6) * 4 + min (m % 6) 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 < 4
      · have hpm : ∀ j, P5753563708015739604.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P5753563708015739604.f1 j ≠ m := fun hp => hm ((hp_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hpC : ∀ j, P5753563708015739604.f1 j ≠ n + 2 * (n / 4) := (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P5753563708015739604.f1 j ≠ x) (n + 2 * (n / 4)) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P5753563708015739604.f1 j ≠ x) n = n + 2 * (n / 4) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P5753563708015739604.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P5753563708015739604.a k = Nat.nth (fun x => ∀ j, P5753563708015739604.f1 j ≠ x) k := by
    intro k
    simp only [P5753563708015739604.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hb_aux : ∀ k n : ℕ, n ≤ k → A047246.P8842605921146798613.a n = n + 2 * (n / 4) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      have hb_eq : ∀ x : ℕ, A047246.P8842605921146798613.a x = SequenceMachineLib.rec [0, 1, 2, 3] (fun n a => a (n - 4) + 6) x := fun x => rfl
      have hseed := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n a => a (n - 4) + 6) (show 0 < [0, 1, 2, 3].length by decide)
      have hkey : A047246.P8842605921146798613.a 0 = [0, 1, 2, 3][0] := (hb_eq 0).trans hseed
      simp [hkey]
    | succ k IHk =>
      intro n hn
      have hb_eq : ∀ x : ℕ, A047246.P8842605921146798613.a x = SequenceMachineLib.rec [0, 1, 2, 3] (fun n a => a (n - 4) + 6) x := fun x => rfl
      by_cases hn4 : n < 4
      · have hseed := SequenceMachineLib.rec_of_lt [0, 1, 2, 3] (fun n a => a (n - 4) + 6) (show n < [0, 1, 2, 3].length by simpa using hn4)
        have hkey : A047246.P8842605921146798613.a n = [0, 1, 2, 3][n] := (hb_eq n).trans hseed
        interval_cases n <;> simp [hkey]
      · have hn4' : 4 ≤ n := by omega
        have hle : [0, 1, 2, 3].length ≤ n := by simpa using hn4'
        have hrec := SequenceMachineLib.rec_of_le [0, 1, 2, 3] (fun n a => a (n - 4) + 6) hle
        dsimp only at hrec
        rw [if_pos (show n - 4 < n by omega)] at hrec
        have hrec' : A047246.P8842605921146798613.a n = A047246.P8842605921146798613.a (n - 4) + 6 := by
          rw [hb_eq n, hrec, ← hb_eq (n - 4)]
        have hIH := IHk (n - 4) (by omega)
        omega
  have hb_n : A047246.P8842605921146798613.a n = n + 2 * (n / 4) := hb_aux n n (Nat.le_refl n)
  have hA : A047246 (n + 1) = ((A047246.P8842605921146798613.a n : ℕ) : ℤ) := rfl
  rw [ha_eq n, hnth, hA, hb_n]
