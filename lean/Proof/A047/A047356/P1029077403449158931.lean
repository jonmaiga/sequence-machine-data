import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs((2*n+n-1)%6)]` -/
theorem A047356.P1029077403449158931.correct : A047356.P1029077403449158931.Spec := by
  intro n
  have hf_odd : ∀ k : ℕ, P1029077403449158931.f1 (2 * k + 1) = 2 := by
    intro k
    have hmod : (6 * k + 2) % 6 = 2 := by omega
    have h6 : (6 : ℤ) = ((6 : ℕ) : ℤ) := by norm_num
    simp only [P1029077403449158931.f1, SequenceMachineLib.memo_apply]
    have harg : (2 * (((2 * k + 1 : ℕ) : ℤ)) + ((((2 * k + 1 : ℕ) : ℤ)) - 1))
        = ((6 * k + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [harg, h6, ← Int.ofNat_tmod, hmod]
    norm_num
  have hf_even : ∀ k : ℕ, P1029077403449158931.f1 (2 * k + 2) = 5 := by
    intro k
    have hmod : (6 * k + 5) % 6 = 5 := by omega
    have h6 : (6 : ℤ) = ((6 : ℕ) : ℤ) := by norm_num
    simp only [P1029077403449158931.f1, SequenceMachineLib.memo_apply]
    have harg : (2 * (((2 * k + 2 : ℕ) : ℤ)) + ((((2 * k + 2 : ℕ) : ℤ)) - 1))
        = ((6 * k + 5 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [harg, h6, ← Int.ofNat_tmod, hmod]
    norm_num
  have hf0 : P1029077403449158931.f1 0 = 1 := by
    simp only [P1029077403449158931.f1, SequenceMachineLib.memo_apply]
    decide
  have ha_succ : ∀ n : ℕ, P1029077403449158931.a (n + 1)
      = P1029077403449158931.a n + P1029077403449158931.f1 (n + 1) := by
    intro n
    simp only [P1029077403449158931.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hb0 : P11937709800670156664.a 0 = 1 := by
    have hlt0 : (0 : ℕ) < [(1 : ℤ)].length := by
      show 0 < 1
      omega
    simp only [P11937709800670156664.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt0]
    simp
  have hb_succ : ∀ n : ℕ, P11937709800670156664.a (n + 1)
      = 7 * ((n : ℤ) + 2) - P11937709800670156664.a n - 10 := by
    intro n
    have hle : [(1 : ℤ)].length ≤ n + 1 := by
      show 1 ≤ n + 1
      omega
    have hlt : n < n + 1 := by omega
    simp only [P11937709800670156664.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp only [Nat.add_sub_cancel]
    rw [if_pos hlt]
    push_cast
    ring
  have ha0 : P1029077403449158931.a 0 = 1 := by
    simp [P1029077403449158931.a, hf0]
  have hf1val : P1029077403449158931.f1 1 = 2 := hf_odd 0
  have ha1 : P1029077403449158931.a 1 = 3 := by
    have h : P1029077403449158931.a 1
        = P1029077403449158931.a 0 + P1029077403449158931.f1 1 := ha_succ 0
    rw [ha0, hf1val] at h
    linarith [h]
  have hb1 : P11937709800670156664.a 1 = 3 := by
    have h : P11937709800670156664.a 1
        = 7 * ((0 : ℤ) + 2) - P11937709800670156664.a 0 - 10 := hb_succ 0
    rw [hb0] at h
    linarith [h]
  have hpair : ∀ k : ℕ,
      P1029077403449158931.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P1029077403449158931.a (2 * k + 1) = 7 * (k : ℤ) + 3 ∧
      P11937709800670156664.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using ha0
      · simpa using ha1
      · simpa using hb0
      · simpa using hb1
    | succ k ih =>
      obtain ⟨iha0, iha1, ihb0, ihb1⟩ := ih
      have ha_even' : P1029077403449158931.a (2 * k + 2) = 7 * (k : ℤ) + 8 := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, ha_succ,
          show 2 * k + 1 + 1 = 2 * k + 2 by ring, hf_even, iha1]
        ring
      have hb_even' : P11937709800670156664.a (2 * k + 2) = 7 * (k : ℤ) + 8 := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, hb_succ, ihb1]
        push_cast
        ring
      have ha_odd' : P1029077403449158931.a (2 * k + 3) = 7 * (k : ℤ) + 10 := by
        have hf := hf_odd (k + 1)
        rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring] at hf
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, ha_succ, ha_even', hf]
        ring
      have hb_odd' : P11937709800670156664.a (2 * k + 3) = 7 * (k : ℤ) + 10 := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, hb_succ, hb_even']
        push_cast
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 2 * (k + 1) = 2 * k + 2 by ring, ha_even']
        push_cast
        ring
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, ha_odd']
        push_cast
        ring
      · rw [show 2 * (k + 1) = 2 * k + 2 by ring, hb_even']
        push_cast
        ring
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, hb_odd']
        push_cast
        ring
  show P1029077403449158931.a n = P11937709800670156664.a n
  have hlt2 : n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hcases with hm | hm
  · have hk : n = 2 * (n / 2) := by omega
    have h := hpair (n / 2)
    rw [hk, h.1, h.2.2.1]
  · have hk : n = 2 * (n / 2) + 1 := by omega
    have h := hpair (n / 2)
    rw [hk, h.2.1, h.2.2.2]
