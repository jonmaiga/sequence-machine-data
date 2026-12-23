import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(2*n-xor(1, n+2)/4)` -/
theorem A047371.P17796910383518075592.correct : A047371.P17796910383518075592.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, P17796910383518075592.a (4 * k) = 7 * (k : ℤ) := by
    intro k
    have hx : Nat.xor 1 (4 * k + 2) = 4 * k + 3 := by
      have h0 : Nat.xor (4 * k + 2) 1 = (4 * k + 2) + 1 :=
        Nat.xor_one_of_even ⟨2 * k + 1, by ring⟩
      have h : Nat.xor (4 * k + 2) 1 = 4 * k + 3 := by omega
      simpa [Nat.xor_comm] using h
    simp only [P17796910383518075592.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf1 : ∀ k : ℕ, P17796910383518075592.a (4 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    have hx : Nat.xor 1 (4 * k + 1 + 2) = 4 * k + 2 := by
      have h0 : Nat.xor (4 * k + 1 + 2) 1 = (4 * k + 1 + 2) - 1 :=
        Nat.xor_one_of_odd ⟨2 * k + 1, by ring⟩
      have h : Nat.xor (4 * k + 1 + 2) 1 = 4 * k + 2 := by omega
      simpa [Nat.xor_comm] using h
    simp only [P17796910383518075592.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf2 : ∀ k : ℕ, P17796910383518075592.a (4 * k + 2) = 7 * (k : ℤ) + 3 := by
    intro k
    have hx : Nat.xor 1 (4 * k + 2 + 2) = 4 * k + 5 := by
      have h0 : Nat.xor (4 * k + 2 + 2) 1 = (4 * k + 2 + 2) + 1 :=
        Nat.xor_one_of_even ⟨2 * k + 2, by ring⟩
      have h : Nat.xor (4 * k + 2 + 2) 1 = 4 * k + 5 := by omega
      simpa [Nat.xor_comm] using h
    simp only [P17796910383518075592.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf3 : ∀ k : ℕ, P17796910383518075592.a (4 * k + 3) = 7 * (k : ℤ) + 5 := by
    intro k
    have hx : Nat.xor 1 (4 * k + 3 + 2) = 4 * k + 4 := by
      have h0 : Nat.xor (4 * k + 3 + 2) 1 = (4 * k + 3 + 2) - 1 :=
        Nat.xor_one_of_odd ⟨2 * k + 2, by ring⟩
      have h : Nat.xor (4 * k + 3 + 2) 1 = 4 * k + 4 := by omega
      simpa [Nat.xor_comm] using h
    simp only [P17796910383518075592.a, SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have key : ∀ n, P17796910383518075592.a n = A047371.P266571998249854504.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · have hb0 : A047371.P266571998249854504.a 0 = 0 := by
          simpa [A047371.P266571998249854504.a] using
            SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
        have hb1 : A047371.P266571998249854504.a 1 = 2 := by
          simpa [A047371.P266571998249854504.a] using
            SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
        have hb2 : A047371.P266571998249854504.a 2 = 3 := by
          simpa [A047371.P266571998249854504.a] using
            SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
        have hb3 : A047371.P266571998249854504.a 3 = 5 := by
          simpa [A047371.P266571998249854504.a] using
            SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
        have hb4 : A047371.P266571998249854504.a 4 = 7 := by
          simpa [A047371.P266571998249854504.a] using
            SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
        interval_cases n
        · rw [hb0]
          simpa using hf0 0
        · rw [hb1]
          simpa using hf1 0
        · rw [hb2]
          simpa using hf2 0
        · rw [hb3]
          simpa using hf3 0
        · rw [hb4]
          simpa using hf0 1
      · push_neg at hn
        have hb : A047371.P266571998249854504.a n =
            A047371.P266571998249854504.a (n - 1) +
            A047371.P266571998249854504.a (n - 4) -
            A047371.P266571998249854504.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5, 7] : List ℤ)
            (fun m a => a (m - 1) + a (m - 4) - a (m - 5)) (n := n) (by simpa using hn)
          have h1 : n - 1 < n := by omega
          have h4 : n - 4 < n := by omega
          have h5 : n - 5 < n := by omega
          simpa [A047371.P266571998249854504.a, h1, h4, h5] using h
        rw [hb, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
        obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
          ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), by omega⟩
        interval_cases r
        · simp only [add_zero]
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          have e1 : 4 * (k' + 2) - 1 = 4 * (k' + 1) + 3 := by omega
          have e4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
          have e5 : 4 * (k' + 2) - 5 = 4 * k' + 3 := by omega
          rw [e1, e4, e5, hf0 (k' + 2), hf3 (k' + 1), hf0 (k' + 1), hf3 k']
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 1 - 1 = 4 * (k' + 1) := by omega
          have e4 : 4 * (k' + 1) + 1 - 4 = 4 * k' + 1 := by omega
          have e5 : 4 * (k' + 1) + 1 - 5 = 4 * k' := by omega
          rw [e1, e4, e5, hf1 (k' + 1), hf0 (k' + 1), hf1 k', hf0 k']
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 2 - 1 = 4 * (k' + 1) + 1 := by omega
          have e4 : 4 * (k' + 1) + 2 - 4 = 4 * k' + 2 := by omega
          have e5 : 4 * (k' + 1) + 2 - 5 = 4 * k' + 1 := by omega
          rw [e1, e4, e5, hf2 (k' + 1), hf1 (k' + 1), hf2 k', hf1 k']
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 3 - 1 = 4 * (k' + 1) + 2 := by omega
          have e4 : 4 * (k' + 1) + 3 - 4 = 4 * k' + 3 := by omega
          have e5 : 4 * (k' + 1) + 3 - 5 = 4 * k' + 2 := by omega
          rw [e1, e4, e5, hf3 (k' + 1), hf2 (k' + 1), hf3 k', hf2 k']
          push_cast
          ring
  simpa [A047371] using key n
