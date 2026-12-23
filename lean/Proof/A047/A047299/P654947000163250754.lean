import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-fp[2*n/3+n+1]` -/
theorem A047299.P654947000163250754.correct : A047299.P654947000163250754.Spec := by
  show ∀ n, P654947000163250754.a n = A047299 (n + 1)
  intro n
  set m := (3 * n + 2) / 5 with hm_def
  have hm_low : 5 * m ≤ 3 * n + 2 := by
    rw [hm_def]
    omega
  have hm_high : 3 * n + 2 < 5 * m + 5 := by
    rw [hm_def]
    omega
  have hm_pred_nat : 3 * n < 5 * m + 3 := by omega
  have hm_pred : (n : ℚ) < P654947000163250754.f1 m := by
    simp only [P654947000163250754.f1, SequenceMachineLib.memo_apply]
    have hq : ((3 * n : ℕ) : ℚ) < ((5 * m + 3 : ℕ) : ℚ) := by exact_mod_cast hm_pred_nat
    push_cast at hq
    push_cast
    linarith
  have hm_min : ∀ j < m, ¬ (n : ℚ) < P654947000163250754.f1 j := by
    intro j hj
    have hjn : 5 * j + 3 ≤ 3 * n := by omega
    simp only [P654947000163250754.f1, SequenceMachineLib.memo_apply]
    intro hlt
    have hq : ((5 * j + 3 : ℕ) : ℚ) ≤ ((3 * n : ℕ) : ℚ) := by exact_mod_cast hjn
    push_cast at hq
    push_cast at hlt
    linarith
  have hcount_gen : ∀ k : ℕ, (∀ j < k, ¬ (n : ℚ) < P654947000163250754.f1 j) →
      Nat.count (fun j => (n : ℚ) < P654947000163250754.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : ∀ j < k, ¬ (n : ℚ) < P654947000163250754.f1 j :=
        fun j hj => hk j (by omega)
      have hkp : ¬ (n : ℚ) < P654947000163250754.f1 k := hk k (by omega)
      simp [Nat.count_succ, ih hk', hkp]
  have hcount : Nat.count (fun j => (n : ℚ) < P654947000163250754.f1 j) m = 0 :=
    hcount_gen m hm_min
  have hnth : SequenceMachineLib.nth (fun j => (n : ℚ) < P654947000163250754.f1 j) 0 = m := by
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun j => (n : ℚ) < P654947000163250754.f1 j)
        (Nat.count (fun j => (n : ℚ) < P654947000163250754.f1 j) m) = m :=
      Nat.nth_count hm_pred
    rw [hcount] at h
    exact h
  simp only [P654947000163250754.a, SequenceMachineLib.memo_apply, hnth, A047299,
    A047299.P833141866872838248.a, Nat.add_sub_cancel]
  symm
  rw [Int.floor_eq_iff]
  push_cast
  have hbound2 : 3 * n ≤ 5 * m + 2 := by omega
  have hq_low : (5 : ℚ) * (m : ℚ) ≤ 3 * (n : ℚ) + 2 := by
    have h : ((5 * m : ℕ) : ℚ) ≤ ((3 * n + 2 : ℕ) : ℚ) := by exact_mod_cast hm_low
    push_cast at h
    linarith
  have hq_high : 3 * (n : ℚ) ≤ (5 : ℚ) * (m : ℚ) + 2 := by
    have h : ((3 * n : ℕ) : ℚ) ≤ ((5 * m + 2 : ℕ) : ℚ) := by exact_mod_cast hbound2
    push_cast at h
    linarith
  constructor <;> linarith
