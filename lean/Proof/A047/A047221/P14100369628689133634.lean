import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(and(1, n))²]` with `a(0)=2, a(1)=1` -/
theorem A047221.P14100369628689133634.correct : A047221.P14100369628689133634.Spec := by
  unfold P14100369628689133634.Spec
  intro n
  have hland : ∀ k, Nat.land 1 k = k % 2 := by
    intro k
    first
      | omega
      | exact Nat.land_one_left k
      | simp
      | exact Nat.land_one k
  have hf0 : P14100369628689133634.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℕ)
      (fun n f1 => f1 (Nat.land 1 n) ^ 2) (n := 0) (by decide)
    simpa [P14100369628689133634.f1] using h
  have hf1 : P14100369628689133634.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℕ)
      (fun n f1 => f1 (Nat.land 1 n) ^ 2) (n := 1) (by decide)
    simpa [P14100369628689133634.f1] using h
  have hfn : ∀ k, 2 ≤ k →
      P14100369628689133634.f1 k =
        (P14100369628689133634.f1 (Nat.land 1 k)) ^ 2 := by
    intro k hk
    have hlt : Nat.land 1 k < k := by
      rw [hland]
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 1] : List ℕ)
      (fun n f1 => f1 (Nat.land 1 n) ^ 2) (n := k) (by simpa using hk)
    change SequenceMachineLib.rec [2, 1] (fun n f1 => f1 (Nat.land 1 n) ^ 2) k =
      (SequenceMachineLib.rec [2, 1] (fun n f1 => f1 (Nat.land 1 n) ^ 2) (Nat.land 1 k)) ^ 2
    rw [h]
    simp only [hlt, if_true]
  have hf_odd : ∀ m, P14100369628689133634.f1 (2 * m + 1) = 1 := by
    intro m
    cases m with
    | zero => simpa using hf1
    | succ m =>
      rw [hfn _ (by omega)]
      have hl : Nat.land 1 (2 * (m + 1) + 1) = 1 := by
        rw [hland]
        omega
      rw [hl, hf1]
      norm_num
  have hf_even : ∀ m, P14100369628689133634.f1 (2 * m + 1 + 1) = 4 := by
    intro m
    rw [hfn _ (by omega)]
    have hl : Nat.land 1 (2 * m + 1 + 1) = 0 := by
      rw [hland]
      omega
    rw [hl, hf0]
    norm_num
  have ha_succ : ∀ k, P14100369628689133634.a (k + 1) =
      P14100369628689133634.a k + P14100369628689133634.f1 (k + 1) := by
    intro k
    simp [P14100369628689133634.a, Finset.sum_range_succ]
  have hA : ∀ m, P14100369628689133634.a (2 * m) = 5 * m + 2 ∧
      P14100369628689133634.a (2 * m + 1) = 5 * m + 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩ <;>
        simp [P14100369628689133634.a, hf0, hf1, Finset.sum_range_succ]
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P14100369628689133634.a (2 * (m + 1)) =
          5 * (m + 1) + 2 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e, ha_succ, ih1, hf_even m]
        ring
      have hodd : P14100369628689133634.a (2 * (m + 1) + 1) =
          5 * (m + 1) + 3 := by
        rw [ha_succ, heven, hf_odd (m + 1)]
      exact ⟨heven, hodd⟩
  have hB0 : A047221.P6161046790502155535.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([(2 : ℤ)] : List ℤ)
      (fun n a => (5 * n : ℤ) - a (n - 1)) (n := 0) (by decide)
    simpa [A047221.P6161046790502155535.a] using h
  have hBstep : ∀ k, A047221.P6161046790502155535.a (k + 1) =
      5 * ((k + 1 : ℕ) : ℤ) - A047221.P6161046790502155535.a k := by
    intro k
    have hlen : ([(2 : ℤ)] : List ℤ).length ≤ k + 1 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := SequenceMachineLib.rec_of_le ([(2 : ℤ)] : List ℤ)
      (fun n a => (5 * n : ℤ) - a (n - 1)) (n := k + 1) hlen
    simpa [A047221.P6161046790502155535.a, Nat.lt_succ_self k] using h
  have hBform : ∀ m, A047221.P6161046790502155535.a (2 * m) =
        5 * (m : ℤ) + 2 ∧
      A047221.P6161046790502155535.a (2 * m + 1) = 5 * (m : ℤ) + 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩ <;> simp [hB0, hBstep 0]
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047221.P6161046790502155535.a (2 * (m + 1)) =
          5 * ((m + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e, hBstep, ih1]
        push_cast
        ring
      have hodd : A047221.P6161046790502155535.a (2 * (m + 1) + 1) =
          5 * ((m + 1 : ℕ) : ℤ) + 3 := by
        rw [hBstep, heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hR : A047221 (n + 1) = A047221.P6161046790502155535.a n := by
    simp [A047221]
  rw [hR]
  obtain (⟨m, hm⟩ | ⟨m, hm⟩) := Nat.even_or_odd n
  · have e : n = 2 * m := by omega
    rw [e, (hA m).1, (hBform m).1]
    push_cast
    ring
  · rw [hm, (hA m).2, (hBform m).2]
    push_cast
    ring
