import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-1-a(n-3)]` with `a(0)=1, a(1)=1, a(2)=1` -/
theorem A047258.P5255275584377118529.correct : A047258.P5255275584377118529.Spec := by
  intro n
  have ha2_0 : P9073791806533743364.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [P9073791806533743364.a] using h0
  have ha2_1 : P9073791806533743364.a 1 = 4 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [P9073791806533743364.a] using h0
  have ha2_2 : P9073791806533743364.a 2 = 5 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [P9073791806533743364.a] using h0
  have ha2_3 : P9073791806533743364.a 3 = 6 := by
    have h0 := SequenceMachineLib.rec_of_lt [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [P9073791806533743364.a] using h0
  have hf_0 : P5255275584377118529.f1 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt [(1 : ℤ), 1, 1]
      (fun n f1 => (n : ℤ) - 1 - f1 (n - 3)) (n := 0) (by simp)
    simpa [P5255275584377118529.f1] using h0
  have hf_1 : P5255275584377118529.f1 1 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt [(1 : ℤ), 1, 1]
      (fun n f1 => (n : ℤ) - 1 - f1 (n - 3)) (n := 1) (by simp)
    simpa [P5255275584377118529.f1] using h0
  have hf_2 : P5255275584377118529.f1 2 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt [(1 : ℤ), 1, 1]
      (fun n f1 => (n : ℤ) - 1 - f1 (n - 3)) (n := 2) (by simp)
    simpa [P5255275584377118529.f1] using h0
  have ha_rec : ∀ k : ℕ, 4 ≤ k → P9073791806533743364.a k =
      P9073791806533743364.a (k - 1) + P9073791806533743364.a (k - 3) -
        P9073791806533743364.a (k - 4) := by
    intro k hk
    have hlen : [(0 : ℤ), 4, 5, 6].length ≤ k := by
      have hlen4 : [(0 : ℤ), 4, 5, 6].length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 4, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen (n := k)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P9073791806533743364.a, h1, h3, h4] using h
  have hf_rec : ∀ j : ℕ, 3 ≤ j → P5255275584377118529.f1 j =
      (j : ℤ) - 1 - P5255275584377118529.f1 (j - 3) := by
    intro j hj
    have hlen : [(1 : ℤ), 1, 1].length ≤ j := by
      have hlen3 : [(1 : ℤ), 1, 1].length = 3 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 1, 1]
      (fun n f1 => (n : ℤ) - 1 - f1 (n - 3)) hlen (n := j)
    have hlt : j - 3 < j := by omega
    simpa [P5255275584377118529.f1, hlt] using h
  have hf_3 : P5255275584377118529.f1 3 = 1 := by
    have h := hf_rec 3 (by omega)
    rw [show (3 : ℕ) - 3 = 0 from rfl, hf_0] at h
    norm_num at h
    exact h
  have hf_4 : P5255275584377118529.f1 4 = 2 := by
    have h := hf_rec 4 (by omega)
    rw [show (4 : ℕ) - 3 = 1 from rfl, hf_1] at h
    norm_num at h
    exact h
  have hf_5 : P5255275584377118529.f1 5 = 3 := by
    have h := hf_rec 5 (by omega)
    rw [show (5 : ℕ) - 3 = 2 from rfl, hf_2] at h
    norm_num at h
    exact h
  have ha2f : ∀ k : ℕ, P9073791806533743364.a k =
      ((k + 3 * ((k + 2) / 3) : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [ha2_0, ha2_1, ha2_2, ha2_3]
      · have hk4 : 4 ≤ k := by omega
        rw [ha_rec k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega),
          ih (k - 4) (by omega)]
        have hnat : (k - 1 + 3 * ((k - 1 + 2) / 3)) +
            (k - 3 + 3 * ((k - 3 + 2) / 3)) =
            (k + 3 * ((k + 2) / 3)) + (k - 4 + 3 * ((k - 4 + 2) / 3)) := by omega
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
        push_cast at hcast
        omega
  have hfform : ∀ j : ℕ, P5255275584377118529.f1 j =
      ((3 * (j / 6) + (if j % 6 < 4 then 1 else j % 6 - 2) : ℕ) : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 6
      · interval_cases j <;> norm_num [hf_0, hf_1, hf_2, hf_3, hf_4, hf_5]
      · have hj6 : 6 ≤ j := by omega
        rw [hf_rec j (by omega), ih (j - 3) (by omega)]
        have hnat : (3 * (j / 6) + (if j % 6 < 4 then 1 else j % 6 - 2)) +
            (3 * ((j - 3) / 6) + (if (j - 3) % 6 < 4 then 1 else (j - 3) % 6 - 2)) + 1 = j := by
          split_ifs <;> omega
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
        split_ifs at hcast ⊢ <;> push_cast at hcast <;> omega
  have hpA : (n : ℤ) < P5255275584377118529.f1 (n + 3 * ((n + 2) / 3)) := by
    rw [hfform (n + 3 * ((n + 2) / 3))]
    have hltN : n < 3 * ((n + 3 * ((n + 2) / 3)) / 6) +
        (if (n + 3 * ((n + 2) / 3)) % 6 < 4 then 1 else
          (n + 3 * ((n + 2) / 3)) % 6 - 2) := by
      split_ifs <;> omega
    exact_mod_cast hltN
  have hp_min : ∀ j : ℕ, j < n + 3 * ((n + 2) / 3) →
      ¬ ((n : ℤ) < P5255275584377118529.f1 j) := by
    intro j hj
    rw [hfform j]
    have hnot : ¬ n < 3 * (j / 6) + (if j % 6 < 4 then 1 else j % 6 - 2) := by
      split_ifs <;> omega
    exact_mod_cast hnot
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m →
      ¬ ((n : ℤ) < P5255275584377118529.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P5255275584377118529.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℤ) < P5255275584377118529.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P5255275584377118529.f1 j)
      (n + 3 * ((n + 2) / 3)) = 0 :=
    hcount_zero (n + 3 * ((n + 2) / 3)) hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P5255275584377118529.f1 j) 0 =
      n + 3 * ((n + 2) / 3) := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P5255275584377118529.f1 j) hpA
    rw [hcount] at h
    exact h
  have ha_eq : P5255275584377118529.a n = n + 3 * ((n + 2) / 3) := by
    simp only [P5255275584377118529.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha_eq]
  simp only [A047258, Nat.add_sub_cancel]
  exact (ha2f n).symm
