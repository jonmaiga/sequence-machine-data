import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/A153727(∑{digits}[n+1, #])]-1` -/
theorem A047277.P13070389453556017053.correct : A047277.P13070389453556017053.Spec := by
  have hPrec : ∀ s : ℕ, SequenceMachineLib.rec ([1, 4, 2] : List ℕ) (fun n a => a (n - 3)) s =
      if s % 3 = 0 then (1 : ℕ) else if s % 3 = 1 then 4 else 2 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      by_cases hs : s < 3
      · have hlen : s < ([1, 4, 2] : List ℕ).length := by simpa using hs
        rw [SequenceMachineLib.rec_of_lt _ _ hlen]
        interval_cases s <;> simp
      · have hge : 3 ≤ s := by omega
        have hlen : ([1, 4, 2] : List ℕ).length ≤ s := by simpa using hge
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        have hlt : s - 3 < s := by omega
        rw [if_pos hlt, ih (s - 3) hlt]
        have hmod : (s - 3) % 3 = s % 3 := by omega
        rw [hmod]
  have hBstep : ∀ k : ℕ, 4 ≤ k →
      SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
      SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
      SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
      SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4) := by
    intro k hk
    have hlen : ([0, 2, 6, 7] : List ℤ).length ≤ k := by simpa using hk
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    rw [if_pos h1, if_pos h3, if_pos h4]
  have hB0 : SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = (0 : ℤ) := by
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by simp)]
    rfl
  have hB1 : SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = (2 : ℤ) := by
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by simp)]
    rfl
  have hB2 : SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = (6 : ℤ) := by
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by simp)]
    rfl
  have hB3 : SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = (7 : ℤ) := by
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by simp)]
    rfl
  have hdigitsum : ∀ m : ℕ, ((SequenceMachineLib.digits10 m).map fun x : ℕ => x).sum % 3 = m % 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m = 0
      · subst hm
        simp [SequenceMachineLib.digits10]
      · have hmpos : 0 < m := by omega
        have hq : m / 10 < m := by omega
        have ihq := ih (m / 10) hq
        have hdig : SequenceMachineLib.digits10 m = (m % 10) :: Nat.digits 10 (m / 10) := by
          have hd : Nat.digits 10 m = (m % 10) :: Nat.digits 10 (m / 10) :=
            Nat.digits_def' (by norm_num) hmpos
          simp [SequenceMachineLib.digits10, hm, hd]
        have hsumq : ((Nat.digits 10 (m / 10)).map fun x : ℕ => x).sum =
            ((SequenceMachineLib.digits10 (m / 10)).map fun x : ℕ => x).sum := by
          by_cases hq0 : m / 10 = 0
          · simp [hq0, SequenceMachineLib.digits10]
          · simp [SequenceMachineLib.digits10, hq0]
        rw [hdig]
        simp only [List.map_cons, List.sum_cons]
        rw [hsumq]
        omega
  have hAgen : ∀ t : ℕ, A153727 t =
      if t % 3 = 0 then (1 : ℤ) else if t % 3 = 1 then 4 else 2 := by
    intro t
    have ht := hPrec t
    simp only [A153727, A153727.P14723327441823098841.a]
    rw [ht]
    by_cases h0 : t % 3 = 0
    · rw [if_pos h0, if_pos h0]
      norm_num
    · by_cases h1 : t % 3 = 1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]
        norm_num
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
        norm_num
  have hf : ∀ j : ℕ, A047277.P13070389453556017053.f1 j =
      if j % 3 = 0 then (1 : ℚ) else if j % 3 = 1 then 2 else 4 := by
    intro j
    simp only [A047277.P13070389453556017053.f1, A047277.P13070389453556017053.f2,
      SequenceMachineLib.memo_apply]
    set s := ((SequenceMachineLib.digits10 (j + 1)).map fun x : ℕ => x).sum with hsdef
    have hdig : s % 3 = (j + 1) % 3 := hdigitsum (j + 1)
    rw [hAgen s]
    have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hj with hj | hj | hj
    · rw [if_neg (show ¬ s % 3 = 0 by omega), if_pos (show s % 3 = 1 by omega), if_pos hj]
      norm_num
    · rw [if_neg (show ¬ s % 3 = 0 by omega), if_neg (show ¬ s % 3 = 1 by omega),
        if_neg (show ¬ j % 3 = 0 by omega), if_pos hj]
      norm_num
    · rw [if_pos (show s % 3 = 0 by omega), if_neg (show ¬ j % 3 = 0 by omega),
        if_neg (show ¬ j % 3 = 1 by omega)]
      norm_num
  have hmain : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), A047277.P13070389453556017053.f1 j) - 1 =
      ((SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n : ℤ) : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [Finset.sum_range_succ, hf, hB0, hB1, hB2, hB3] <;> norm_num
      · have hge : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih1 := ih (m + 3) (by omega)
        have ih2 := ih (m + 1) (by omega)
        have ih3 := ih m (by omega)
        have hb : SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) =
            SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 3) +
            SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 1) -
            SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m :=
          hBstep (m + 4) (by omega)
        have hbq : ((SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) : ℤ) : ℚ) =
            ((SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 3) : ℤ) : ℚ) +
            ((SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 1) : ℤ) : ℚ) -
            ((SequenceMachineLib.rec ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m : ℤ) : ℚ) := by
          have hcast := congrArg (fun z : ℤ => (z : ℚ)) hb
          push_cast at hcast
          exact hcast
        have eqA : (∑ j ∈ Finset.range ((m + 4) + 1), A047277.P13070389453556017053.f1 j) =
            (∑ j ∈ Finset.range ((m + 3) + 1), A047277.P13070389453556017053.f1 j) +
            A047277.P13070389453556017053.f1 (m + 4) :=
          Finset.sum_range_succ _ _
        have eqB : (∑ j ∈ Finset.range ((m + 1) + 1), A047277.P13070389453556017053.f1 j) =
            (∑ j ∈ Finset.range (m + 1), A047277.P13070389453556017053.f1 j) +
            A047277.P13070389453556017053.f1 (m + 1) :=
          Finset.sum_range_succ _ _
        have hfper : A047277.P13070389453556017053.f1 (m + 4) =
            A047277.P13070389453556017053.f1 (m + 1) := by
          rw [hf (m + 4), hf (m + 1)]
          have hmod : (m + 4) % 3 = (m + 1) % 3 := by omega
          rw [hmod]
        linarith [ih1, ih2, ih3, eqA, eqB, hbq, hfper]
  intro n
  simp only [A047277.P13070389453556017053.a, A047277,
    A047277.P1341365108916588062.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hmain n
