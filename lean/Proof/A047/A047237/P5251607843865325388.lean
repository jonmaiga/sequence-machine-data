import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[n])]-2` -/
theorem A047237.P5251607843865325388.correct : A047237.P5251607843865325388.Spec := by
  have hgcd2 : ∀ x : ℕ, Nat.gcd 2 x = if x % 2 = 0 then 2 else 1 := by
    intro x
    have hdvd : Nat.gcd 2 x ∣ 2 := Nat.gcd_dvd_left 2 x
    have hcases : Nat.gcd 2 x = 1 ∨ Nat.gcd 2 x = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hdvd
    by_cases hx : x % 2 = 0
    · rw [if_pos hx]
      have h2x : 2 ∣ x := by omega
      have h2g : 2 ∣ Nat.gcd 2 x := Nat.dvd_gcd dvd_rfl h2x
      rcases hcases with h | h
      · rw [h] at h2g
        omega
      · exact h
    · rw [if_neg hx]
      rcases hcases with h | h
      · exact h
      · have hd : Nat.gcd 2 x ∣ x := Nat.gcd_dvd_right 2 x
        rw [h] at hd
        omega
  have hf2eq : ∀ j : ℕ, P5251607843865325388.f2 j = j := by
    intro j
    simp [P5251607843865325388.f2]
  have hexpand : ∀ (g : ℕ → ℕ) (m t : ℕ),
      (∑ j ∈ Finset.range (m + t), g j) =
        (∑ j ∈ Finset.range m, g j) + ∑ i ∈ Finset.range t, g (m + i) := by
    intro g m t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show m + (t + 1) = (m + t) + 1 by ring, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  have hper : ∀ n : ℕ, P5251607843865325388.f1 (n + 4) = P5251607843865325388.f1 n := by
    intro n
    have hshift :
        (∑ i ∈ Finset.range 4, (n + 1 + i)) = 4 * n + 10 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    have hsum :
        (∑ j ∈ Finset.range (n + 4 + 1), j) =
          (∑ j ∈ Finset.range (n + 1), j) + (4 * n + 10) := by
      have hexp := hexpand (fun j => j) (n + 1) 4
      rw [hshift] at hexp
      exact hexp
    simp only [P5251607843865325388.f1, SequenceMachineLib.memo_apply, hf2eq]
    rw [hgcd2, hgcd2, hsum]
    have hmod :
        ((∑ j ∈ Finset.range (n + 1), j) + (4 * n + 10)) % 2 =
          (∑ j ∈ Finset.range (n + 1), j) % 2 := by omega
    rw [hmod]
  have hf10 : P5251607843865325388.f1 0 = 2 := by
    norm_num [P5251607843865325388.f1, P5251607843865325388.f2, Finset.sum_range_succ]
  have hf11 : P5251607843865325388.f1 1 = 1 := by
    norm_num [P5251607843865325388.f1, P5251607843865325388.f2, Finset.sum_range_succ]
  have hf12 : P5251607843865325388.f1 2 = 1 := by
    norm_num [P5251607843865325388.f1, P5251607843865325388.f2, Finset.sum_range_succ]
  have hf13 : P5251607843865325388.f1 3 = 2 := by
    norm_num [P5251607843865325388.f1, P5251607843865325388.f2, Finset.sum_range_succ]
  have hfour : ∀ m : ℕ,
      P5251607843865325388.f1 m + P5251607843865325388.f1 (m + 1) +
        P5251607843865325388.f1 (m + 2) + P5251607843865325388.f1 (m + 3) = 6 := by
    intro m
    induction m with
    | zero =>
      norm_num [hf10, hf11, hf12, hf13]
    | succ k ih =>
      have hperk : P5251607843865325388.f1 (k + 4) = P5251607843865325388.f1 k :=
        hper k
      have ih' :
          P5251607843865325388.f1 k + P5251607843865325388.f1 (k + 1) +
            P5251607843865325388.f1 (k + 2) + P5251607843865325388.f1 (k + 3) = 6 :=
        ih
      show P5251607843865325388.f1 (k + 1) + P5251607843865325388.f1 (k + 2) +
          P5251607843865325388.f1 (k + 3) + P5251607843865325388.f1 (k + 4) = 6
      omega
  have hB0 : A047237.P11499323888522605392.a 0 = 0 := by
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB1 : A047237.P11499323888522605392.a 1 = 1 := by
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB2 : A047237.P11499323888522605392.a 2 = 2 := by
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hB3 : A047237.P11499323888522605392.a 3 = 4 := by
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hBstep : ∀ n : ℕ,
      A047237.P11499323888522605392.a (n + 4) =
        A047237.P11499323888522605392.a n + 6 := by
    intro n
    have hlen : ([0, 1, 2, 4] : List ℕ).length ≤ n + 4 := by simp
    have hnlt : n < n + 4 := by omega
    unfold A047237.P11499323888522605392.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hnlt]
  have ha0 : P5251607843865325388.a 0 = 0 := by
    norm_num [P5251607843865325388.a, P5251607843865325388.f1,
      P5251607843865325388.f2, Finset.sum_range_succ]
  have ha1 : P5251607843865325388.a 1 = 1 := by
    norm_num [P5251607843865325388.a, P5251607843865325388.f1,
      P5251607843865325388.f2, Finset.sum_range_succ]
  have ha2 : P5251607843865325388.a 2 = 2 := by
    norm_num [P5251607843865325388.a, P5251607843865325388.f1,
      P5251607843865325388.f2, Finset.sum_range_succ]
  have ha3 : P5251607843865325388.a 3 = 4 := by
    norm_num [P5251607843865325388.a, P5251607843865325388.f1,
      P5251607843865325388.f2, Finset.sum_range_succ]
  have hAstep : ∀ n : ℕ,
      P5251607843865325388.a (n + 4) = P5251607843865325388.a n + 6 := by
    intro n
    have hfour' :
        P5251607843865325388.f1 (n + 1) + P5251607843865325388.f1 (n + 2) +
          P5251607843865325388.f1 (n + 3) + P5251607843865325388.f1 (n + 4) = 6 :=
      hfour (n + 1)
    have hshift :
        (∑ i ∈ Finset.range 4, P5251607843865325388.f1 (n + 1 + i)) =
          P5251607843865325388.f1 (n + 1) + P5251607843865325388.f1 (n + 2) +
            P5251607843865325388.f1 (n + 3) + P5251607843865325388.f1 (n + 4) := by
      simp [Finset.sum_range_succ]
    have hsum6 :
        (∑ j ∈ Finset.range (n + 4 + 1), P5251607843865325388.f1 j) =
          (∑ j ∈ Finset.range (n + 1), P5251607843865325388.f1 j) + 6 := by
      have hexp := hexpand P5251607843865325388.f1 (n + 1) 4
      rw [hshift, hfour'] at hexp
      exact hexp
    simp only [P5251607843865325388.a, SequenceMachineLib.memo_apply]
    rw [hsum6]
    push_cast
    ring
  have key : ∀ n : ℕ,
      P5251607843865325388.a n =
        ((A047237.P11499323888522605392.a n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · push_neg at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ihm := ih m (by omega)
        rw [hAstep m, hBstep m, ihm]
        push_cast
        ring
  intro n
  simp only [A047237, Nat.add_sub_cancel]
  exact key n
