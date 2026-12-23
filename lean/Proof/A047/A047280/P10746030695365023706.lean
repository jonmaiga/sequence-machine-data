import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{p}[n, val(#, 2)]+3]` -/
theorem A047280.P10746030695365023706.correct : A047280.P10746030695365023706.Spec := by
  intro n
  have hvalprime : ∀ p : ℕ, p.Prime →
      SequenceMachineLib.valuation p 2 = if p = 2 then 1 else 0 := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      have h1 : SequenceMachineLib.valuation 1 2 = 0 := by
        unfold SequenceMachineLib.valuation
        rw [dif_neg (by norm_num)]
      have h2 : SequenceMachineLib.valuation 2 2 = 1 := by
        unfold SequenceMachineLib.valuation
        rw [dif_pos ⟨le_refl 2, by norm_num, dvd_refl 2⟩]
        simp [h1]
      rw [h2, if_pos rfl]
    · have hndvd : ¬ 2 ∣ p := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
        · norm_num at h
        · exact hp2 h.symm
      have hv : SequenceMachineLib.valuation p 2 = 0 := by
        unfold SequenceMachineLib.valuation
        rw [dif_neg]
        rintro ⟨-, -, hd⟩
        exact hndvd hd
      rw [hv, if_neg hp2]
  have he : ∀ j : ℕ,
      (∑ p ∈ Nat.primeFactors j, SequenceMachineLib.valuation p 2) =
        if 2 ∈ Nat.primeFactors j then 1 else 0 := by
    intro j
    calc
      (∑ p ∈ Nat.primeFactors j, SequenceMachineLib.valuation p 2) =
          ∑ p ∈ Nat.primeFactors j, (if p = 2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hvalprime p (Nat.mem_primeFactors.mp hp).1
      _ = if 2 ∈ Nat.primeFactors j then 1 else 0 := by
        simp
  have he_pos : ∀ j : ℕ, j ≠ 0 →
      (∑ p ∈ Nat.primeFactors j, SequenceMachineLib.valuation p 2) =
        if 2 ∣ j then 1 else 0 := by
    intro j hj
    rw [he j]
    by_cases hd : 2 ∣ j
    · rw [if_pos hd,
        if_pos (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hj⟩)]
    · rw [if_neg hd, if_neg]
      intro hmem
      exact hd (Nat.mem_primeFactors.mp hmem).2.1
  have hf1_eq : ∀ j : ℕ, P10746030695365023706.f1 j =
      (∑ p ∈ Nat.primeFactors j, SequenceMachineLib.valuation p 2) + 3 := by
    intro j
    simp [P10746030695365023706.f1, P10746030695365023706.f2]
  have ha_formula : ∀ m : ℕ, P10746030695365023706.a m = 3 * (m + 1) + m / 2 := by
    intro m
    induction m with
    | zero =>
      simp [P10746030695365023706.a, P10746030695365023706.f1,
        P10746030695365023706.f2]
    | succ m ih =>
      have ha_succ : P10746030695365023706.a (m + 1) =
          P10746030695365023706.a m + P10746030695365023706.f1 (m + 1) := by
        simp [P10746030695365023706.a, Finset.sum_range_succ]
      rw [ha_succ, ih, hf1_eq (m + 1), he_pos (m + 1) (by omega)]
      split_ifs with hd
      · omega
      · omega
  have hb0 : A047280.P12146941231578351570.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5)
      (show 0 < [(3 : ℤ)].length by simp)
    simpa [A047280.P12146941231578351570.a] using h
  have hb_succ : ∀ n : ℕ, A047280.P12146941231578351570.a (n + 1) =
      7 * (((n + 1 : ℕ) : ℤ) + 1) -
        A047280.P12146941231578351570.a n - 5 := by
    intro n
    have hlt : n < n + 1 := by omega
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5)
      (show [(3 : ℤ)].length ≤ n + 1 by simp)
    simpa [A047280.P12146941231578351570.a, Nat.add_sub_cancel, hlt] using h
  have hb_formula : ∀ m : ℕ, A047280.P12146941231578351570.a m =
      ((3 * (m + 1) + m / 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      rw [hb0]
      norm_num
    | succ m ih =>
      rw [hb_succ m, ih]
      push_cast
      omega
  simp only [A047280, Nat.add_sub_cancel]
  rw [ha_formula n, hb_formula n]
