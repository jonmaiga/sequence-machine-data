import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n/(val(n+3, 3)+2)]` -/
theorem A047259.P12865852549692348045.correct : A047259.P12865852549692348045.Spec := by
  intro n
  have hb0 : A047259.P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 0) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb1 : A047259.P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 1) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb2 : A047259.P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4, 5] (fun n a => a (n - 3) + 6) (n := 2) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb3 : ∀ t : ℕ, A047259.P9768234234403488961.a (t + 3) =
      A047259.P9768234234403488961.a t + 6 := by
    intro t
    have hle : ([1, 4, 5] : List ℕ).length ≤ t + 3 := by
      show 3 ≤ t + 3
      omega
    have h := SequenceMachineLib.rec_of_le [1, 4, 5] (fun n a => a (n - 3) + 6) (n := t + 3) hle
    have ht : t < t + 3 := by omega
    simpa [A047259.P9768234234403488961.a, ht] using h
  have hb_form : ∀ k : ℕ,
      A047259.P9768234234403488961.a (3 * k) = 6 * k + 1 ∧
      A047259.P9768234234403488961.a (3 * k + 1) = 6 * k + 4 ∧
      A047259.P9768234234403488961.a (3 * k + 2) = 6 * k + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2]
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e0 : 3 * (k + 1) = 3 * k + 3 := by ring
      have e1 : 3 * (k + 1) + 1 = 3 * k + 1 + 3 := by ring
      have e2 : 3 * (k + 1) + 2 = 3 * k + 2 + 3 := by ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e0, hb3 (3 * k), h0]
        ring
      · rw [e1, hb3 (3 * k + 1), h1]
        ring
      · rw [e2, hb3 (3 * k + 2), h2]
        ring
  have hv0 : ∀ l : ℕ, ¬ 3 ∣ l → SequenceMachineLib.valuation l 3 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hvpos3 : ∀ l : ℕ, 0 < l → 3 ∣ l → 0 < SequenceMachineLib.valuation l 3 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hf1 : ∀ j : ℕ, P12865852549692348045.f1 j =
      (j : ℚ) / ((SequenceMachineLib.valuation (j + 3) 3 : ℚ) + 2) := by
    intro j
    simp [P12865852549692348045.f1]
  have hnot : ∀ j : ℕ, j ≤ 2 * n → ¬ ((n : ℚ) < P12865852549692348045.f1 j) := by
    intro j hj hlt
    rw [hf1 j] at hlt
    set v := SequenceMachineLib.valuation (j + 3) 3 with hvdef
    have hvnn : (0 : ℚ) ≤ (v : ℚ) := by exact_mod_cast Nat.zero_le v
    have hden : (0 : ℚ) < (v : ℚ) + 2 := by linarith
    have hjq : (j : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast hj
    have hv2 : (2 : ℚ) ≤ (v : ℚ) + 2 := by linarith
    have hnn : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.zero_le n
    have hle : (j : ℚ) ≤ (n : ℚ) * ((v : ℚ) + 2) := by
      have hmul := mul_le_mul_of_nonneg_left hv2 hnn
      linarith
    have hlt2 := (lt_div_iff₀ hden).mp hlt
    linarith
  have hnot3 : ∀ j : ℕ, j ≤ 3 * n → 0 < SequenceMachineLib.valuation (j + 3) 3 →
      ¬ ((n : ℚ) < P12865852549692348045.f1 j) := by
    intro j hj hvj hlt
    rw [hf1 j] at hlt
    set v := SequenceMachineLib.valuation (j + 3) 3 with hvdef
    have hvnn : (1 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hvj
    have hden : (0 : ℚ) < (v : ℚ) + 2 := by linarith
    have hjq : (j : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hj
    have hv3 : (3 : ℚ) ≤ (v : ℚ) + 2 := by linarith
    have hnn : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.zero_le n
    have hle : (j : ℚ) ≤ (n : ℚ) * ((v : ℚ) + 2) := by
      have hmul := mul_le_mul_of_nonneg_left hv3 hnn
      linarith
    have hlt2 := (lt_div_iff₀ hden).mp hlt
    linarith
  have hp_of : ∀ j : ℕ, SequenceMachineLib.valuation (j + 3) 3 = 0 → 2 * n < j →
      (n : ℚ) < P12865852549692348045.f1 j := by
    intro j hv hj
    rw [hf1 j, hv]
    simp only [Nat.cast_zero, zero_add]
    rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have hj' : n * 2 < j := by omega
    exact_mod_cast hj'
  have hcount0 : ∀ m : ℕ,
      (∀ j : ℕ, j < m → ¬ ((n : ℚ) < P12865852549692348045.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P12865852549692348045.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Nat.count_succ, ih (fun j hj => hm j (by omega))]
      simp [hm m (by omega)]
  have hnth_eq_m : ∀ m : ℕ, SequenceMachineLib.valuation (m + 3) 3 = 0 → 2 * n < m →
      (∀ j : ℕ, j < m → ¬ ((n : ℚ) < P12865852549692348045.f1 j)) →
      Nat.nth (fun j => (n : ℚ) < P12865852549692348045.f1 j) 0 = m := by
    intro m hv hmgt hbefore
    have hpm := hp_of m hv hmgt
    have hcnt := hcount0 m hbefore
    have hnth : Nat.nth (fun j => (n : ℚ) < P12865852549692348045.f1 j)
        (Nat.count (fun j => (n : ℚ) < P12865852549692348045.f1 j) m) = m := by
      apply Nat.nth_count
      exact hpm
    rw [hcnt] at hnth
    exact hnth
  obtain ⟨k, r, hr, hn⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, by omega, by omega⟩
  interval_cases r
  · have hb_eq : A047259.P9768234234403488961.a n = 6 * k + 1 := by
      rw [hn]
      simpa using (hb_form k).1
    have hv_m : SequenceMachineLib.valuation ((6 * k + 1) + 3) 3 = 0 :=
      hv0 _ (by omega)
    have hmgt : 2 * n < 6 * k + 1 := by omega
    have hbefore : ∀ j : ℕ, j < 6 * k + 1 →
        ¬ ((n : ℚ) < P12865852549692348045.f1 j) := by
      intro j hj
      exact hnot j (by omega)
    have ha : P12865852549692348045.a n = 6 * k + 1 := by
      have h := hnth_eq_m (6 * k + 1) hv_m hmgt hbefore
      simpa only [P12865852549692348045.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using h
    simp only [A047259, Nat.add_sub_cancel]
    rw [ha, hb_eq]
  · have hb_eq : A047259.P9768234234403488961.a n = 6 * k + 4 := by
      rw [hn]
      simpa using (hb_form k).2.1
    have hv_m : SequenceMachineLib.valuation ((6 * k + 4) + 3) 3 = 0 :=
      hv0 _ (by omega)
    have hmgt : 2 * n < 6 * k + 4 := by omega
    have hbefore : ∀ j : ℕ, j < 6 * k + 4 →
        ¬ ((n : ℚ) < P12865852549692348045.f1 j) := by
      intro j hj
      by_cases hjle : j ≤ 2 * n
      · exact hnot j hjle
      · have hj_eq : j = 2 * n + 1 := by omega
        apply hnot3 j (by omega)
        apply hvpos3
        · omega
        · omega
    have ha : P12865852549692348045.a n = 6 * k + 4 := by
      have h := hnth_eq_m (6 * k + 4) hv_m hmgt hbefore
      simpa only [P12865852549692348045.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using h
    simp only [A047259, Nat.add_sub_cancel]
    rw [ha, hb_eq]
  · have hb_eq : A047259.P9768234234403488961.a n = 6 * k + 5 := by
      rw [hn]
      simpa using (hb_form k).2.2
    have hv_m : SequenceMachineLib.valuation ((6 * k + 5) + 3) 3 = 0 :=
      hv0 _ (by omega)
    have hmgt : 2 * n < 6 * k + 5 := by omega
    have hbefore : ∀ j : ℕ, j < 6 * k + 5 →
        ¬ ((n : ℚ) < P12865852549692348045.f1 j) := by
      intro j hj
      exact hnot j (by omega)
    have ha : P12865852549692348045.a n = 6 * k + 5 := by
      have h := hnth_eq_m (6 * k + 5) hv_m hmgt hbefore
      simpa only [P12865852549692348045.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using h
    simp only [A047259, Nat.add_sub_cancel]
    rw [ha, hb_eq]
