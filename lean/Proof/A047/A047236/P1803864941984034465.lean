import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(ϕ^((n-1)%3))]` -/
theorem A047236.P1803864941984034465.correct : A047236.P1803864941984034465.Spec := by
  intro n
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_low : (2 : ℝ) < Real.sqrt 5 := by
    by_contra hlt
    have hle : Real.sqrt 5 ≤ 2 := le_of_not_gt hlt
    have hprod : (0 : ℝ) ≤ (2 - Real.sqrt 5) * (2 + Real.sqrt 5) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (2 - Real.sqrt 5) * (2 + Real.sqrt 5) = 4 - (Real.sqrt 5) ^ 2 := by ring
    rw [hexp] at hprod
    linarith
  have hsqrt_high : Real.sqrt 5 < (3 : ℝ) := by
    by_contra hlt
    have hge : (3 : ℝ) ≤ Real.sqrt 5 := le_of_not_gt hlt
    have hprod : (0 : ℝ) ≤ (Real.sqrt 5 - 3) * (Real.sqrt 5 + 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (Real.sqrt 5 - 3) * (Real.sqrt 5 + 3) = (Real.sqrt 5) ^ 2 - 9 := by ring
    rw [hexp] at hprod
    linarith
  have hphi_low : (1 : ℝ) < Real.goldenRatio := by
    unfold Real.goldenRatio
    linarith
  have hphi_high : Real.goldenRatio < (2 : ℝ) := by
    unfold Real.goldenRatio
    linarith
  have hphi_pos : (0 : ℝ) < Real.goldenRatio := by linarith
  have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    have hs : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    unfold Real.goldenRatio
    field_simp
    ring_nf at hs ⊢
    linarith
  have hphi_sqz : Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio + 1 := by
    simp [hphi_sq]
  have hceil : ∀ (x : ℝ) (k : ℤ), (k : ℝ) - 1 < x → x ≤ (k : ℝ) → ⌈x⌉ = k := by
    intro x k h1 h2
    apply le_antisymm
    · exact Int.ceil_le.mpr h2
    · have hx := Int.le_ceil x
      have hlt : ((k - 1 : ℤ) : ℝ) < (⌈x⌉ : ℝ) := by
        push_cast
        linarith
      have hlt_int : k - 1 < ⌈x⌉ := by exact_mod_cast hlt
      omega
  have h_f0 : P1803864941984034465.f1 0 = 1 := by
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 3 = -1 := by decide
    simp only [P1803864941984034465.f1, SequenceMachineLib.memo_apply, ht]
    apply hceil
    · have hpos2 : (0 : ℝ) < Real.goldenRatio ^ (-1 : ℤ) := by
        simpa using inv_pos.mpr hphi_pos
      push_cast
      linarith
    · have hle2 : Real.goldenRatio ^ (-1 : ℤ) ≤ 1 := by
        have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hphi_low.le
        simpa [one_div] using h
      push_cast
      exact hle2
  have h_f1 : P1803864941984034465.f1 1 = 1 := by
    have ht : Int.tmod (((1 : ℕ) : ℤ) - 1) 3 = 0 := by decide
    simp only [P1803864941984034465.f1, SequenceMachineLib.memo_apply, ht]
    simp
  have h_f2 : P1803864941984034465.f1 2 = 2 := by
    have ht : Int.tmod (((2 : ℕ) : ℤ) - 1) 3 = 1 := by decide
    simp only [P1803864941984034465.f1, SequenceMachineLib.memo_apply, ht]
    simp only [zpow_one]
    apply hceil
    · push_cast
      linarith
    · push_cast
      linarith
  have h_f3 : P1803864941984034465.f1 3 = 3 := by
    have ht : Int.tmod (((3 : ℕ) : ℤ) - 1) 3 = 2 := by decide
    simp only [P1803864941984034465.f1, SequenceMachineLib.memo_apply, ht, hphi_sqz]
    apply hceil
    · push_cast
      linarith
    · push_cast
      linarith
  have hper : ∀ j : ℕ, 1 ≤ j → P1803864941984034465.f1 (j + 3) = P1803864941984034465.f1 j := by
    intro j hj
    simp only [P1803864941984034465.f1, SequenceMachineLib.memo_apply]
    have e1 : (((j + 3 : ℕ) : ℤ) - 1) = (((j + 2 : ℕ) : ℤ)) := by omega
    have e2 : ((j : ℤ) - 1) = (((j - 1 : ℕ) : ℤ)) := by omega
    rw [e1, e2]
    have ht1 : Int.tmod (((j + 2 : ℕ) : ℤ)) 3 = (((j + 2) % 3 : ℕ) : ℤ) := by
      first | rfl | simp [Int.tmod]
    have ht2 : Int.tmod (((j - 1 : ℕ) : ℤ)) 3 = (((j - 1) % 3 : ℕ) : ℤ) := by
      first | rfl | simp [Int.tmod]
    have hm : (j + 2) % 3 = (j - 1) % 3 := by omega
    rw [ht1, ht2, hm]
  have ha_succ : ∀ k : ℕ, P1803864941984034465.a (k + 1) =
      P1803864941984034465.a k + P1803864941984034465.f1 (k + 1) := by
    intro k
    simp only [P1803864941984034465.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P1803864941984034465.a 0 = 1 := by
    simp [P1803864941984034465.a, h_f0]
  have ha1 : P1803864941984034465.a 1 = 2 := by
    have h : P1803864941984034465.a 1 = P1803864941984034465.a 0 + P1803864941984034465.f1 1 :=
      ha_succ 0
    rw [h, ha0, h_f1]
    norm_num
  have ha2 : P1803864941984034465.a 2 = 4 := by
    have h : P1803864941984034465.a 2 = P1803864941984034465.a 1 + P1803864941984034465.f1 2 :=
      ha_succ 1
    rw [h, ha1, h_f2]
    norm_num
  have ha3 : P1803864941984034465.a 3 = 7 := by
    have h : P1803864941984034465.a 3 = P1803864941984034465.a 2 + P1803864941984034465.f1 3 :=
      ha_succ 2
    rw [h, ha2, h_f3]
    norm_num
  have hb0 : A047236.P292911758985986532.a 0 = 1 := by
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_lt [1, 2, 4, 7] _ (by decide)]
    simp
  have hb1 : A047236.P292911758985986532.a 1 = 2 := by
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_lt [1, 2, 4, 7] _ (by decide)]
    simp
  have hb2 : A047236.P292911758985986532.a 2 = 4 := by
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_lt [1, 2, 4, 7] _ (by decide)]
    simp
  have hb3 : A047236.P292911758985986532.a 3 = 7 := by
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_lt [1, 2, 4, 7] _ (by decide)]
    simp
  have hb_rec : ∀ n : ℕ, 4 ≤ n →
      A047236.P292911758985986532.a n =
      A047236.P292911758985986532.a (n - 1) +
        A047236.P292911758985986532.a (n - 3) -
        A047236.P292911758985986532.a (n - 4) := by
    intro n hn
    have hlen : ([1, 2, 4, 7] : List ℤ).length ≤ n := by simpa using hn
    simp only [A047236.P292911758985986532.a]
    rw [SequenceMachineLib.rec_of_le [1, 2, 4, 7] _ hlen]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hb_rec4 : ∀ m : ℕ, A047236.P292911758985986532.a (m + 4) =
      A047236.P292911758985986532.a (m + 3) +
        A047236.P292911758985986532.a (m + 1) -
        A047236.P292911758985986532.a m := by
    intro m
    have h := hb_rec (m + 4) (by omega)
    rwa [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega] at h
  have ha_rec4 : ∀ m : ℕ, P1803864941984034465.a (m + 4) =
      P1803864941984034465.a (m + 3) + P1803864941984034465.a (m + 1) -
        P1803864941984034465.a m := by
    intro m
    have h1 : P1803864941984034465.a (m + 4) =
        P1803864941984034465.a (m + 3) + P1803864941984034465.f1 (m + 4) :=
      ha_succ (m + 3)
    have h2 : P1803864941984034465.f1 (m + 4) = P1803864941984034465.f1 (m + 1) :=
      hper (m + 1) (by omega)
    have h3 : P1803864941984034465.a (m + 1) =
        P1803864941984034465.a m + P1803864941984034465.f1 (m + 1) :=
      ha_succ m
    linarith
  have hRHS : ∀ k : ℕ, A047236 (k + 1) =
      A047236.P292911758985986532.a k := by
    intro k
    simp only [A047236, Nat.add_sub_cancel]
  have key : ∀ k : ℕ, P1803864941984034465.a k =
      A047236.P292911758985986532.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · push_neg at hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        rw [ha_rec4 m, hb_rec4 m, ih (m + 3) (by omega), ih (m + 1) (by omega),
          ih m (by omega)]
  rw [hRHS n]
  exact key n
