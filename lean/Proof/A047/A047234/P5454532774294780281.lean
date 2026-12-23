import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-val(∑[n]+2, 3)` -/
theorem A047234.P5454532774294780281.correct : A047234.P5454532774294780281.Spec := by
  intro n
  have htwo0 : ∀ n, 2 * (∑ j ∈ Finset.range (n + 1), j) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hexp : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
  have htwo : ∀ n, 2 * (∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) =
      n * (n + 1) := by
    intro n
    have hsum : (∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) =
        ∑ j ∈ Finset.range (n + 1), j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [P5454532774294780281.f1, SequenceMachineLib.memo_apply]
    rw [hsum]
    exact htwo0 n
  have hadd9 : ∀ n, (∑ j ∈ Finset.range (n + 9 + 1), P5454532774294780281.f1 j) =
      (∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) + 9 * n + 45 := by
    intro n
    have h1 := htwo (n + 9)
    have h2 := htwo n
    have hexp : (n + 9) * (n + 9 + 1) = n * (n + 1) + 18 * n + 90 := by ring
    omega
  have hv0 : ∀ x : ℕ, ¬ 3 ∣ x → SequenceMachineLib.valuation x 3 = 0 := by
    intro x hx
    conv_lhs => unfold SequenceMachineLib.valuation
    rw [dif_neg (fun h => hx h.2.2)]
  have hv1 : ∀ x : ℕ, x % 9 = 3 → SequenceMachineLib.valuation x 3 = 1 := by
    intro x hx
    have hdvd : 3 ∣ x := by omega
    have hnot : ¬ 3 ∣ (x / 3) := by
      rintro ⟨k, hk⟩
      have hxe : x = 3 * (x / 3) := by omega
      omega
    conv_lhs => unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, by omega, hdvd⟩, hv0 _ hnot]
  have hprop : ∀ n, (n % 3 = 1 →
      ((∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) + 2) % 9 = 3) ∧
      (n % 3 ≠ 1 →
      ¬ 3 ∣ ((∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) + 2)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 9
      · interval_cases n <;> simp only [P5454532774294780281.f1,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          Finset.sum_range_zero] <;> decide
      · have hge : 9 ≤ n := by omega
        have hsmall := ih (n - 9) (by omega)
        have hsumeq : (∑ j ∈ Finset.range (n + 1), P5454532774294780281.f1 j) =
            (∑ j ∈ Finset.range ((n - 9) + 1), P5454532774294780281.f1 j) +
            9 * (n - 9) + 45 := by
          have h := hadd9 (n - 9)
          have hnn : n - 9 + 9 = n := by omega
          rw [hnn] at h
          exact h
        constructor
        · intro hm
          have hm9 := hsmall.1 (by omega)
          omega
        · intro hm hdvd
          have hnot := hsmall.2 (by omega)
          apply hnot
          omega
  have hb : ∀ n, P5454532774294780281.a n =
      2 * (n : ℤ) - (if n % 3 = 1 then (1 : ℤ) else 0) := by
    intro n
    rcases eq_or_ne (n % 3) 1 with hc | hc
    · have hv := hv1 _ ((hprop n).1 hc)
      simp only [P5454532774294780281.a, SequenceMachineLib.memo_apply]
      rw [hv]
      simp [hc]
    · have hv := hv0 _ ((hprop n).2 hc)
      simp only [P5454532774294780281.a, SequenceMachineLib.memo_apply]
      rw [hv]
      simp [hc]
  have hc0 : P14533108991925136628.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [P14533108991925136628.a] using h
  have hc1 : P14533108991925136628.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [P14533108991925136628.a] using h
  have hc2 : P14533108991925136628.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [P14533108991925136628.a] using h
  have hc3 : P14533108991925136628.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(0 : ℤ), 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [P14533108991925136628.a] using h
  have hstep : ∀ n, 4 ≤ n → P14533108991925136628.a n =
      P14533108991925136628.a (n - 1) + P14533108991925136628.a (n - 3) -
      P14533108991925136628.a (n - 4) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ [(0 : ℤ), 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n (by simpa using hn)
    simp only [P14533108991925136628.a]
    rw [h]
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    simp [hlt1, hlt3, hlt4]
  have hc : ∀ n, P14533108991925136628.a n =
      2 * (n : ℤ) - (if n % 3 = 1 then (1 : ℤ) else 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hc0, hc1, hc2, hc3] <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        rw [hstep n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega),
          ih (n - 4) (by omega)]
        have c1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
        have c3 : (((n - 3 : ℕ) : ℤ)) = (n : ℤ) - 3 := by omega
        have c4 : (((n - 4 : ℕ) : ℤ)) = (n : ℤ) - 4 := by omega
        rw [c1, c3, c4]
        have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · have e1 : (n - 1) % 3 = 2 := by omega
          have e3 : (n - 3) % 3 = 0 := by omega
          have e4 : (n - 4) % 3 = 2 := by omega
          simp [hm, e1, e3, e4] <;> ring
        · have e1 : (n - 1) % 3 = 0 := by omega
          have e3 : (n - 3) % 3 = 1 := by omega
          have e4 : (n - 4) % 3 = 0 := by omega
          simp [hm, e1, e3, e4] <;> ring
        · have e1 : (n - 1) % 3 = 1 := by omega
          have e3 : (n - 3) % 3 = 2 := by omega
          have e4 : (n - 4) % 3 = 1 := by omega
          simp [hm, e1, e3, e4] <;> ring
  simp only [A047234, Nat.add_sub_cancel]
  rw [hb n, hc n]
