import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[∑[n%3]]]+n` -/
theorem A047206.P1089755591894431951.correct : A047206.P1089755591894431951.Spec := by
  intro n
  have hf3 : ∀ j : ℕ, P1089755591894431951.f3 j = j % 3 := by
    intro j
    simp only [P1089755591894431951.f3, SequenceMachineLib.memo_apply]
  have hf2step : ∀ m : ℕ, P1089755591894431951.f2 (m + 1) = P1089755591894431951.f2 m + (m + 1) % 3 := by
    intro m
    have h : P1089755591894431951.f2 (m + 1) = P1089755591894431951.f2 m + P1089755591894431951.f3 (m + 1) := by
      simp only [P1089755591894431951.f2, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ]
    rw [h, hf3]
  have hf20 : P1089755591894431951.f2 0 = 0 := by
    simp only [P1089755591894431951.f2, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    simp [hf3]
  have hf21 : P1089755591894431951.f2 1 = 1 := by
    simpa [hf20] using hf2step 0
  have hf22 : P1089755591894431951.f2 2 = 3 := by
    simpa [hf21] using hf2step 1
  have hf2triple : ∀ k : ℕ, P1089755591894431951.f2 (3 * k) = 3 * k ∧ P1089755591894431951.f2 (3 * k + 1) = 3 * k + 1 ∧ P1089755591894431951.f2 (3 * k + 2) = 3 * k + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hf20
      · simpa using hf21
      · simpa using hf22
    | succ k IH =>
      obtain ⟨hk0, hk1, hk2⟩ := IH
      have s1 : P1089755591894431951.f2 (3 * k + 3) = 3 * k + 3 := by
        have h := hf2step (3 * k + 2)
        have e : 3 * k + 2 + 1 = 3 * k + 3 := by ring
        rw [e, hk2] at h
        have hm : (3 * k + 3) % 3 = 0 := by omega
        rw [hm] at h
        rw [h]
      have s2 : P1089755591894431951.f2 (3 * k + 4) = 3 * k + 4 := by
        have h := hf2step (3 * k + 3)
        have e : 3 * k + 3 + 1 = 3 * k + 4 := by ring
        rw [e, s1] at h
        have hm : (3 * k + 4) % 3 = 1 := by omega
        rw [hm] at h
        rw [h]
      have s3 : P1089755591894431951.f2 (3 * k + 5) = 3 * k + 6 := by
        have h := hf2step (3 * k + 4)
        have e : 3 * k + 4 + 1 = 3 * k + 5 := by ring
        rw [e, s2] at h
        have hm : (3 * k + 5) % 3 = 2 := by omega
        rw [hm] at h
        rw [h]
      refine ⟨?_, ?_, ?_⟩
      · have e : 3 * (k + 1) = 3 * k + 3 := by ring
        rw [e]
        exact s1
      · have e : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
        rw [e]
        exact s2
      · have e : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
        have e2 : 3 * (k + 1) + 3 = 3 * k + 6 := by ring
        rw [e, e2]
        exact s3
  have hf2mod : ∀ j : ℕ, (P1089755591894431951.f2 j) % 3 ≠ 2 := by
    intro j
    have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
    have hdiv : 3 * (j / 3) + j % 3 = j := Nat.div_add_mod j 3
    have hcases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hcases with hc | hc | hc
    · have hj : j = 3 * (j / 3) := by omega
      rw [hj, (hf2triple (j / 3)).1]
      omega
    · have hj : j = 3 * (j / 3) + 1 := by omega
      rw [hj, (hf2triple (j / 3)).2.1]
      omega
    · have hj : j = 3 * (j / 3) + 2 := by omega
      rw [hj, (hf2triple (j / 3)).2.2]
      omega
  have hf1 : ∀ n : ℕ, P1089755591894431951.f1 n = if n % 3 = 2 then 0 else 1 := by
    intro n
    by_cases hn : n % 3 = 2
    · rw [if_pos hn]
      have hnex : ¬ ∃ j, P1089755591894431951.f2 j = n := by
        rintro ⟨j, hj⟩
        have hmod := hf2mod j
        rw [hj] at hmod
        exact hmod hn
      simp only [P1089755591894431951.f1, SequenceMachineLib.memo_apply]
      rw [if_neg hnex]
    · rw [if_neg hn]
      have hex : ∃ j, P1089755591894431951.f2 j = n := by
        have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
        have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
        have hcases : n % 3 = 0 ∨ n % 3 = 1 := by omega
        rcases hcases with hc | hc
        · refine ⟨3 * (n / 3), ?_⟩
          rw [(hf2triple (n / 3)).1]
          omega
        · refine ⟨3 * (n / 3) + 1, ?_⟩
          rw [(hf2triple (n / 3)).2.1]
          omega
      simp only [P1089755591894431951.f1, SequenceMachineLib.memo_apply]
      rw [if_pos hex]
  have hastep : ∀ m : ℕ, P1089755591894431951.a (m + 1) = P1089755591894431951.a m + P1089755591894431951.f1 (m + 1) + 1 := by
    intro m
    simp only [P1089755591894431951.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hf10 : P1089755591894431951.f1 0 = 1 := by
    rw [hf1 0]
    norm_num
  have hf11 : P1089755591894431951.f1 1 = 1 := by
    rw [hf1 1]
    norm_num
  have hf12 : P1089755591894431951.f1 2 = 0 := by
    rw [hf1 2]
    norm_num
  have hf13 : P1089755591894431951.f1 3 = 1 := by
    rw [hf1 3]
    norm_num
  have ha0 : P1089755591894431951.a 0 = 1 := by
    simp only [P1089755591894431951.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    simp [hf10]
  have ha1 : P1089755591894431951.a 1 = 3 := by
    simpa [ha0, hf11] using hastep 0
  have ha2 : P1089755591894431951.a 2 = 4 := by
    simpa [ha1, hf12] using hastep 1
  have ha3 : P1089755591894431951.a 3 = 6 := by
    simpa [ha2, hf13] using hastep 2
  have ha_recZ : ∀ t : ℕ, (P1089755591894431951.a (t + 4) : ℤ) = (P1089755591894431951.a (t + 3) : ℤ) + (P1089755591894431951.a (t + 1) : ℤ) - (P1089755591894431951.a t : ℤ) := by
    intro t
    have hmod : (t + 4) % 3 = (t + 1) % 3 := by omega
    have hf : P1089755591894431951.f1 (t + 4) = P1089755591894431951.f1 (t + 1) := by
      rw [hf1 (t + 4), hf1 (t + 1), hmod]
    have h1 : P1089755591894431951.a (t + 4) = P1089755591894431951.a (t + 3) + P1089755591894431951.f1 (t + 4) + 1 := by
      have h := hastep (t + 3)
      have e : t + 3 + 1 = t + 4 := by ring
      rw [e] at h
      exact h
    have h2 := hastep t
    have h1z : (P1089755591894431951.a (t + 4) : ℤ) = (P1089755591894431951.a (t + 3) : ℤ) + (P1089755591894431951.f1 (t + 1) : ℤ) + 1 := by
      rw [hf] at h1
      exact_mod_cast h1
    have h2z : (P1089755591894431951.a (t + 1) : ℤ) = (P1089755591894431951.a t : ℤ) + (P1089755591894431951.f1 (t + 1) : ℤ) + 1 := by
      exact_mod_cast h2
    linear_combination h1z - h2z
  have hBrec : ∀ n : ℕ, 4 ≤ n → A047206.P5264832210253127635.a n = A047206.P5264832210253127635.a (n - 1) + A047206.P5264832210253127635.a (n - 3) - A047206.P5264832210253127635.a (n - 4) := by
    intro n hn
    have hlen : ([1, 3, 4, 6] : List ℤ).length ≤ n := by
      have hlen4 : ([1, 3, 4, 6] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : n - 1 < n := by omega
    have e2 : n - 3 < n := by omega
    have e3 : n - 4 < n := by omega
    simpa [A047206.P5264832210253127635.a, e1, e2, e3] using h
  have hB0 : A047206.P5264832210253127635.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047206.P5264832210253127635.a] using h
  have hB1 : A047206.P5264832210253127635.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047206.P5264832210253127635.a] using h
  have hB2 : A047206.P5264832210253127635.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047206.P5264832210253127635.a] using h
  have hB3 : A047206.P5264832210253127635.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047206.P5264832210253127635.a] using h
  have key : ∀ n : ℕ, (P1089755591894431951.a n : ℤ) = A047206.P5264832210253127635.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
        have hB := hBrec (t + 4) (by omega)
        have e1 : t + 4 - 1 = t + 3 := by omega
        have e2 : t + 4 - 3 = t + 1 := by omega
        have e3 : t + 4 - 4 = t := by omega
        rw [e1, e2, e3] at hB
        rw [ha_recZ t, hB, IH (t + 3) (by omega), IH (t + 1) (by omega), IH t (by omega)]
  rw [key n]
  simp only [A047206, Nat.add_sub_cancel]
