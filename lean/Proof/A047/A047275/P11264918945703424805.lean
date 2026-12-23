import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-a(n-1)*a(n-2)]` with `a(0)=0, a(1)=1, a(2)=5` -/
theorem A047275.P11264918945703424805.correct : A047275.P11264918945703424805.Spec := by
  intro n
  have hf0 : P11264918945703424805.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P11264918945703424805.f1] using h
  have hf1 : P11264918945703424805.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P11264918945703424805.f1] using h
  have hf2 : P11264918945703424805.f1 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P11264918945703424805.f1] using h
  have hf_rec : ∀ m, 3 ≤ m →
      P11264918945703424805.f1 m =
        6 - P11264918945703424805.f1 (m - 1) * P11264918945703424805.f1 (m - 2) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h2 : m - 2 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := m) (by simp; omega)
    simpa [P11264918945703424805.f1, h1, h2] using h
  have hf3 : P11264918945703424805.f1 3 = 1 := by
    have h := hf_rec 3 (by norm_num)
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, hf2, hf1] at h
    norm_num at h
    exact h
  have hb0 : A047275.P5945346147382635457.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047275.P5945346147382635457.a] using h
  have hb1 : A047275.P5945346147382635457.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047275.P5945346147382635457.a] using h
  have hb2 : A047275.P5945346147382635457.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047275.P5945346147382635457.a] using h
  have hb3 : A047275.P5945346147382635457.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047275.P5945346147382635457.a] using h
  have hb_rec : ∀ m, 4 ≤ m →
      A047275.P5945346147382635457.a m =
        A047275.P5945346147382635457.a (m - 1) +
          A047275.P5945346147382635457.a (m - 3) -
            A047275.P5945346147382635457.a (m - 4) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simp; omega)
    simpa [A047275.P5945346147382635457.a, h1, h3, h4] using h
  have hf_period : ∀ k,
      P11264918945703424805.f1 (3 * k + 1) = 1 ∧
      P11264918945703424805.f1 (3 * k + 2) = 5 ∧
      P11264918945703424805.f1 (3 * k + 3) = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hf1
      · simpa using hf2
      · simpa using hf3
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have ha : P11264918945703424805.f1 (3 * (k + 1) + 1) = 1 := by
        have h := hf_rec (3 * (k + 1) + 1) (by omega)
        rw [show 3 * (k + 1) + 1 - 1 = 3 * k + 3 by omega,
          show 3 * (k + 1) + 1 - 2 = 3 * k + 2 by omega, h3, h2] at h
        norm_num at h
        exact h
      have hb : P11264918945703424805.f1 (3 * (k + 1) + 2) = 5 := by
        have h := hf_rec (3 * (k + 1) + 2) (by omega)
        rw [show 3 * (k + 1) + 2 - 1 = 3 * (k + 1) + 1 by omega,
          show 3 * (k + 1) + 2 - 2 = 3 * k + 3 by omega, ha, h3] at h
        norm_num at h
        exact h
      have hc : P11264918945703424805.f1 (3 * (k + 1) + 3) = 1 := by
        have h := hf_rec (3 * (k + 1) + 3) (by omega)
        rw [show 3 * (k + 1) + 3 - 1 = 3 * (k + 1) + 2 by omega,
          show 3 * (k + 1) + 3 - 2 = 3 * (k + 1) + 1 by omega, hb, ha] at h
        norm_num at h
        exact h
      exact ⟨ha, hb, hc⟩
  have hb_period : ∀ k,
      A047275.P5945346147382635457.a (3 * k) = 7 * (k : ℤ) ∧
      A047275.P5945346147382635457.a (3 * k + 1) = 7 * (k : ℤ) + 1 ∧
      A047275.P5945346147382635457.a (3 * k + 2) = 7 * (k : ℤ) + 6 ∧
      A047275.P5945346147382635457.a (3 * k + 3) = 7 * (k : ℤ) + 7 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
    | succ k ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have ha : A047275.P5945346147382635457.a (3 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by omega, h3]
        push_cast
        ring
      have hb1' : A047275.P5945346147382635457.a (3 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hb_rec (3 * (k + 1) + 1) (by omega)
        rw [show 3 * (k + 1) + 1 - 1 = 3 * (k + 1) by omega,
          show 3 * (k + 1) + 1 - 3 = 3 * k + 1 by omega,
          show 3 * (k + 1) + 1 - 4 = 3 * k by omega, ha, h1, h0] at h
        rw [h]
        push_cast
        ring
      have hb2' : A047275.P5945346147382635457.a (3 * (k + 1) + 2) =
          7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        have h := hb_rec (3 * (k + 1) + 2) (by omega)
        rw [show 3 * (k + 1) + 2 - 1 = 3 * (k + 1) + 1 by omega,
          show 3 * (k + 1) + 2 - 3 = 3 * k + 2 by omega,
          show 3 * (k + 1) + 2 - 4 = 3 * k + 1 by omega, hb1', h2, h1] at h
        rw [h]
        push_cast
        ring
      have hb3' : A047275.P5945346147382635457.a (3 * (k + 1) + 3) =
          7 * ((k + 1 : ℕ) : ℤ) + 7 := by
        have h := hb_rec (3 * (k + 1) + 3) (by omega)
        rw [show 3 * (k + 1) + 3 - 1 = 3 * (k + 1) + 2 by omega,
          show 3 * (k + 1) + 3 - 3 = 3 * (k + 1) by omega,
          show 3 * (k + 1) + 3 - 4 = 3 * k + 2 by omega, hb2', ha, h2] at h
        rw [h]
        push_cast
        ring
      exact ⟨ha, hb1', hb2', hb3'⟩
  have hsum_period : ∀ k,
      (∑ j ∈ Finset.range (3 * k + 1), P11264918945703424805.f1 j) = 7 * (k : ℤ) ∧
      (∑ j ∈ Finset.range (3 * k + 2), P11264918945703424805.f1 j) = 7 * (k : ℤ) + 1 ∧
      (∑ j ∈ Finset.range (3 * k + 3), P11264918945703424805.f1 j) = 7 * (k : ℤ) + 6 ∧
      (∑ j ∈ Finset.range (3 * k + 4), P11264918945703424805.f1 j) = 7 * (k : ℤ) + 7 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hf0]
      · simp [Finset.sum_range_succ, hf0, hf1]
      · simp [Finset.sum_range_succ, hf0, hf1, hf2]
      · simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
    | succ k ih =>
      obtain ⟨hA, hB, hC, hD⟩ := ih
      have ha_sum : (∑ j ∈ Finset.range (3 * (k + 1) + 1),
          P11264918945703424805.f1 j) = 7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 3 * (k + 1) + 1 = 3 * k + 4 by omega, hD]
        push_cast
        ring
      have hb_sum : (∑ j ∈ Finset.range (3 * (k + 1) + 2),
          P11264918945703424805.f1 j) = 7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by omega,
          Finset.sum_range_succ, ha_sum, (hf_period (k + 1)).1]
      have hc_sum : (∑ j ∈ Finset.range (3 * (k + 1) + 3),
          P11264918945703424805.f1 j) = 7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [show 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 by omega,
          Finset.sum_range_succ, hb_sum, (hf_period (k + 1)).2.1]
        push_cast
        ring
      have hd_sum : (∑ j ∈ Finset.range (3 * (k + 1) + 4),
          P11264918945703424805.f1 j) = 7 * ((k + 1 : ℕ) : ℤ) + 7 := by
        rw [show 3 * (k + 1) + 4 = (3 * (k + 1) + 3) + 1 by omega,
          Finset.sum_range_succ, hc_sum, (hf_period (k + 1)).2.2]
        push_cast
        ring
      exact ⟨ha_sum, hb_sum, hc_sum, hd_sum⟩
  simp only [P11264918945703424805.a, A047275, SequenceMachineLib.memo_apply]
  rw [show n + 1 - 1 = n by omega]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with hm | hm | hm
  · have hn : n = 3 * (n / 3) := by omega
    rw [hn, (hsum_period (n / 3)).1, (hb_period (n / 3)).1]
  · have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn, (hsum_period (n / 3)).2.1, (hb_period (n / 3)).2.1]
  · have hn : n = 3 * (n / 3) + 2 := by omega
    rw [hn, (hsum_period (n / 3)).2.2.1, (hb_period (n / 3)).2.2.1]
