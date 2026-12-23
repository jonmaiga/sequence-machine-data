import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2, a(4)=1, a(5)=1` -/
theorem A047330.P3406846174995168841.correct : A047330.P3406846174995168841.Spec := by
  intro n
  have hf0 : P3406846174995168841.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf1 : P3406846174995168841.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf2 : P3406846174995168841.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf3 : P3406846174995168841.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf4 : P3406846174995168841.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf5 : P3406846174995168841.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by norm_num)
    simpa [P3406846174995168841.f1] using h
  have hf_rec : ∀ n, 6 ≤ n →
      P3406846174995168841.f1 n =
        P3406846174995168841.f1 (n - 5) ^ P3406846174995168841.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 2, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simpa using hn)
    have h5 : n - 5 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P3406846174995168841.f1, h5, h2] using h
  have hf_form : ∀ n, 1 ≤ n → P3406846174995168841.f1 n =
      if n % 5 = 2 ∨ n % 5 = 3 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hlt : n < 6
      · interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
      · have hn6 : 6 ≤ n := by omega
        have ih5 := ih (n - 5) (by omega) (by omega)
        have ih2 := ih (n - 2) (by omega) (by omega)
        rw [hf_rec n hn6, ih5, ih2]
        rcases (show n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨
            n % 5 = 4 by omega) with hmod | hmod | hmod | hmod | hmod
        · have e5 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e5, e2, hmod]
          norm_num
        · have e5 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e5, e2, hmod]
          norm_num
        · have e5 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e5, e2, hmod]
          norm_num
        · have e5 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e5, e2, hmod]
          norm_num
        · have e5 : (n - 5) % 5 = n % 5 := by omega
          have e2 : (n - 2) % 5 = (n % 5 + 3) % 5 := by omega
          rw [e5, e2, hmod]
          norm_num
  have hf_period : ∀ n, 6 ≤ n →
      P3406846174995168841.f1 n = P3406846174995168841.f1 (n - 5) := by
    intro n hn
    rw [hf_form n (by omega), hf_form (n - 5) (by omega),
      show (n - 5) % 5 = n % 5 by omega]
  have hA_rec : ∀ n, 1 ≤ n →
      P3406846174995168841.a n =
        P3406846174995168841.a (n - 1) + P3406846174995168841.f1 n := by
    intro n hn
    have e : n - 1 + 1 = n := by omega
    simp only [P3406846174995168841.a, SequenceMachineLib.memo_apply, e]
    exact Finset.sum_range_succ _ _
  have hB_def : ∀ n,
      A047330.P14598785486968771483.a n =
        SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047330.P14598785486968771483.a]
  have hb0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hB_rec : ∀ n, 6 ≤ n →
      A047330.P14598785486968771483.a n =
        A047330.P14598785486968771483.a (n - 1) +
          A047330.P14598785486968771483.a (n - 5) -
          A047330.P14598785486968771483.a (n - 6) := by
    intro n hn
    have hlen1 : ([0, 1, 2, 2, 1, 1] : List ℤ).length ≤ n := by
      simp
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      simp
      omega
    have h := SequenceMachineLib.ogf_eq_lags ([0, 1, 2, 2, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) n hlen1 hlen2
    simp only [hB_def]
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hmain : ∀ n, (P3406846174995168841.a n : ℤ) =
      A047330.P14598785486968771483.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < 6
      · interval_cases n <;>
          simp [P3406846174995168841.a, hB_def, hb0, hb1, hb2, hb3, hb4, hb5,
            hf0, hf1, hf2, hf3, hf4, hf5, Finset.sum_range_succ]
      · have hn6 : 6 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        have hAn : (P3406846174995168841.a n : ℤ) =
            (P3406846174995168841.a (n - 1) : ℤ) +
              (P3406846174995168841.f1 n : ℤ) := by
          have hnat := hA_rec n (by omega)
          exact_mod_cast hnat
        have hA5 : (P3406846174995168841.a (n - 5) : ℤ) =
            (P3406846174995168841.a (n - 6) : ℤ) +
              (P3406846174995168841.f1 (n - 5) : ℤ) := by
          have hnat := hA_rec (n - 5) (by omega)
          have e : n - 5 - 1 = n - 6 := by omega
          rw [e] at hnat
          exact_mod_cast hnat
        have hBn := hB_rec n hn6
        have hF : (P3406846174995168841.f1 n : ℤ) =
            (P3406846174995168841.f1 (n - 5) : ℤ) := by
          exact_mod_cast hf_period n hn6
        rw [hAn, hBn, ih1, ← ih5, ← ih6, hF, hA5]
        ring
  have hfinal := hmain n
  simpa [A047330] using hfinal
