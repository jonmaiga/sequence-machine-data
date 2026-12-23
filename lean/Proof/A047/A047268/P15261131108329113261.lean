import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=2` -/
theorem A047268.P15261131108329113261.correct : A047268.P15261131108329113261.Spec := by
  show ∀ n, (P15261131108329113261.a n : ℤ) = A047268 (n + 1)
  have hf0 : P15261131108329113261.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 3, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P15261131108329113261.f1] using h
  have hf1 : P15261131108329113261.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 3, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P15261131108329113261.f1] using h
  have hf2 : P15261131108329113261.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 3, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P15261131108329113261.f1] using h
  have hf3 : P15261131108329113261.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 3, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P15261131108329113261.f1] using h
  have hstep : ∀ n, 4 ≤ n →
      P15261131108329113261.f1 n =
        SequenceMachineLib.digitalRoot (P15261131108329113261.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([1, 1, 3, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 1, 3, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P15261131108329113261.f1, hlt] using h
  have hf : ∀ n, P15261131108329113261.f1 n = 1 ∨
      P15261131108329113261.f1 n = 2 ∨ P15261131108329113261.f1 n = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hstep n hn]
          rcases ih (n - 3) (by omega) with h | h | h <;> rw [h] <;>
            norm_num [SequenceMachineLib.digitalRoot]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · rw [hf0]; exact Or.inl rfl
          · rw [hf1]; exact Or.inl rfl
          · rw [hf2]; exact Or.inr (Or.inr rfl)
          · rw [hf3]; exact Or.inr (Or.inl rfl)
  have hdr : ∀ n, SequenceMachineLib.digitalRoot (P15261131108329113261.f1 n : ℤ) =
      P15261131108329113261.f1 n := by
    intro n
    rcases hf n with h | h | h <;> rw [h] <;>
      norm_num [SequenceMachineLib.digitalRoot]
  have hfstep3 : ∀ m, P15261131108329113261.f1 (m + 4) = P15261131108329113261.f1 (m + 1) := by
    intro m
    have h := hstep (m + 4) (by omega)
    have e : m + 4 - 3 = m + 1 := by omega
    rw [e, hdr (m + 1)] at h
    exact h
  have ha : ∀ n, P15261131108329113261.a n =
      ∑ j ∈ Finset.range (n + 1), P15261131108329113261.f1 j := by
    intro n
    simp [P15261131108329113261.a]
  have hastep : ∀ k, P15261131108329113261.a (k + 1) =
      P15261131108329113261.a k + P15261131108329113261.f1 (k + 1) := by
    intro k
    have h1 := ha (k + 1)
    have h2 := ha k
    rw [Finset.sum_range_succ] at h1
    omega
  have ha0 : P15261131108329113261.a 0 = 1 := by
    norm_num [ha, Finset.sum_range_succ, hf0]
  have ha1 : P15261131108329113261.a 1 = 2 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P15261131108329113261.a 2 = 5 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P15261131108329113261.a 3 = 7 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hb0 : A047268.P1846918975062122750.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047268.P1846918975062122750.a] using h
  have hb1 : A047268.P1846918975062122750.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047268.P1846918975062122750.a] using h
  have hb2 : A047268.P1846918975062122750.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047268.P1846918975062122750.a] using h
  have hb3 : A047268.P1846918975062122750.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047268.P1846918975062122750.a] using h
  have hbstep : ∀ n, 4 ≤ n →
      A047268.P1846918975062122750.a n =
        A047268.P1846918975062122750.a (n - 1) +
          A047268.P1846918975062122750.a (n - 3) -
          A047268.P1846918975062122750.a (n - 4) := by
    intro n hn
    have hlen : ([1, 2, 5, 7] : List ℤ).length ≤ n := by simpa using hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simpa [A047268.P1846918975062122750.a, h1, h2, h3] using h
  have hb_eq : ∀ n, A047268 (n + 1) = A047268.P1846918975062122750.a n := by
    intro n
    simp [A047268]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 4 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih3 := ih (m + 3) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        rw [hb_eq (m + 3)] at ih3
        rw [hb_eq (m + 1)] at ih1
        rw [hb_eq m] at ih0
        have hb := hbstep (m + 4) (by omega)
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        rw [e1, e2, e3] at hb
        rw [hb_eq (m + 4), hb, ← ih3, ← ih1, ← ih0]
        have hnat1 := hastep (m + 3)
        have hnat2 := hastep m
        have e4 : m + 3 + 1 = m + 4 := by omega
        rw [e4] at hnat1
        have hf43 := hfstep3 m
        have hnat : P15261131108329113261.a (m + 4) + P15261131108329113261.a m =
            P15261131108329113261.a (m + 3) + P15261131108329113261.a (m + 1) := by omega
        have hcast : (P15261131108329113261.a (m + 4) : ℤ) +
            (P15261131108329113261.a m : ℤ) =
            (P15261131108329113261.a (m + 3) : ℤ) +
              (P15261131108329113261.a (m + 1) : ℤ) := by
          exact_mod_cast hnat
        omega
      · have hn4 : n < 4 := by omega
        interval_cases n
        · rw [hb_eq 0, hb0, ha0]; norm_num
        · rw [hb_eq 1, hb1, ha1]; norm_num
        · rw [hb_eq 2, hb2, ha2]; norm_num
        · rw [hb_eq 3, hb3, ha3]; norm_num
