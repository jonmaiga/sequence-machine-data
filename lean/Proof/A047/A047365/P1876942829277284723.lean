import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047365.P1876942829277284723.correct : A047365.P1876942829277284723.Spec := by
  intro n
  have hf0 : P1876942829277284723.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by decide)
    simpa [P1876942829277284723.f1] using h
  have hf1 : P1876942829277284723.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by decide)
    simpa [P1876942829277284723.f1] using h
  have hf2 : P1876942829277284723.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by decide)
    simpa [P1876942829277284723.f1] using h
  have hf3 : P1876942829277284723.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by decide)
    simpa [P1876942829277284723.f1] using h
  have hf4 : P1876942829277284723.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by decide)
    simpa [P1876942829277284723.f1] using h
  have hc0 : A047365.P9698596822571819951.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hc1 : A047365.P9698596822571819951.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hc2 : A047365.P9698596822571819951.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hc3 : A047365.P9698596822571819951.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hc4 : A047365.P9698596822571819951.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047365.P9698596822571819951.a] using h
  have hf_rec : ∀ n, 5 ≤ n → P1876942829277284723.f1 n =
      P1876942829277284723.f1 (n - 4) ^ P1876942829277284723.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by simpa using hn)
    have h1 : n - 4 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [P1876942829277284723.f1, h1, h2] using h
  have hc_rec : ∀ n, 5 ≤ n → A047365.P9698596822571819951.a n =
      A047365.P9698596822571819951.a (n - 1) +
      A047365.P9698596822571819951.a (n - 4) -
      A047365.P9698596822571819951.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simpa [A047365.P9698596822571819951.a, h1, h2, h3] using h
  have hgroup : ∀ k, P1876942829277284723.f1 (4 * k + 1) = 3 ∧
      P1876942829277284723.f1 (4 * k + 2) = 1 ∧
      P1876942829277284723.f1 (4 * k + 3) = 1 ∧
      P1876942829277284723.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hf1
      · simpa using hf2
      · simpa using hf3
      · simpa using hf4
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have ha1 : P1876942829277284723.f1 (4 * k + 5) = 3 := by
        have hr := hf_rec (4 * k + 5) (by omega)
        have e1 : 4 * k + 5 - 4 = 4 * k + 1 := by omega
        have e2 : 4 * k + 5 - 2 = 4 * k + 3 := by omega
        rw [e1, e2, h1, h3] at hr
        simpa using hr
      have ha2 : P1876942829277284723.f1 (4 * k + 6) = 1 := by
        have hr := hf_rec (4 * k + 6) (by omega)
        have e1 : 4 * k + 6 - 4 = 4 * k + 2 := by omega
        have e2 : 4 * k + 6 - 2 = 4 * k + 4 := by omega
        rw [e1, e2, h2, h4] at hr
        simpa using hr
      have ha3 : P1876942829277284723.f1 (4 * k + 7) = 1 := by
        have hr := hf_rec (4 * k + 7) (by omega)
        have e1 : 4 * k + 7 - 4 = 4 * k + 3 := by omega
        have e2 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
        rw [e1, e2, h3, ha1] at hr
        simpa using hr
      have ha4 : P1876942829277284723.f1 (4 * k + 8) = 2 := by
        have hr := hf_rec (4 * k + 8) (by omega)
        have e1 : 4 * k + 8 - 4 = 4 * k + 4 := by omega
        have e2 : 4 * k + 8 - 2 = 4 * k + 6 := by omega
        rw [e1, e2, h4, ha2] at hr
        simpa using hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · have eg : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [eg]
        exact ha1
      · have eg : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        rw [eg]
        exact ha2
      · have eg : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        rw [eg]
        exact ha3
      · have eg : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
        rw [eg]
        exact ha4
  have hper : ∀ m, 1 ≤ m →
      P1876942829277284723.f1 (m + 4) = P1876942829277284723.f1 m := by
    intro m hm
    set k := (m - 1) / 4 with hk
    have hr : (m - 1) % 4 = 0 ∨ (m - 1) % 4 = 1 ∨
        (m - 1) % 4 = 2 ∨ (m - 1) % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hm_eq : m = 4 * k + 1 := by omega
      have hm4 : m + 4 = 4 * (k + 1) + 1 := by omega
      rw [hm4, hm_eq, (hgroup (k + 1)).1, (hgroup k).1]
    · have hm_eq : m = 4 * k + 2 := by omega
      have hm4 : m + 4 = 4 * (k + 1) + 2 := by omega
      rw [hm4, hm_eq, (hgroup (k + 1)).2.1, (hgroup k).2.1]
    · have hm_eq : m = 4 * k + 3 := by omega
      have hm4 : m + 4 = 4 * (k + 1) + 3 := by omega
      rw [hm4, hm_eq, (hgroup (k + 1)).2.2.1, (hgroup k).2.2.1]
    · have hm_eq : m = 4 * k + 4 := by omega
      have hm4 : m + 4 = 4 * (k + 1) + 4 := by omega
      rw [hm4, hm_eq, (hgroup (k + 1)).2.2.2, (hgroup k).2.2.2]
  have hA : ∀ m, 1 ≤ m → P1876942829277284723.a m =
      P1876942829277284723.a (m - 1) + P1876942829277284723.f1 m := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [P1876942829277284723.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (fun j => P1876942829277284723.f1 j) (k + 1)]
  have hmain : ∀ n, (P1876942829277284723.a n : ℤ) =
      A047365.P9698596822571819951.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [P1876942829277284723.a,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          hf0, hf1, hf2, hf3, hf4, hc0, hc1, hc2, hc3, hc4]
      · have hn5 : 5 ≤ n := by omega
        have hFn : P1876942829277284723.f1 n =
            P1876942829277284723.f1 (n - 4) := by
          have hp := hper (n - 4) (by omega)
          have e : n - 4 + 4 = n := by omega
          rw [e] at hp
          exact hp
        have hFnZ : (P1876942829277284723.f1 n : ℤ) =
            (P1876942829277284723.f1 (n - 4) : ℤ) := by
          exact_mod_cast hFn
        have hAn : (P1876942829277284723.a n : ℤ) =
            (P1876942829277284723.a (n - 1) : ℤ) +
            (P1876942829277284723.f1 n : ℤ) := by
          have hnat := hA n (by omega)
          exact_mod_cast hnat
        have hA4 : (P1876942829277284723.a (n - 4) : ℤ) =
            (P1876942829277284723.a (n - 5) : ℤ) +
            (P1876942829277284723.f1 (n - 4) : ℤ) := by
          have hnat := hA (n - 4) (by omega)
          have e : n - 4 - 1 = n - 5 := by omega
          rw [e] at hnat
          exact_mod_cast hnat
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hcn := hc_rec n hn5
        rw [hAn, hcn, ← ih1, ← ih4, ← ih5, hFnZ, hA4]
        ring
  have hna := hmain n
  simpa [A047365] using hna
