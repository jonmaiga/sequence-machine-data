import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047313.P3739840755499926936.correct : A047313.P3739840755499926936.Spec := by
  have hf_seed0 : P3739840755499926936.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P3739840755499926936.f1] using h
  have hf_seed1 : P3739840755499926936.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P3739840755499926936.f1] using h
  have hf_seed2 : P3739840755499926936.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P3739840755499926936.f1] using h
  have hf_seed3 : P3739840755499926936.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [P3739840755499926936.f1] using h
  have hf_seed4 : P3739840755499926936.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [P3739840755499926936.f1] using h
  have hf_rec5 : ∀ k, P3739840755499926936.f1 (k + 5) =
      P3739840755499926936.f1 (k + 1) ^ P3739840755499926936.f1 (k + 3) := by
    intro k
    have e4 : k + 5 - 4 = k + 1 := by omega
    have e2 : k + 5 - 2 = k + 3 := by omega
    have hlt1 : k + 1 < k + 5 := by omega
    have hlt3 : k + 3 < k + 5 := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := k + 5) (Nat.le_add_left 5 k)
    simpa [P3739840755499926936.f1, e4, e2, hlt1, hlt3] using h
  have hf_block : ∀ k, P3739840755499926936.f1 (4 * k + 1) = 3 ∧
      P3739840755499926936.f1 (4 * k + 2) = 1 ∧
      P3739840755499926936.f1 (4 * k + 3) = 1 ∧
      P3739840755499926936.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hf_seed0, hf_seed1, hf_seed2, hf_seed3, hf_seed4]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have s5 : P3739840755499926936.f1 (4 * k + 5) = 3 := by
        have hr := hf_rec5 (4 * k)
        rw [h1, h3] at hr
        simpa using hr
      have s6 : P3739840755499926936.f1 (4 * k + 6) = 1 := by
        have hr := hf_rec5 (4 * k + 1)
        have e5 : 4 * k + 1 + 5 = 4 * k + 6 := by ring
        have e1 : 4 * k + 1 + 1 = 4 * k + 2 := by ring
        have e3 : 4 * k + 1 + 3 = 4 * k + 4 := by ring
        rw [e5, e1, e3, h2, h4] at hr
        simpa using hr
      have s7 : P3739840755499926936.f1 (4 * k + 7) = 1 := by
        have hr := hf_rec5 (4 * k + 2)
        have e5 : 4 * k + 2 + 5 = 4 * k + 7 := by ring
        have e1 : 4 * k + 2 + 1 = 4 * k + 3 := by ring
        have e3 : 4 * k + 2 + 3 = 4 * k + 5 := by ring
        rw [e5, e1, e3, h3, s5] at hr
        simpa using hr
      have s8 : P3739840755499926936.f1 (4 * k + 8) = 2 := by
        have hr := hf_rec5 (4 * k + 3)
        have e5 : 4 * k + 3 + 5 = 4 * k + 8 := by ring
        have e1 : 4 * k + 3 + 1 = 4 * k + 4 := by ring
        have e3 : 4 * k + 3 + 3 = 4 * k + 6 := by ring
        rw [e5, e1, e3, h4, s6] at hr
        simpa using hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [e]
        exact s5
      · have e : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        rw [e]
        exact s6
      · have e : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        rw [e]
        exact s7
      · have e : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
        rw [e]
        exact s8
  have hf_period : ∀ n, 5 ≤ n →
      P3739840755499926936.f1 n = P3739840755499926936.f1 (n - 4) := by
    intro n hn
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 4 := ⟨n / 4 - 1, by omega⟩
      have e : 4 * k + 4 - 4 = 4 * (k - 1) + 4 := by omega
      rw [hk, e, (hf_block k).2.2.2, (hf_block (k - 1)).2.2.2]
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      have e : 4 * k + 1 - 4 = 4 * (k - 1) + 1 := by omega
      rw [hk, e, (hf_block k).1, (hf_block (k - 1)).1]
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      have e : 4 * k + 2 - 4 = 4 * (k - 1) + 2 := by omega
      rw [hk, e, (hf_block k).2.1, (hf_block (k - 1)).2.1]
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      have e : 4 * k + 3 - 4 = 4 * (k - 1) + 3 := by omega
      rw [hk, e, (hf_block k).2.2.1, (hf_block (k - 1)).2.2.1]
  have hb_seed0 : A047313.P15827640588781624304.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by norm_num)
    simpa [A047313.P15827640588781624304.a] using h
  have hb_seed1 : A047313.P15827640588781624304.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by norm_num)
    simpa [A047313.P15827640588781624304.a] using h
  have hb_seed2 : A047313.P15827640588781624304.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by norm_num)
    simpa [A047313.P15827640588781624304.a] using h
  have hb_seed3 : A047313.P15827640588781624304.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by norm_num)
    simpa [A047313.P15827640588781624304.a] using h
  have hb_seed4 : A047313.P15827640588781624304.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by norm_num)
    simpa [A047313.P15827640588781624304.a] using h
  have hb_rec5 : ∀ k, A047313.P15827640588781624304.a (k + 5) =
      A047313.P15827640588781624304.a (k + 4) +
      A047313.P15827640588781624304.a (k + 1) -
      A047313.P15827640588781624304.a k := by
    intro k
    have e1 : k + 5 - 1 = k + 4 := by omega
    have e4 : k + 5 - 4 = k + 1 := by omega
    have e5 : k + 5 - 5 = k := by omega
    have hlt4 : k + 4 < k + 5 := by omega
    have hlt1 : k + 1 < k + 5 := by omega
    have hltk : k < k + 5 := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k + 5) (Nat.le_add_left 5 k)
    simpa [A047313.P15827640588781624304.a, e1, e4, e5, hlt4, hlt1, hltk] using h
  have hmain : ∀ n, ((∑ j ∈ Finset.range (n + 1), P3739840755499926936.f1 j : ℕ) : ℤ) =
      A047313.P15827640588781624304.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;> norm_num [Finset.sum_range_succ, hf_seed0, hf_seed1,
          hf_seed2, hf_seed3, hf_seed4, hb_seed0, hb_seed1, hb_seed2, hb_seed3, hb_seed4]
      · push_neg at hn5
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have ih4' : ((∑ j ∈ Finset.range (m + 5), P3739840755499926936.f1 j : ℕ) : ℤ) =
            A047313.P15827640588781624304.a (m + 4) := ih (m + 4) (by omega)
        have ih1' : ((∑ j ∈ Finset.range (m + 2), P3739840755499926936.f1 j : ℕ) : ℤ) =
            A047313.P15827640588781624304.a (m + 1) := ih (m + 1) (by omega)
        have ih0' : ((∑ j ∈ Finset.range (m + 1), P3739840755499926936.f1 j : ℕ) : ℤ) =
            A047313.P15827640588781624304.a m := ih m (by omega)
        have hexpand : (∑ j ∈ Finset.range (m + 5 + 1), P3739840755499926936.f1 j) =
            (∑ j ∈ Finset.range (m + 5), P3739840755499926936.f1 j) +
            P3739840755499926936.f1 (m + 5) := Finset.sum_range_succ _ _
        have hsum1 : (∑ j ∈ Finset.range (m + 2), P3739840755499926936.f1 j) =
            (∑ j ∈ Finset.range (m + 1), P3739840755499926936.f1 j) +
            P3739840755499926936.f1 (m + 1) := Finset.sum_range_succ _ _
        have hF : P3739840755499926936.f1 (m + 5) = P3739840755499926936.f1 (m + 1) := by
          have hper := hf_period (m + 5) (by omega)
          have ep : m + 5 - 4 = m + 1 := by omega
          rwa [ep] at hper
        rw [hb_rec5 m, ← ih4', ← ih1', ← ih0', hexpand, hF, hsum1]
        push_cast
        ring
  intro n
  simpa [P3739840755499926936.a, A047313, SequenceMachineLib.memo_apply] using hmain n
