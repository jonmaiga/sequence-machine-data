import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, 2*n-a(n-3)]` with `a(0)=3, a(1)=4, a(2)=2` -/
theorem A047228.P14730109876653583333.correct : A047228.P14730109876653583333.Spec := by
  have hf1eq : ∀ j : ℕ, P14730109876653583333.f1 j = j := by
    intro j
    simp [P14730109876653583333.f1]
  have hf2mod : ∀ n : ℕ,
      ((n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4) → P14730109876653583333.f2 n = (n : ℤ)) ∧
      (¬ (n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4) → P14730109876653583333.f2 n = (n : ℤ) + 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> refine ⟨?_, ?_⟩ <;> intro h <;>
          simp_all [P14730109876653583333.f2, SequenceMachineLib.rec_of_lt]
      · have hn3' : 3 ≤ n := by omega
        have hm : n - 3 < n := by omega
        have hrec : P14730109876653583333.f2 n =
            2 * (n : ℤ) - P14730109876653583333.f2 (n - 3) := by
          have hlen : ([3, 4, 2] : List ℤ).length ≤ n := by simpa using hn3'
          have h := SequenceMachineLib.rec_of_le ([3, 4, 2] : List ℤ)
            (fun n f2 => (2 * (n : ℤ)) - f2 (n - 3)) hlen
          simp [hm] at h
          exact h
        have hcast3 : (((n - 3 : ℕ)) : ℤ) = (n : ℤ) - 3 := by
          rw [Nat.cast_sub hn3']
          simp
        refine ⟨?_, ?_⟩
        · intro hg
          have hg' : ¬ ((n - 3) % 6 = 2 ∨ (n - 3) % 6 = 3 ∨ (n - 3) % 6 = 4) := by omega
          have hval := (ih (n - 3) hm).2 hg'
          rw [hrec, hval, hcast3]
          ring
        · intro hg
          have hg' : (n - 3) % 6 = 2 ∨ (n - 3) % 6 = 3 ∨ (n - 3) % 6 = 4 := by omega
          have hval := (ih (n - 3) hm).1 hg'
          rw [hrec, hval, hcast3]
          ring
  have hp_char : ∀ j : ℕ, ((P14730109876653583333.f1 j : ℤ) = P14730109876653583333.f2 j) ↔
      (j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4) := by
    intro j
    by_cases hg : (j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4)
    · rw [hf1eq j, (hf2mod j).1 hg]
      simp [hg]
    · rw [hf1eq j, (hf2mod j).2 hg]
      have hne : ¬ ((j : ℤ) = (j : ℤ) + 3) := by omega
      simp [hg, hne]
  have hp2 : ∀ k : ℕ, ((P14730109876653583333.f1 (6 * k + 2) : ℤ) =
      P14730109876653583333.f2 (6 * k + 2)) := by
    intro k
    rw [hp_char]
    have h : (6 * k + 2) % 6 = 2 := by omega
    exact Or.inl h
  have hp3 : ∀ k : ℕ, ((P14730109876653583333.f1 (6 * k + 3) : ℤ) =
      P14730109876653583333.f2 (6 * k + 3)) := by
    intro k
    rw [hp_char]
    have h : (6 * k + 3) % 6 = 3 := by omega
    exact Or.inr (Or.inl h)
  have hp4 : ∀ k : ℕ, ((P14730109876653583333.f1 (6 * k + 4) : ℤ) =
      P14730109876653583333.f2 (6 * k + 4)) := by
    intro k
    rw [hp_char]
    have h : (6 * k + 4) % 6 = 4 := by omega
    exact Or.inr (Or.inr h)
  have hpf0 : ∀ k : ℕ, ¬ ((P14730109876653583333.f1 (6 * k) : ℤ) =
      P14730109876653583333.f2 (6 * k)) := by
    intro k
    rw [hp_char]
    have h : (6 * k) % 6 = 0 := by omega
    rw [h]
    simp
  have hpf1 : ∀ k : ℕ, ¬ ((P14730109876653583333.f1 (6 * k + 1) : ℤ) =
      P14730109876653583333.f2 (6 * k + 1)) := by
    intro k
    rw [hp_char]
    have h : (6 * k + 1) % 6 = 1 := by omega
    rw [h]
    simp
  have hpf5 : ∀ k : ℕ, ¬ ((P14730109876653583333.f1 (6 * k + 5) : ℤ) =
      P14730109876653583333.f2 (6 * k + 5)) := by
    intro k
    rw [hp_char]
    have h : (6 * k + 5) % 6 = 5 := by omega
    rw [h]
    simp
  have hpf6 : ∀ k : ℕ, ¬ ((P14730109876653583333.f1 (6 * k + 6) : ℤ) =
      P14730109876653583333.f2 (6 * k + 6)) := by
    intro k
    have h := hpf0 (k + 1)
    have e : 6 * (k + 1) = 6 * k + 6 := by ring
    rwa [e] at h
  have hpf7 : ∀ k : ℕ, ¬ ((P14730109876653583333.f1 (6 * k + 7) : ℤ) =
      P14730109876653583333.f2 (6 * k + 7)) := by
    intro k
    have h := hpf1 (k + 1)
    have e : 6 * (k + 1) + 1 = 6 * k + 7 := by ring
    rwa [e] at h
  have hp0f : ¬ ((P14730109876653583333.f1 0 : ℤ) = P14730109876653583333.f2 0) := by
    rw [hp_char 0]
    simp
  have hp1f : ¬ ((P14730109876653583333.f1 1 : ℤ) = P14730109876653583333.f2 1) := by
    rw [hp_char 1]
    simp
  have hc2 : ∀ k : ℕ, Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
      P14730109876653583333.f2 j)) (6 * k + 2) = 3 * k := by
    intro k
    induction k with
    | zero =>
      show Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
        P14730109876653583333.f2 j)) ((0 + 1) + 1) = 0
      rw [Nat.count_succ, Nat.count_succ]
      simp [hp0f, hp1f]
    | succ k ih =>
      have e7 : 6 * (k + 1) + 2 = (6 * k + 7) + 1 := by ring
      have e6 : 6 * k + 7 = (6 * k + 6) + 1 := by ring
      have e5 : 6 * k + 6 = (6 * k + 5) + 1 := by ring
      have e4 : 6 * k + 5 = (6 * k + 4) + 1 := by ring
      have e3 : 6 * k + 4 = (6 * k + 3) + 1 := by ring
      have e2 : 6 * k + 3 = (6 * k + 2) + 1 := by ring
      rw [e7, Nat.count_succ, e6, Nat.count_succ, e5, Nat.count_succ, e4,
        Nat.count_succ, e3, Nat.count_succ, e2, Nat.count_succ, ih]
      simp [hp2 k, hp3 k, hp4 k, hpf5 k, hpf6 k, hpf7 k] <;> ring
  have hc3 : ∀ k : ℕ, Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
      P14730109876653583333.f2 j)) (6 * k + 3) = 3 * k + 1 := by
    intro k
    have e : 6 * k + 3 = (6 * k + 2) + 1 := by ring
    rw [e, Nat.count_succ, hc2 k]
    simp [hp2 k]
  have hc4 : ∀ k : ℕ, Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
      P14730109876653583333.f2 j)) (6 * k + 4) = 3 * k + 2 := by
    intro k
    have e : 6 * k + 4 = (6 * k + 3) + 1 := by ring
    rw [e, Nat.count_succ, hc3 k]
    simp [hp3 k]
  have hnth0 : ∀ k : ℕ, SequenceMachineLib.nth (fun j =>
      ((P14730109876653583333.f1 j : ℤ) = P14730109876653583333.f2 j)) (3 * k) = 6 * k + 2 := by
    intro k
    have h : Nat.nth (fun j => ((P14730109876653583333.f1 j : ℤ) =
        P14730109876653583333.f2 j))
        (Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
          P14730109876653583333.f2 j)) (6 * k + 2)) = 6 * k + 2 :=
      Nat.nth_count (hp2 k)
    rw [hc2 k] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hnth1 : ∀ k : ℕ, SequenceMachineLib.nth (fun j =>
      ((P14730109876653583333.f1 j : ℤ) = P14730109876653583333.f2 j)) (3 * k + 1) = 6 * k + 3 := by
    intro k
    have h : Nat.nth (fun j => ((P14730109876653583333.f1 j : ℤ) =
        P14730109876653583333.f2 j))
        (Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
          P14730109876653583333.f2 j)) (6 * k + 3)) = 6 * k + 3 :=
      Nat.nth_count (hp3 k)
    rw [hc3 k] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hnth2 : ∀ k : ℕ, SequenceMachineLib.nth (fun j =>
      ((P14730109876653583333.f1 j : ℤ) = P14730109876653583333.f2 j)) (3 * k + 2) = 6 * k + 4 := by
    intro k
    have h : Nat.nth (fun j => ((P14730109876653583333.f1 j : ℤ) =
        P14730109876653583333.f2 j))
        (Nat.count (fun j => ((P14730109876653583333.f1 j : ℤ) =
          P14730109876653583333.f2 j)) (6 * k + 4)) = 6 * k + 4 :=
      Nat.nth_count (hp4 k)
    rw [hc4 k] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have ha_nth : ∀ n : ℕ, P14730109876653583333.a n = SequenceMachineLib.nth (fun j =>
      ((P14730109876653583333.f1 j : ℤ) = P14730109876653583333.f2 j)) n := by
    intro n
    simp [P14730109876653583333.a]
  have ha : ∀ n : ℕ, (n % 3 = 0 → (P14730109876653583333.a n : ℤ) = 2 * (n : ℤ) + 2) ∧
      (n % 3 = 1 → (P14730109876653583333.a n : ℤ) = 2 * (n : ℤ) + 1) ∧
      (n % 3 = 2 → (P14730109876653583333.a n : ℤ) = 2 * (n : ℤ)) := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · intro hr
      obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
      have hnat : P14730109876653583333.a (3 * k) = 6 * k + 2 := by
        rw [ha_nth (3 * k)]
        exact hnth0 k
      rw [hnat]
      push_cast
      ring
    · intro hr
      obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      have hnat : P14730109876653583333.a (3 * k + 1) = 6 * k + 3 := by
        rw [ha_nth (3 * k + 1)]
        exact hnth1 k
      rw [hnat]
      push_cast
      ring
    · intro hr
      obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      have hnat : P14730109876653583333.a (3 * k + 2) = 6 * k + 4 := by
        rw [ha_nth (3 * k + 2)]
        exact hnth2 k
      rw [hnat]
      push_cast
      ring
  have hB : ∀ n : ℕ,
      (n % 3 = 0 → A047228.P104193079783604670.a n = 2 * (n : ℤ) + 2) ∧
      (n % 3 = 1 → A047228.P104193079783604670.a n = 2 * (n : ℤ) + 1) ∧
      (n % 3 = 2 → A047228.P104193079783604670.a n = 2 * (n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
          simp_all [A047228.P104193079783604670.a, SequenceMachineLib.rec_of_lt]
      · have hn4' : 4 ≤ n := by omega
        have hm1 : n - 1 < n := by omega
        have hm3 : n - 3 < n := by omega
        have hm4 : n - 4 < n := by omega
        have hrec : A047228.P104193079783604670.a n =
            A047228.P104193079783604670.a (n - 1) +
            A047228.P104193079783604670.a (n - 3) -
            A047228.P104193079783604670.a (n - 4) := by
          have hlen : ([2, 3, 4, 8] : List ℤ).length ≤ n := by simpa using hn4'
          have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp [hm1, hm3, hm4] at h
          exact h
        have hcast1 : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega)]
          simp
        have hcast3 : (((n - 3 : ℕ)) : ℤ) = (n : ℤ) - 3 := by
          rw [Nat.cast_sub (show 3 ≤ n by omega)]
          simp
        have hcast4 : (((n - 4 : ℕ)) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub hn4']
          simp
        refine ⟨?_, ?_, ?_⟩
        · intro hr
          have hv1 := (ih (n - 1) hm1).2.2 (show (n - 1) % 3 = 2 by omega)
          have hv3 := (ih (n - 3) hm3).1 (show (n - 3) % 3 = 0 by omega)
          have hv4 := (ih (n - 4) hm4).2.2 (show (n - 4) % 3 = 2 by omega)
          rw [hrec, hv1, hv3, hv4, hcast1, hcast3, hcast4]
          ring
        · intro hr
          have hv1 := (ih (n - 1) hm1).1 (show (n - 1) % 3 = 0 by omega)
          have hv3 := (ih (n - 3) hm3).2.1 (show (n - 3) % 3 = 1 by omega)
          have hv4 := (ih (n - 4) hm4).1 (show (n - 4) % 3 = 0 by omega)
          rw [hrec, hv1, hv3, hv4, hcast1, hcast3, hcast4]
          ring
        · intro hr
          have hv1 := (ih (n - 1) hm1).2.1 (show (n - 1) % 3 = 1 by omega)
          have hv3 := (ih (n - 3) hm3).2.2 (show (n - 3) % 3 = 2 by omega)
          have hv4 := (ih (n - 4) hm4).2.1 (show (n - 4) % 3 = 1 by omega)
          rw [hrec, hv1, hv3, hv4, hcast1, hcast3, hcast4]
          ring
  intro n
  have hA : A047228 (n + 1) = A047228.P104193079783604670.a n := by
    simp [A047228]
  rw [hA]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [(ha n).1 hm, (hB n).1 hm]
  · rw [(ha n).2.1 hm, (hB n).2.1 hm]
  · rw [(ha n).2.2 hm, (hB n).2.2 hm]
