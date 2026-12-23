import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047307(2*(n+1))]` -/
theorem A047373.P2411753426344408079.correct : A047373.P2411753426344408079.Spec := by
  classical
  have hBstep : ∀ n, 5 ≤ n → A047307.P8705197779479072649.a n =
      A047307.P8705197779479072649.a (n - 1) + A047307.P8705197779479072649.a (n - 4) -
        A047307.P8705197779479072649.a (n - 5) := by
    intro n hn
    have hlen : ([3, 4, 5, 6, 10] : List ℤ).length ≤ n := by
      simp
      exact hn
    have hrec := SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) hlen
    have e1 : n - 1 < n := by omega
    have e2 : n - 4 < n := by omega
    have e3 : n - 5 < n := by omega
    simp only [A047307.P8705197779479072649.a]
    rw [hrec]
    simp [e1, e2, e3]
  have hb0 : A047307.P8705197779479072649.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show 0 < ([3, 4, 5, 6, 10] : List ℤ).length by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hb1 : A047307.P8705197779479072649.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show 1 < ([3, 4, 5, 6, 10] : List ℤ).length by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hb2 : A047307.P8705197779479072649.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show 2 < ([3, 4, 5, 6, 10] : List ℤ).length by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hb3 : A047307.P8705197779479072649.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show 3 < ([3, 4, 5, 6, 10] : List ℤ).length by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hb4 : A047307.P8705197779479072649.a 4 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 6, 10] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show 4 < ([3, 4, 5, 6, 10] : List ℤ).length by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hB : ∀ n, A047307.P8705197779479072649.a n =
      3 + (n : ℤ) + 3 * ((n / 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        rw [hBstep n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega),
          ih (n - 5) (by omega)]
        push_cast
        omega
  have hf1 : ∀ j, P2411753426344408079.f1 j =
      ((2 * j + 4 + 3 * ((2 * j + 1) / 4) : ℕ) : ℤ) := by
    intro j
    have harg : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    simp only [P2411753426344408079.f1, SequenceMachineLib.memo_apply, A047307, harg]
    rw [hB (2 * j + 1)]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1]
        have hnat : 2 * (2 * (x / 7)) + 4 + 3 * ((2 * (2 * (x / 7)) + 1) / 4) = x := by
          omega
        exact_mod_cast hnat
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1]
        have hnat : 2 * (2 * (x / 7) + 1) + 4 +
            3 * ((2 * (2 * (x / 7) + 1) + 1) / 4) = x := by omega
        exact_mod_cast hnat
    · intro h j hj
      obtain ⟨h4, h6⟩ := h
      rw [hf1] at hj
      have hnat : 2 * j + 4 + 3 * ((2 * j + 1) / 4) = x := by exact_mod_cast hj
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hdiv : (2 * (t + t) + 1) / 4 = t := by omega
        rw [ht, hdiv] at hnat
        apply h4
        omega
      · have hdiv : (2 * (2 * t + 1) + 1) / 4 = t := by omega
        rw [ht, hdiv] at hnat
        apply h6
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) m =
        m - (2 * (m / 7) + (if 4 < m % 7 then 1 else 0) +
          (if 6 < m % 7 then 1 else 0)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp]
      split_ifs <;> omega
  have hCstep : ∀ n, 5 ≤ n → A047373.P12421009453321775014.a n =
      A047373.P12421009453321775014.a (n - 5) + 7 := by
    intro n hn
    have hlen : ([0, 1, 2, 3, 5] : List ℕ).length ≤ n := by
      simp
      exact hn
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7) hlen
    have e1 : n - 5 < n := by omega
    simp only [A047373.P12421009453321775014.a]
    rw [hrec]
    simp [e1]
  have hc0 : A047373.P12421009453321775014.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7)
      (show 0 < ([0, 1, 2, 3, 5] : List ℕ).length by simp)
    simpa [A047373.P12421009453321775014.a] using h
  have hc1 : A047373.P12421009453321775014.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7)
      (show 1 < ([0, 1, 2, 3, 5] : List ℕ).length by simp)
    simpa [A047373.P12421009453321775014.a] using h
  have hc2 : A047373.P12421009453321775014.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7)
      (show 2 < ([0, 1, 2, 3, 5] : List ℕ).length by simp)
    simpa [A047373.P12421009453321775014.a] using h
  have hc3 : A047373.P12421009453321775014.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7)
      (show 3 < ([0, 1, 2, 3, 5] : List ℕ).length by simp)
    simpa [A047373.P12421009453321775014.a] using h
  have hc4 : A047373.P12421009453321775014.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 5) + 7)
      (show 4 < ([0, 1, 2, 3, 5] : List ℕ).length by simp)
    simpa [A047373.P12421009453321775014.a] using h
  have hCblock : ∀ q, ∀ r, r < 5 → A047373.P12421009453321775014.a (5 * q + r) =
      7 * q + (if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 2 else
        if r = 3 then 3 else 5) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      interval_cases r <;> norm_num [hc0, hc1, hc2, hc3, hc4]
    | succ q ih =>
      intro r hr
      have hstep := hCstep (5 * (q + 1) + r) (by omega)
      have harg : 5 * (q + 1) + r - 5 = 5 * q + r := by omega
      rw [harg, ih r hr] at hstep
      rw [hstep]
      ring
  have hC : ∀ n, A047373.P12421009453321775014.a n =
      7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
        if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) := by
    intro n
    have hdecomp : n = 5 * (n / 5) + n % 5 := by omega
    conv_lhs => rw [hdecomp]
    rw [hCblock (n / 5) (n % 5) (by omega)]
  have hCmod : ∀ n, A047373.P12421009453321775014.a n % 7 ≠ 4 ∧
      A047373.P12421009453321775014.a n % 7 ≠ 6 := by
    intro n
    rw [hC n]
    split_ifs <;> omega
  have hCcount : ∀ n,
      Nat.count (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ))
        (A047373.P12421009453321775014.a n) = n := by
    intro n
    rw [hcount (A047373.P12421009453321775014.a n), hC n]
    split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    exact (hp _).mpr ⟨by omega, by omega⟩
  intro n
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hcnt := Nat.count_nth_of_infinite hinf n
  rw [hcount] at hcnt
  obtain ⟨ht4, ht6⟩ := (hp _).mp hmem
  obtain ⟨hx4, hx6⟩ := hCmod n
  have hxcnt := hCcount n
  rw [hcount] at hxcnt
  have hAdecomp : Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n =
      7 * (Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n / 7) +
        Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 := by omega
  have hBdecomp : A047373.P12421009453321775014.a n =
      7 * (A047373.P12421009453321775014.a n / 7) +
        A047373.P12421009453321775014.a n % 7 := by omega
  have hAres : Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 = 0 ∨
      Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 = 1 ∨
      Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 = 2 ∨
      Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 = 3 ∨
      Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n % 7 = 5 := by omega
  have hBres : A047373.P12421009453321775014.a n % 7 = 0 ∨
      A047373.P12421009453321775014.a n % 7 = 1 ∨
      A047373.P12421009453321775014.a n % 7 = 2 ∨
      A047373.P12421009453321775014.a n % 7 = 3 ∨
      A047373.P12421009453321775014.a n % 7 = 5 := by omega
  have hEq : Nat.nth (fun x => ∀ j, P2411753426344408079.f1 j ≠ (x : ℤ)) n =
      A047373.P12421009453321775014.a n := by
    rcases hAres with hAr | hAr | hAr | hAr | hAr <;>
      rcases hBres with hBr | hBr | hBr | hBr | hBr <;>
      rw [hAr] at hcnt <;> rw [hBr] at hxcnt <;> split_ifs at hcnt hxcnt <;> omega
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P2411753426344408079.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047373, hn1]
  exact_mod_cast hEq
