import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047311(n+1)-2]` -/
theorem A047322.P7166329330451319289.correct : A047322.P7166329330451319289.Spec := by
  classical
  have hB0 : A047311.P14346593823484831739.a 0 = 4 := by
    norm_num [A047311.P14346593823484831739.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047311.P14346593823484831739.a 1 = 5 := by
    norm_num [A047311.P14346593823484831739.a, SequenceMachineLib.rec_of_lt]
  have hB2 : A047311.P14346593823484831739.a 2 = 6 := by
    norm_num [A047311.P14346593823484831739.a, SequenceMachineLib.rec_of_lt]
  have hB3 : A047311.P14346593823484831739.a 3 = 11 := by
    norm_num [A047311.P14346593823484831739.a, SequenceMachineLib.rec_of_lt]
  have hD0 : A047322.P466462821680906753.a 0 = 0 := by
    norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hD1 : A047322.P466462821680906753.a 1 = 1 := by
    norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hD2 : A047322.P466462821680906753.a 2 = 5 := by
    norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hD3 : A047322.P466462821680906753.a 3 = 6 := by
    norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hD4 : A047322.P466462821680906753.a 4 = 7 := by
    norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
  have hB : ∀ n, A047311.P14346593823484831739.a n =
      4 + (n : ℤ) + 4 * ((n / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        have hle : ([4, 5, 6, 11] : List ℤ).length ≤ n := by
          simpa using hn4
        have hrec := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
        have hstep : A047311.P14346593823484831739.a n =
            A047311.P14346593823484831739.a (n - 1) +
            A047311.P14346593823484831739.a (n - 3) -
            A047311.P14346593823484831739.a (n - 4) := by
          simpa [A047311.P14346593823484831739.a,
            show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega] using hrec
        rw [hstep, ih (n - 1) (by omega), ih (n - 3) (by omega),
          ih (n - 4) (by omega)]
        omega
  have hD : ∀ n, A047322.P466462821680906753.a n =
      (n : ℤ) + 3 * (((n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hD0, hD1, hD2, hD3, hD4]
      · have hn5 : 5 ≤ n := by omega
        have hle : ([0, 1, 5, 6, 7] : List ℤ).length ≤ n := by
          simpa using hn5
        have hrec := SequenceMachineLib.rec_of_le ([0, 1, 5, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
        have hstep : A047322.P466462821680906753.a n =
            A047322.P466462821680906753.a (n - 1) +
            A047322.P466462821680906753.a (n - 4) -
            A047322.P466462821680906753.a (n - 5) := by
          simpa [A047322.P466462821680906753.a,
            show n - 1 < n by omega, show n - 4 < n by omega,
            show n - 5 < n by omega] using hrec
        rw [hstep, ih (n - 1) (by omega), ih (n - 4) (by omega),
          ih (n - 5) (by omega)]
        omega
  have hf : ∀ j, P7166329330451319289.f1 j =
      ((j + 2 + 4 * (j / 3) : ℕ) : ℤ) := by
    intro j
    simp only [P7166329330451319289.f1, SequenceMachineLib.memo_apply,
      A047311, show j + 1 - 1 = j by omega]
    rw [hB j]
    push_cast
    ring
  have hDmono : StrictMono (fun n : ℕ => n + 3 * ((n + 2) / 4)) := by
    intro a b hab
    show a + 3 * ((a + 2) / 4) < b + 3 * ((b + 2) / 4)
    omega
  have hchar : ∀ x : ℕ, (∀ j, P7166329330451319289.f1 j ≠ (x : ℤ)) ↔
      ∃ n, n + 3 * ((n + 2) / 4) = x := by
    intro x
    constructor
    · intro hp
      have h0 := hp (3 * (x / 7))
      have h1 := hp (3 * (x / 7) + 1)
      have h2 := hp (3 * (x / 7) + 2)
      rw [hf] at h0 h1 h2
      have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      refine ⟨x - 3 * ((x + 2) / 7), ?_⟩
      omega
    · rintro ⟨n, rfl⟩ j hj
      rw [hf j] at hj
      have hnat : j + 2 + 4 * (j / 3) = n + 3 * ((n + 2) / 4) := by
        exact_mod_cast hj
      omega
  have hcount : ∀ n, Nat.count
      (fun x : ℕ => ∀ j, P7166329330451319289.f1 j ≠ (x : ℤ))
      (n + 3 * ((n + 2) / 4)) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hset : Finset.filter
        (fun x : ℕ => ∀ j, P7166329330451319289.f1 j ≠ (x : ℤ))
        (Finset.range (n + 3 * ((n + 2) / 4))) =
        Finset.image (fun n : ℕ => n + 3 * ((n + 2) / 4))
          (Finset.range n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hp⟩
        obtain ⟨k, hk⟩ := (hchar x).mp hp
        refine ⟨k, ?_, hk⟩
        rw [← hk] at hxlt
        exact hDmono.lt_iff_lt.mp hxlt
      · rintro ⟨k, hk, rfl⟩
        constructor
        · exact hDmono hk
        · exact (hchar _).mpr ⟨k, rfl⟩
    rw [hset, Finset.card_image_of_injective _ hDmono.injective,
      Finset.card_range]
  have hinf : Set.Infinite
      {x : ℕ | ∀ j, P7166329330451319289.f1 j ≠ (x : ℤ)} := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hmem : (M + 1) + 3 * (((M + 1) + 2) / 4) ∈
        {x : ℕ | ∀ j, P7166329330451319289.f1 j ≠ (x : ℤ)} :=
      (hchar _).mpr ⟨M + 1, rfl⟩
    have hle := hM hmem
    omega
  have hnth : ∀ n, Nat.nth
      (fun x : ℕ => ∀ j, P7166329330451319289.f1 j ≠ (x : ℤ)) n =
      n + 3 * ((n + 2) / 4) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    obtain ⟨k, hk⟩ := (hchar _).mp hmem
    have hcnt := Nat.count_nth_of_infinite hinf n
    rw [← hk, hcount k] at hcnt
    subst hcnt
    exact hk.symm
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P7166329330451319289.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  rw [hnth n]
  simp only [A047322, hn1]
  rw [hD n]
  push_cast
  ring
