import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(2, n)]+n+1+n` -/
theorem A047398.P5293985904155949879.correct : A047398.P5293985904155949879.Spec := by
  have hf : ∀ j : ℕ, P5293985904155949879.f1 j = 4 * (j / 4) + 2 + j % 2 := by
    intro j
    show Nat.lor 2 j = 4 * (j / 4) + 2 + j % 2
    apply Nat.eq_of_testBit_eq
    intro i
    show (2 ||| j).testBit i = (4 * (j / 4) + 2 + j % 2).testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      have h2 : Nat.testBit 2 0 = false := by decide
      have hjmod : j % 2 = (4 * (j / 4) + 2 + j % 2) % 2 := by omega
      have htestj : Nat.testBit j 0 = Nat.testBit (j % 2) 0 := by
        have h := Nat.testBit_mod_two_pow j 1 0
        simpa using h.symm
      have htestR : Nat.testBit (4 * (j / 4) + 2 + j % 2) 0 =
          Nat.testBit ((4 * (j / 4) + 2 + j % 2) % 2) 0 := by
        have h := Nat.testBit_mod_two_pow (4 * (j / 4) + 2 + j % 2) 1 0
        simpa using h.symm
      rw [h2, Bool.false_or, htestj, htestR, ← hjmod]
    · by_cases hi1 : i = 1
      · subst hi1
        have h2 : Nat.testBit 2 1 = true := by decide
        have hR : Nat.testBit (4 * (j / 4) + 2 + j % 2) 1 = true := by
          rw [Nat.testBit_succ]
          have hd : (4 * (j / 4) + 2 + j % 2) / 2 = 2 * (j / 4) + 1 := by omega
          rw [hd]
          have hmod : Nat.testBit (2 * (j / 4) + 1) 0 =
              Nat.testBit ((2 * (j / 4) + 1) % 2) 0 := by
            have h := Nat.testBit_mod_two_pow (2 * (j / 4) + 1) 1 0
            simpa using h.symm
          have hm : (2 * (j / 4) + 1) % 2 = 1 := by omega
          rw [hmod, hm]
          decide
        rw [h2, hR]
        simp
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
        have h2 : Nat.testBit 2 (i' + 2) = false := by
          have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i' + 2) (by omega)
          simpa using hh
        have hd : (4 * (j / 4) + 2 + j % 2) / 2 / 2 = j / 2 / 2 := by omega
        rw [h2, Bool.false_or]
        simp only [Nat.testBit_succ]
        rw [hd]
  have hpred : ∀ j : ℕ, (∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j) ↔
      (j % 4 = 0 ∨ j % 4 = 1) := by
    intro j
    constructor
    · intro hj
      have hlt : j % 4 < 2 := by
        by_contra hcon
        push_neg at hcon
        have hcases : j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hcases with hm | hm
        · have h1 := hj (j - 1) (by omega)
          rw [hf (j - 1), hf j] at h1
          omega
        · have h1 := hj (j - 2) (by omega)
          rw [hf (j - 2), hf j] at h1
          omega
      omega
    · intro hj l hl
      rw [hf l, hf j]
      omega
  have hg_spec : ∀ i : ℕ, ∀ l < 4 * (i / 2) + i % 2,
      P5293985904155949879.f1 l < P5293985904155949879.f1 (4 * (i / 2) + i % 2) := by
    intro i
    exact (hpred (4 * (i / 2) + i % 2)).mpr (by omega)
  have hg_lt : ∀ i n : ℕ, (4 * (i / 2) + i % 2 < 4 * (n / 2) + n % 2) ↔ i < n := by
    intro i n
    omega
  have hg_inj : Function.Injective (fun i : ℕ => 4 * (i / 2) + i % 2) := by
    intro a b h
    have h' : 4 * (a / 2) + a % 2 = 4 * (b / 2) + b % 2 := h
    omega
  have hg_char : ∀ j : ℕ, (j % 4 = 0 ∨ j % 4 = 1) ↔
      ∃ i : ℕ, j = 4 * (i / 2) + i % 2 := by
    intro j
    constructor
    · intro hj
      rcases hj with hm | hm
      · refine ⟨2 * (j / 4), ?_⟩
        omega
      · refine ⟨2 * (j / 4) + 1, ?_⟩
        omega
    · rintro ⟨i, rfl⟩
      omega
  have hpinf : ({j : ℕ | ∀ l < j,
      P5293985904155949879.f1 l < P5293985904155949879.f1 j}).Infinite := by
    refine Set.infinite_of_injOn_mapsTo (s := (Set.univ : Set ℕ))
      (t := {j : ℕ | ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j})
      (f := fun n : ℕ => 4 * n) ?_ ?_ ?_
    · intro a _ b _ hab
      have hab' : 4 * a = 4 * b := hab
      omega
    · intro n _
      show ∀ l < 4 * n, P5293985904155949879.f1 l < P5293985904155949879.f1 (4 * n)
      exact (hpred (4 * n)).mpr (by omega)
    · exact Set.infinite_univ
  have hcount_strict : ∀ {x y : ℕ}, x < y →
      (∀ l < x, P5293985904155949879.f1 l < P5293985904155949879.f1 x) →
      Nat.count (fun j : ℕ => ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j) x <
        Nat.count (fun j : ℕ => ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j) y := by
    intro x y hxy hx
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
      exact ⟨by omega, hz.2⟩
    · intro hsub
      have hxmem : x ∈ Finset.filter (fun j : ℕ => ∀ l < j,
          P5293985904155949879.f1 l < P5293985904155949879.f1 j) (Finset.range y) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hxy, hx⟩
      have hxmem' := hsub hxmem
      simp only [Finset.mem_filter, Finset.mem_range] at hxmem'
      exact (lt_irrefl x) hxmem'.1
  have hcount_g : ∀ n : ℕ,
      Nat.count (fun j : ℕ => ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j)
        (4 * (n / 2) + n % 2) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter (fun j : ℕ => ∀ l < j,
        P5293985904155949879.f1 l < P5293985904155949879.f1 j)
        (Finset.range (4 * (n / 2) + n % 2)) =
        Finset.image (fun i : ℕ => 4 * (i / 2) + i % 2) (Finset.range n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hjlt, hjp⟩
        obtain ⟨i, rfl⟩ := (hg_char j).mp ((hpred j).mp hjp)
        exact ⟨i, (hg_lt i n).mp hjlt, rfl⟩
      · rintro ⟨i, hin, rfl⟩
        exact ⟨(hg_lt i n).mpr hin, hg_spec i⟩
    rw [hfilter, Finset.card_image_of_injOn hg_inj.injOn, Finset.card_range]
  have hnth : ∀ n : ℕ, Nat.nth (fun j : ℕ => ∀ l < j,
      P5293985904155949879.f1 l < P5293985904155949879.f1 j) n =
      4 * (n / 2) + n % 2 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hpinf n
    have hcntN := Nat.count_nth_of_infinite hpinf n
    have hcntG := hcount_g n
    have hspecG := hg_spec n
    have heqcount : Nat.count (fun j : ℕ => ∀ l < j,
        P5293985904155949879.f1 l < P5293985904155949879.f1 j)
        (Nat.nth (fun j : ℕ => ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j) n) =
        Nat.count (fun j : ℕ => ∀ l < j, P5293985904155949879.f1 l < P5293985904155949879.f1 j)
        (4 * (n / 2) + n % 2) := by
      rw [hcntN, hcntG]
    rcases lt_trichotomy (Nat.nth (fun j : ℕ => ∀ l < j,
      P5293985904155949879.f1 l < P5293985904155949879.f1 j) n)
      (4 * (n / 2) + n % 2) with h | h | h
    · have hlt := hcount_strict h hmem
      omega
    · exact h
    · have hlt := hcount_strict h hspecG
      omega
  intro n
  have haexp : P5293985904155949879.a n =
      P5293985904155949879.f1 (Nat.nth (fun j : ℕ => ∀ l < j,
        P5293985904155949879.f1 l < P5293985904155949879.f1 j) n) + (n + 1) + n := by
    simp only [P5293985904155949879.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hgdiv : (4 * (n / 2) + n % 2) / 4 = n / 2 := by omega
  have hgmod : (4 * (n / 2) + n % 2) % 2 = n % 2 := by omega
  have hanat : P5293985904155949879.a n + 2 = 4 * (n + 1) + (n + 1) % 2 := by
    rw [haexp, hnth n, hf (4 * (n / 2) + n % 2), hgdiv, hgmod]
    omega
  have hA : A047398 (n + 1) = ((4 * (n + 1) + (n + 1) % 2 : ℕ) : ℤ) - 2 := by
    simp [A047398, P3880250006736175098.a]
  rw [hA]
  have hcast : (P5293985904155949879.a n : ℤ) + 2 =
      ((4 * (n + 1) + (n + 1) % 2 : ℕ) : ℤ) := by
    exact_mod_cast hanat
  omega
