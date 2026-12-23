import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val((n+2)²+1, 5)]` -/
theorem A047202.P4129649652001725625.correct : A047202.P4129649652001725625.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 5 ∣ l → 0 < SequenceMachineLib.valuation l 5 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hdvd_iff : ∀ j : ℕ, (5 ∣ (j + 2) ^ 2 + 1) ↔ j % 5 = 0 ∨ j % 5 = 1 := by
    intro j
    obtain ⟨q, r, hrj, hrlt⟩ : ∃ q r, j = 5 * q + r ∧ r < 5 :=
      ⟨j / 5, j % 5, by omega, Nat.mod_lt j (show 0 < 5 by norm_num)⟩
    subst hrj
    have hmod : (5 * q + r) % 5 = r := by omega
    rw [hmod]
    interval_cases r
    · constructor
      · intro _
        exact Or.inl rfl
      · intro _
        exact ⟨5 * q ^ 2 + 4 * q + 1, by ring⟩
    · constructor
      · intro _
        exact Or.inr rfl
      · intro _
        exact ⟨5 * q ^ 2 + 6 * q + 2, by ring⟩
    · constructor
      · intro hd
        exfalso
        obtain ⟨c, hc⟩ := hd
        ring_nf at hc
        omega
      · intro h
        rcases h with h | h <;> norm_num at h
    · constructor
      · intro hd
        exfalso
        obtain ⟨c, hc⟩ := hd
        ring_nf at hc
        omega
      · intro h
        rcases h with h | h <;> norm_num at h
    · constructor
      · intro hd
        exfalso
        obtain ⟨c, hc⟩ := hd
        ring_nf at hc
        omega
      · intro h
        rcases h with h | h <;> norm_num at h
  have hP : ∀ j : ℕ, (P4129649652001725625.f1 j = P4129649652001725625.f2 j) ↔
      j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
    intro j
    have hf1 : P4129649652001725625.f1 j = 0 := by
      simp [P4129649652001725625.f1]
    have hf2 : P4129649652001725625.f2 j = SequenceMachineLib.valuation ((j + 2) ^ 2 + 1) 5 := by
      simp [P4129649652001725625.f2]
    rw [hf1, hf2]
    constructor
    · intro h
      have hnot : ¬ 5 ∣ (j + 2) ^ 2 + 1 := by
        intro hd
        have hpos := hv_pos _ (by omega) hd
        omega
      have hm5 : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
        have hlt := Nat.mod_lt j (show 0 < 5 by norm_num)
        omega
      rcases hm5 with hm | hm | hm | hm | hm
      · exfalso
        exact hnot ((hdvd_iff j).mpr (Or.inl hm))
      · exfalso
        exact hnot ((hdvd_iff j).mpr (Or.inr hm))
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hm)
    · intro hgood
      have hnot : ¬ 5 ∣ (j + 2) ^ 2 + 1 := by
        intro hd
        have hbadd := (hdvd_iff j).mp hd
        rcases hbadd with hb | hb <;> rcases hgood with hg | hg | hg <;> omega
      have hv := hv0 _ hnot
      simp [hv]
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P4129649652001725625.f1 j = P4129649652001725625.f2 j) m =
      3 * (m / 5) + (m % 5 - 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm : m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := (hP m).mp hif
        omega
      · have hm : m % 5 = 0 ∨ m % 5 = 1 := by
          have hlt := Nat.mod_lt m (show 0 < 5 by norm_num)
          have hne : ¬ (m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) := by
            intro hg
            exact hif ((hP m).mpr hg)
          omega
        omega
  have hm_good_mod : (n + 2 * (n / 3) + 2) % 5 = 2 ∨ (n + 2 * (n / 3) + 2) % 5 = 3 ∨
      (n + 2 * (n / 3) + 2) % 5 = 4 := by
    have hs : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hs with hs | hs | hs <;> omega
  have hcount_n : Nat.count (fun j => P4129649652001725625.f1 j = P4129649652001725625.f2 j)
      (n + 2 * (n / 3) + 2) = n := by
    have hs : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rw [hcountP]
    rcases hs with hs | hs | hs <;> omega
  have hnthP : Nat.nth (fun j => P4129649652001725625.f1 j = P4129649652001725625.f2 j) n =
      n + 2 * (n / 3) + 2 := by
    have hnth_count : Nat.nth (fun j => P4129649652001725625.f1 j = P4129649652001725625.f2 j)
        (Nat.count (fun j => P4129649652001725625.f1 j = P4129649652001725625.f2 j)
          (n + 2 * (n / 3) + 2)) = n + 2 * (n / 3) + 2 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hb : ∀ n, A047202.P12705462691346672858.a n =
      ((n + 2 * (n / 3) + 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;>
          norm_num [A047202.P12705462691346672858.a, SequenceMachineLib.rec_of_lt,
            SequenceMachineLib.rec, SequenceMachineLib.recWF]
      · have hn4' : 4 ≤ n := by omega
        have hrec : A047202.P12705462691346672858.a n =
            A047202.P12705462691346672858.a (n - 1) +
            A047202.P12705462691346672858.a (n - 3) -
            A047202.P12705462691346672858.a (n - 4) := by
          have hle : ([2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using hn4'
          have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
          simp only [A047202.P12705462691346672858.a]
          rw [h]
          simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
          omega
        rcases h3 with h3 | h3 | h3 <;> omega
  simp only [P4129649652001725625.a, A047202, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP]
  exact (hb n).symm
