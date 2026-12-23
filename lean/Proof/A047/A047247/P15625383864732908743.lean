import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `filter[2*n, gcd(5, #)]-n` -/
theorem A047247.P15625383864732908743.correct : A047247.P15625383864732908743.Spec := by
  unfold A047247.P15625383864732908743.Spec
  have hb0 : A047247.P1831666042334594370.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have hb1 : A047247.P1831666042334594370.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have hb2 : A047247.P1831666042334594370.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have hb3 : A047247.P1831666042334594370.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have hb_step : ∀ k : ℕ, 4 ≤ k →
      A047247.P1831666042334594370.a k =
        A047247.P1831666042334594370.a (k - 4) + 6 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := k) (by simpa using hk)
    simp only [A047247.P1831666042334594370.a]
    rw [h]
    simp [show k - 4 < k by omega]
  have hb_formula : ∀ k : ℕ,
      A047247.P1831666042334594370.a k = k + 2 + 2 * (k / 4) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 4
    · interval_cases k <;> simp [hb0, hb1, hb2, hb3]
    · have hk4 : 4 ≤ k := by omega
      rw [hb_step k hk4, ih (k - 4) (by omega)]
      omega
  intro n
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hn_int : (n : ℤ) = 4 * (q : ℤ) + (r : ℤ) := by
    exact_mod_cast hn
  have hf1 : ∀ j : ℕ, P15625383864732908743.f1 j = 2 * j := by
    intro j
    simp only [P15625383864732908743.f1, SequenceMachineLib.memo_apply]
  have hiff : ∀ j : ℕ, Nat.gcd 5 (P15625383864732908743.f1 j) = 1 ↔
      j % 5 ≠ 0 := by
    intro j
    rw [hf1 j]
    have hp5 : Nat.Prime 5 := by norm_num
    have hg_cases : Nat.gcd 5 (2 * j) = 1 ∨ Nat.gcd 5 (2 * j) = 5 := by
      have hdvd : Nat.gcd 5 (2 * j) ∣ 5 := Nat.gcd_dvd_left _ _
      exact hp5.eq_one_or_self_of_dvd _ hdvd
    constructor
    · intro hg hjmod
      have h5j : 5 ∣ j := Nat.dvd_of_mod_eq_zero hjmod
      have h5 : 5 ∣ 2 * j := dvd_mul_of_dvd_right h5j 2
      have hd : 5 ∣ Nat.gcd 5 (2 * j) := Nat.dvd_gcd (dvd_refl 5) h5
      rw [hg] at hd
      norm_num at hd
    · intro hjmod
      rcases hg_cases with hg | hg
      · exact hg
      · exfalso
        have hd : Nat.gcd 5 (2 * j) ∣ 2 * j := Nat.gcd_dvd_right _ _
        rw [hg] at hd
        omega
  have hcount : Nat.count (fun j => j % 5 ≠ 0) (5 * q + r + 1) = n := by
    have hfilterQ : (Finset.range (5 * q + r + 1)).filter (fun j => j % 5 = 0) =
        (Finset.range (q + 1)).image (fun k => 5 * k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hjlt, hjmod⟩
        exact ⟨j / 5, by omega, by omega⟩
      · rintro ⟨k, hklt, rfl⟩
        exact ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun k : ℕ => 5 * k) (↑(Finset.range (q + 1))) := by
      intro x _ y _ h
      have h' : 5 * x = 5 * y := h
      omega
    have hcardQ : ((Finset.range (5 * q + r + 1)).filter
        (fun j => j % 5 = 0)).card = q + 1 := by
      rw [hfilterQ, Finset.card_image_of_injOn hinj, Finset.card_range]
    have hfilterP : (Finset.range (5 * q + r + 1)).filter
        (fun j => j % 5 ≠ 0) =
        Finset.range (5 * q + r + 1) \
          (Finset.range (5 * q + r + 1)).filter (fun j => j % 5 = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 h.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hmod => h2 ⟨h1, hmod⟩⟩
    rw [Nat.count_eq_card_filter_range, hfilterP,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range, hcardQ]
    omega
  have hnth_val : Nat.nth (fun j => j % 5 ≠ 0) n = 5 * q + r + 1 := by
    have hp : (5 * q + r + 1) % 5 ≠ 0 := by omega
    have h : Nat.nth (fun j => j % 5 ≠ 0)
        (Nat.count (fun j => j % 5 ≠ 0) (5 * q + r + 1)) =
        5 * q + r + 1 := Nat.nth_count hp
    rw [hcount] at h
    exact h
  have hnth_congr : Nat.nth
      (fun j => Nat.gcd 5 (P15625383864732908743.f1 j) = 1) n =
      Nat.nth (fun j => j % 5 ≠ 0) n := by
    first
      | exact congrFun (Nat.nth_congr hiff) n
      | (apply Nat.nth_congr; intro j; exact hiff j)
      | simp only [hiff]
  have hL : P15625383864732908743.a n = 6 * (q : ℤ) + (r : ℤ) + 2 := by
    simp only [P15625383864732908743.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth_congr, hnth_val, hf1 (5 * q + r + 1)]
    push_cast
    omega
  have hR : A047247 (n + 1) = 6 * (q : ℤ) + (r : ℤ) + 2 := by
    have hdiv : n / 4 = q := by
      rw [hn]
      omega
    simp only [A047247, Nat.add_sub_cancel]
    rw [hb_formula n, hdiv]
    push_cast
    omega
  rw [hL, hR]
