import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047352(n+1)+2]` -/
theorem A047330.P3982560798796438643.correct : A047330.P3982560798796438643.Spec := by
  classical
  have hc0 : A047352.P16406665835080388334.a 0 = 0 := by
    simp only [A047352.P16406665835080388334.a, SequenceMachineLib.memo_apply]
    simp [SequenceMachineLib.rec_of_lt]
  have hc_rec : ∀ n, 1 ≤ n → A047352.P16406665835080388334.a n = 7 * ((n : ℤ) + 1) - A047352.P16406665835080388334.a (n - 1) - 12 := by
    intro n hn
    have hlen : ([0] : List ℤ).length ≤ n := by
      have h1len : ([0] : List ℤ).length = 1 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 12) (n := n) hlen
    simp only [A047352.P16406665835080388334.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp [show n - 1 < n by omega]
  have hc_form : ∀ j, A047352.P16406665835080388334.a j = 7 * ((j / 2 : ℕ) : ℤ) + 2 * ((j % 2 : ℕ) : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on
    rename_i j ih
    by_cases hj : j = 0
    · subst hj
      simp [hc0]
    · have hrec := hc_rec j (by omega)
      have ih' := ih (j - 1) (by omega)
      rw [hrec, ih']
      omega
  have hf1 : ∀ j, P3982560798796438643.f1 j = 7 * ((j / 2 : ℕ) : ℤ) + 2 * ((j % 2 : ℕ) : ℤ) + 2 := by
    intro j
    simp only [P3982560798796438643.f1, SequenceMachineLib.memo_apply, A047352, show j + 1 - 1 = j by omega, hc_form j]
  have hp : ∀ x : ℕ, (∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 4 := by
    intro x
    constructor
    · intro h
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · apply h (2 * (x / 7))
        rw [hf1]
        have hd : (2 * (x / 7)) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7)) % 2 = 0 := by omega
        rw [hd, hm]
        omega
      · apply h (2 * (x / 7) + 1)
        rw [hf1]
        have hd : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7) + 1) % 2 = 1 := by omega
        rw [hd, hm]
        omega
    · intro h j hj
      obtain ⟨h1, h2⟩ := h
      rw [hf1] at hj
      have hjN : 7 * (j / 2) + 2 * (j % 2) + 2 = x := by exact_mod_cast hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by
        have hlt := Nat.mod_lt j (show 0 < 2 by norm_num)
        omega
      rcases hj2 with hj2 | hj2 <;> omega
  have hcount : ∀ m, Nat.count (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) m = m - ((m + 4) / 7 + (m + 2) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · obtain ⟨hmp1, hmp2⟩ := (hp m).mp hm
        omega
      · have hm7 : m % 7 = 2 ∨ m % 7 = 4 := by
          by_contra hc
          push Not at hc
          exact hm ((hp m).mpr hc)
        rcases hm7 with hm7 | hm7 <;> omega
  have hinf : {x : ℕ | ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    exact (hp _).mpr (by omega)
  have hn_th : ∀ n, Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    obtain ⟨hr1, hr2⟩ := (hp _).mp hmem
    have hn5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    have ht7 : Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n % 7 = 0 ∨ Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n % 7 = 1 ∨ Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n % 7 = 3 ∨ Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n % 7 = 5 ∨ Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n % 7 = 6 := by
      have hlt := Nat.mod_lt (Nat.nth (fun x => ∀ j, P3982560798796438643.f1 j ≠ (x : ℤ)) n) (show 0 < 7 by norm_num)
      omega
    rcases hn5 with h | h | h | h | h
    · have hif : (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) = 0 := by simp [h]
      rw [hif]
      omega
    · have hif : (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) = 1 := by simp [h]
      rw [hif]
      omega
    · have hif : (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) = 3 := by simp [h]
      rw [hif]
      omega
    · have hif : (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) = 5 := by simp [h]
      rw [hif]
      omega
    · have hif : (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) = 6 := by simp [h]
      rw [hif]
      omega
  have hG_eq : ∀ n, A047330.P14598785486968771483.a n = SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047330.P14598785486968771483.a]
  have hg0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hg1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hg0]
  have hg2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hg0, hg1]
  have hg3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hg0, hg1, hg2]
  have hg4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hg0, hg1, hg2, hg3]
  have hg5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hg0, hg1, hg2, hg3, hg4]
  have hg_rec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen1 : ([0, 1, 2, 2, 1, 1] : List ℤ).length ≤ n := by
      have h6len : ([0, 1, 2, 2, 1, 1] : List ℤ).length = 6 := rfl
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      have h7len : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    simp [Finset.sum_range_succ] at h
    linarith [h]
  have hF_rec : ∀ n, 6 ≤ n → (((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6)) : ℕ) : ℤ) = (((7 * ((n - 1) / 5) + (if (n - 1) % 5 = 0 then 0 else if (n - 1) % 5 = 1 then 1 else if (n - 1) % 5 = 2 then 3 else if (n - 1) % 5 = 3 then 5 else 6)) : ℕ) : ℤ) + (((7 * ((n - 5) / 5) + (if (n - 5) % 5 = 0 then 0 else if (n - 5) % 5 = 1 then 1 else if (n - 5) % 5 = 2 then 3 else if (n - 5) % 5 = 3 then 5 else 6)) : ℕ) : ℤ) - (((7 * ((n - 6) / 5) + (if (n - 6) % 5 = 0 then 0 else if (n - 6) % 5 = 1 then 1 else if (n - 6) % 5 = 2 then 3 else if (n - 6) % 5 = 3 then 5 else 6)) : ℕ) : ℤ) := by
    intro n hn
    have hn5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    have h5 : (n - 5) % 5 = n % 5 := by omega
    have h1 : (n - 1) % 5 = (n % 5 + 4) % 5 := by omega
    have h6 : (n - 6) % 5 = (n % 5 + 4) % 5 := by omega
    rcases hn5 with h | h | h | h | h <;> simp [h, h1, h5, h6] <;> push_cast <;> omega
  have hG : ∀ n, A047330.P14598785486968771483.a n = (((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6)) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn6 : 6 ≤ n
    · have hrecG : A047330.P14598785486968771483.a n = A047330.P14598785486968771483.a (n - 1) + A047330.P14598785486968771483.a (n - 5) - A047330.P14598785486968771483.a (n - 6) := by
        have h := hg_rec n hn6
        rwa [← hG_eq n, ← hG_eq (n - 1), ← hG_eq (n - 5), ← hG_eq (n - 6)] at h
      rw [hrecG, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
      exact (hF_rec n hn6).symm
    · interval_cases n <;> simp [hG_eq, hg0, hg1, hg2, hg3, hg4, hg5]
  intro n
  simp only [P3982560798796438643.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047330, show n + 1 - 1 = n by omega]
  rw [hn_th n, hG n]
