import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=4, a(1)=5` -/
theorem A047246.P11130830884144052252.correct : A047246.P11130830884144052252.Spec := by
  intro n
  classical
  have hf_step : ∀ k : ℕ, A047246.P11130830884144052252.f1 (k + 2) =
      A047246.P11130830884144052252.f1 k + 6 := by
    intro k
    have h := @SequenceMachineLib.rec_of_le ℕ _ [4, 5]
      (fun n f => f (n - 2) + 6) (k + 2) (by simp)
    simpa [A047246.P11130830884144052252.f1, show k < k + 2 by omega] using h
  have hg_step : ∀ k : ℕ, A047246.P8842605921146798613.a (k + 4) =
      A047246.P8842605921146798613.a k + 6 := by
    intro k
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 1, 2, 3]
      (fun n f => f (n - 4) + 6) (k + 4) (by simp)
    simpa [A047246.P8842605921146798613.a, show k < k + 4 by omega] using h
  have hf0 : A047246.P11130830884144052252.f1 0 = 4 := by
    simp [A047246.P11130830884144052252.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : A047246.P11130830884144052252.f1 1 = 5 := by
    simp [A047246.P11130830884144052252.f1, SequenceMachineLib.rec_of_lt]
  have hg0 : A047246.P8842605921146798613.a 0 = 0 := by
    simp [A047246.P8842605921146798613.a, SequenceMachineLib.rec_of_lt]
  have hg1 : A047246.P8842605921146798613.a 1 = 1 := by
    simp [A047246.P8842605921146798613.a, SequenceMachineLib.rec_of_lt]
  have hg2 : A047246.P8842605921146798613.a 2 = 2 := by
    simp [A047246.P8842605921146798613.a, SequenceMachineLib.rec_of_lt]
  have hg3 : A047246.P8842605921146798613.a 3 = 3 := by
    simp [A047246.P8842605921146798613.a, SequenceMachineLib.rec_of_lt]
  have hf_formula : ∀ n : ℕ,
      A047246.P11130830884144052252.f1 n = 6 * (n / 2) + 4 + n % 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · interval_cases n <;> simp [hf0, hf1]
      · have hstep : A047246.P11130830884144052252.f1 n =
            A047246.P11130830884144052252.f1 (n - 2) + 6 := by
          have h := hf_step (n - 2)
          rwa [show n - 2 + 2 = n by omega] at h
        have ih2 := ih (n - 2) (by omega)
        omega
  have hg_formula : ∀ n : ℕ,
      A047246.P8842605921146798613.a n = 6 * (n / 4) + n % 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hg0, hg1, hg2, hg3]
      · have hstep : A047246.P8842605921146798613.a n =
            A047246.P8842605921146798613.a (n - 4) + 6 := by
          have h := hg_step (n - 4)
          rwa [show n - 4 + 4 = n by omega] at h
        have ih2 := ih (n - 4) (by omega)
        omega
  have hp_iff : ∀ x : ℕ,
      (∀ j : ℕ, A047246.P11130830884144052252.f1 j ≠ x) ↔ x % 6 < 4 := by
    intro x
    constructor
    · intro hx
      by_cases h4 : x % 6 = 4
      · exfalso
        apply hx (2 * (x / 6))
        have hj := hf_formula (2 * (x / 6))
        omega
      by_cases h5 : x % 6 = 5
      · exfalso
        apply hx (2 * (x / 6) + 1)
        have hj := hf_formula (2 * (x / 6) + 1)
        omega
      have hlt6 : x % 6 < 6 := by omega
      omega
    · intro hx6 j hEq
      have hj := hf_formula j
      omega
  have hp_g : ∀ n : ℕ,
      ∀ j : ℕ, A047246.P11130830884144052252.f1 j ≠
        A047246.P8842605921146798613.a n := by
    intro n
    apply (hp_iff _).mpr
    have h := hg_formula n
    omega
  have hg_strict : StrictMono A047246.P8842605921146798613.a := by
    intro a b hab
    have ha := hg_formula a
    have hb := hg_formula b
    omega
  have hcount : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047246.P11130830884144052252.f1 j ≠ x)
        (A047246.P8842605921146798613.a n) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter
        (fun x : ℕ => ∀ j : ℕ, A047246.P11130830884144052252.f1 j ≠ x)
        (Finset.range (A047246.P8842605921146798613.a n)) =
        Finset.image A047246.P8842605921146798613.a (Finset.range n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        obtain ⟨hxlt, hpx⟩ := hx
        have hx6 : x % 6 < 4 := (hp_iff x).mp hpx
        have hk_eq : A047246.P8842605921146798613.a
            (4 * (x / 6) + x % 6) = x := by
          have hgx := hg_formula (4 * (x / 6) + x % 6)
          omega
        refine ⟨4 * (x / 6) + x % 6, ?_, hk_eq⟩
        have hlt : A047246.P8842605921146798613.a (4 * (x / 6) + x % 6) <
            A047246.P8842605921146798613.a n := by
          rw [hk_eq]
          exact hxlt
        exact hg_strict.lt_iff_lt.mp hlt
      · intro hx
        obtain ⟨k, hklt, rfl⟩ := hx
        exact ⟨hg_strict hklt, hp_g k⟩
    rw [hfilter, Finset.card_image_of_injective _ hg_strict.injective,
      Finset.card_range]
  have hn_eq : ∀ n : ℕ,
      Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047246.P11130830884144052252.f1 j ≠ x) n =
        A047246.P8842605921146798613.a n := by
    intro n
    have h1 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047246.P11130830884144052252.f1 j ≠ x)
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047246.P11130830884144052252.f1 j ≠ x)
          (A047246.P8842605921146798613.a n)) =
        A047246.P8842605921146798613.a n :=
      Nat.nth_count (hp_g n)
    rwa [hcount n] at h1
  have ha_eq : A047246.P11130830884144052252.a n =
      A047246.P8842605921146798613.a n := by
    simp only [A047246.P11130830884144052252.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hn_eq n
  rw [ha_eq]
  simp [A047246]
