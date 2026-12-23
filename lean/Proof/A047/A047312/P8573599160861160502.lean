import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047289(n+1), A017041(n)]` -/
theorem A047312.P8573599160861160502.correct : A047312.P8573599160861160502.Spec := by
  classical
  set FB : ℕ → ℕ := fun n => 7 * (n / 4) + (n % 4) + 3 * min (n % 4) 1 with hFBdef
  set FC : ℕ → ℕ := fun n => 7 * (n / 3) + 2 * (n % 3) + 2 * min (n % 3) 1 with hFCdef
  have hB : ∀ n, A047312.P2553062006577992457.a n = (FB n : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;> simp [A047312.P2553062006577992457.a, SequenceMachineLib.rec_of_lt, hFBdef]
    · have hrec : A047312.P2553062006577992457.a n =
          A047312.P2553062006577992457.a (n - 1) +
          A047312.P2553062006577992457.a (n - 4) -
          A047312.P2553062006577992457.a (n - 5) := by
        have h1 : n - 1 < n := by omega
        have h4 : n - 4 < n := by omega
        have h5 : n - 5 < n := by omega
        have hle : [(0 : ℤ), 4, 5, 6, 7].length ≤ n := by
          simp
          omega
        have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 4, 5, 6, 7]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
        simpa [A047312.P2553062006577992457.a, h1, h4, h5] using h
      rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      simp only [hFBdef]
      push_cast
      omega
  have hC : ∀ n, A047289.P5125561655512386469.a n = (FC n : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [A047289.P5125561655512386469.a, SequenceMachineLib.rec_of_lt, hFCdef]
    · have hrec : A047289.P5125561655512386469.a n =
          A047289.P5125561655512386469.a (n - 1) +
          A047289.P5125561655512386469.a (n - 3) -
          A047289.P5125561655512386469.a (n - 4) := by
        have h1 : n - 1 < n := by omega
        have h3 : n - 3 < n := by omega
        have h4 : n - 4 < n := by omega
        have hle : [(0 : ℤ), 4, 6, 7].length ≤ n := by
          simp
          omega
        have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 4, 6, 7]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
        simpa [A047289.P5125561655512386469.a, h1, h3, h4] using h
      rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      simp only [hFCdef]
      push_cast
      omega
  have hf1 : ∀ j, P8573599160861160502.f1 j = ((FC j : ℕ) : ℤ) := by
    intro j
    have hsub : j + 1 - 1 = j := by omega
    simp [P8573599160861160502.f1, A047289, hsub, hC]
  have hf2 : ∀ j, P8573599160861160502.f2 j = (((7 * j + 5 : ℕ)) : ℤ) := by
    intro j
    simp [P8573599160861160502.f2, A017041, A017041.P2403978402019689245.a]
  have hsucc : ∀ n, FB n < FB (n + 1) := by
    intro n
    simp only [hFBdef]
    omega
  have hgmono : StrictMono FB := by
    intro a b hab
    obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
    clear hab
    induction k with
    | zero => simpa using hsucc a
    | succ k ih =>
      rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by ring]
      exact lt_trans ih (hsucc (a + 1 + k))
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P8573599160861160502.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047312, hn1]
  set p : ℕ → Prop := fun x => (∃ j, P8573599160861160502.f1 j = (x : ℤ)) ∨
    ∃ j, P8573599160861160502.f2 j = (x : ℤ) with hpdef
  have hp_iff : ∀ x, p x ↔ ∃ m, FB m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hjx : FC j = x := by exact_mod_cast hj
        have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · refine ⟨4 * (j / 3), ?_⟩
          simp only [hFBdef, hFCdef] at hjx ⊢
          omega
        · refine ⟨4 * (j / 3) + 1, ?_⟩
          simp only [hFBdef, hFCdef] at hjx ⊢
          omega
        · refine ⟨4 * (j / 3) + 3, ?_⟩
          simp only [hFBdef, hFCdef] at hjx ⊢
          omega
      · rw [hf2 j] at hj
        have hjx : 7 * j + 5 = x := by exact_mod_cast hj
        refine ⟨4 * j + 2, ?_⟩
        simp only [hFBdef]
        omega
    · rintro ⟨m, rfl⟩
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      simp only [hpdef]
      rcases hmod with hm | hm | hm | hm
      · left
        refine ⟨3 * (m / 4), ?_⟩
        rw [hf1]
        have heq : FC (3 * (m / 4)) = FB m := by
          simp only [hFBdef, hFCdef]
          omega
        exact_mod_cast heq
      · left
        refine ⟨3 * (m / 4) + 1, ?_⟩
        rw [hf1]
        have heq : FC (3 * (m / 4) + 1) = FB m := by
          simp only [hFBdef, hFCdef]
          omega
        exact_mod_cast heq
      · right
        refine ⟨m / 4, ?_⟩
        rw [hf2]
        have heq : 7 * (m / 4) + 5 = FB m := by
          simp only [hFBdef]
          omega
        exact_mod_cast heq
      · left
        refine ⟨3 * (m / 4) + 2, ?_⟩
        rw [hf1]
        have heq : FC (3 * (m / 4) + 2) = FB m := by
          simp only [hFBdef, hFCdef]
          omega
        exact_mod_cast heq
  have hcount : Nat.count p (FB n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (FB n)) =
        (Finset.range n).image FB := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : FB n ≤ FB m := hgmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (FB n) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = FB n := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  rw [hnth]
  exact (hB n).symm
