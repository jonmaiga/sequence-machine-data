import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047364(n+1)]` -/
theorem A047279.P6481986894739915482.correct : A047279.P6481986894739915482.Spec := by
  classical
  set Bn : ℕ → ℕ := fun j => 7 * (j / 3) + (j % 3) + 3 with hBn
  set An : ℕ → ℕ := fun n => 7 * (n / 4) + (n % 4) + (if n % 4 = 3 then 3 else 0) with hAn
  set pp : ℕ → Prop := fun x : ℕ => ∀ j, P6481986894739915482.f1 j ≠ (x : ℤ) with hpp
  have hBrec : ∀ n, 4 ≤ n → A047364.P6091633767157942556.a n =
      A047364.P6091633767157942556.a (n - 1) +
      A047364.P6091633767157942556.a (n - 3) -
      A047364.P6091633767157942556.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [A047364.P6091633767157942556.a, show n - 1 < n by omega,
      show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hArec : ∀ n, 5 ≤ n → A047279.P18291416891113894150.a n =
      A047279.P18291416891113894150.a (n - 1) +
      A047279.P18291416891113894150.a (n - 4) -
      A047279.P18291416891113894150.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    simpa [A047279.P18291416891113894150.a, show n - 1 < n by omega,
      show n - 4 < n by omega, show n - 5 < n by omega] using h
  have hB0 : A047364.P6091633767157942556.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hB1 : A047364.P6091633767157942556.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hB2 : A047364.P6091633767157942556.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hB3 : A047364.P6091633767157942556.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047364.P6091633767157942556.a] using h
  have hA0 : A047279.P18291416891113894150.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047279.P18291416891113894150.a] using h
  have hA1 : A047279.P18291416891113894150.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047279.P18291416891113894150.a] using h
  have hA2 : A047279.P18291416891113894150.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047279.P18291416891113894150.a] using h
  have hA3 : A047279.P18291416891113894150.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047279.P18291416891113894150.a] using h
  have hA4 : A047279.P18291416891113894150.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047279.P18291416891113894150.a] using h
  have hBform : ∀ n, A047364.P6091633767157942556.a n = (Bn n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hBn, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        rw [hBrec n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        simp only [hBn]
        push_cast
        omega
  have hAform : ∀ n, A047279.P18291416891113894150.a n = (An n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hAn, hA0, hA1, hA2, hA3, hA4]
      · have hn5 : 5 ≤ n := by omega
        rw [hArec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        simp only [hAn]
        push_cast
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr <;> split_ifs <;> omega
  have hf1 : ∀ j, P6481986894739915482.f1 j = (Bn j : ℤ) := by
    intro j
    have hj : j + 1 - 1 = j := by omega
    simp only [P6481986894739915482.f1, SequenceMachineLib.memo_apply, A047364, hj]
    exact hBform j
  have hmodB : ∀ j, (Bn j) % 7 = 3 ∨ (Bn j) % 7 = 4 ∨ (Bn j) % 7 = 5 := by
    intro j
    simp only [hBn]
    omega
  have hmodA : ∀ n, (An n) % 7 = 0 ∨ (An n) % 7 = 1 ∨ (An n) % 7 = 2 ∨ (An n) % 7 = 6 := by
    intro n
    simp only [hAn]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> split_ifs <;> omega
  have hp_iff : ∀ x : ℕ, pp x ↔ (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hx
      have hx' : ∀ j, P6481986894739915482.f1 j ≠ (x : ℤ) := by
        simpa only [hpp] using hx
      by_contra hcon
      push Not at hcon
      have hx7 : x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by omega
      rcases hx7 with hx7 | hx7 | hx7
      · have hBj : Bn (3 * (x / 7)) = x := by
          simp only [hBn]
          omega
        have hne := hx' (3 * (x / 7))
        rw [hf1, hBj] at hne
        exact hne rfl
      · have hBj : Bn (3 * (x / 7) + 1) = x := by
          simp only [hBn]
          omega
        have hne := hx' (3 * (x / 7) + 1)
        rw [hf1, hBj] at hne
        exact hne rfl
      · have hBj : Bn (3 * (x / 7) + 2) = x := by
          simp only [hBn]
          omega
        have hne := hx' (3 * (x / 7) + 2)
        rw [hf1, hBj] at hne
        exact hne rfl
    · intro hx
      simp only [hpp]
      intro j heq
      rw [hf1] at heq
      have hnat : Bn j = x := by exact_mod_cast heq
      have hm := hmodB j
      rw [hnat] at hm
      omega
  have hcountform : ∀ m, Nat.count pp m =
      4 * (m / 7) + (if m % 7 ≤ 3 then m % 7 else 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpm := hp_iff m
      simp only [Nat.count_succ, ih, hpm]
      split_ifs <;> omega
  have hcountAn : ∀ n, Nat.count pp (An n) = n := by
    intro n
    rw [hcountform]
    simp only [hAn]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> split_ifs <;> omega
  have hpAn : ∀ n, pp (An n) := by
    intro n
    rw [hp_iff]
    exact hmodA n
  have count_mono_pp : ∀ {a b : ℕ}, a ≤ b → Nat.count pp a ≤ Nat.count pp b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have e : a + (d + 1) = (a + d) + 1 := by omega
      rw [e, Nat.count_succ]
      by_cases hpa : pp (a + d)
      · simp [hpa]
        omega
      · simp [hpa]
        omega
  have count_unique_pp : ∀ {a b : ℕ}, pp a → pp b →
      Nat.count pp a = Nat.count pp b → a = b := by
    intro a b ha hb heq
    rcases lt_trichotomy a b with h | h | h
    · exfalso
      have hle := count_mono_pp (show a + 1 ≤ b by omega)
      rw [Nat.count_succ] at hle
      simp [ha] at hle
      omega
    · exact h
    · exfalso
      have hle := count_mono_pp (show b + 1 ≤ a by omega)
      rw [Nat.count_succ] at hle
      simp [hb] at hle
      omega
  have hAn_inj : Function.Injective An := by
    intro a b hab
    have h := congrArg (Nat.count pp) hab
    rw [hcountAn a, hcountAn b] at h
    exact h
  have hpinf : (Set.ofPred pp).Infinite := by
    refine (Set.infinite_range_of_injective hAn_inj).mono ?_
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact hpAn n
  have hnthAn : ∀ n, Nat.nth pp n = An n := by
    intro n
    have hmem : pp (Nat.nth pp n) := by
      first
        | exact Nat.nth_mem_of_infinite hpinf n
        | exact Nat.nth_mem hpinf n
        | exact?
    have hcount : Nat.count pp (Nat.nth pp n) = n := by
      first
        | exact Nat.count_nth_of_infinite hpinf n
        | exact Nat.count_nth hpinf n
        | exact?
    exact count_unique_pp hmem (hpAn n) (by rw [hcount, hcountAn n])
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P6481986894739915482.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047279, hn1]
  have hcast : ((Nat.nth (fun x : ℕ => ∀ j, P6481986894739915482.f1 j ≠ (x : ℤ)) n : ℤ)) =
      (An n : ℤ) := by
    exact_mod_cast hnthAn n
  rw [hcast]
  exact (hAform n).symm
