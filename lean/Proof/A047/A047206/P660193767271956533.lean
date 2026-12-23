import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[∑{d}[n, C(2, #)]]]` -/
theorem A047206.P660193767271956533.correct : A047206.P660193767271956533.Spec := by
  classical
  have hf2_zero : P660193767271956533.f2 0 = 0 := by
    simp [P660193767271956533.f2, P660193767271956533.f3]
  have hf2_pos : ∀ j : ℕ, j ≠ 0 → P660193767271956533.f2 j = 2 + (if 2 ∣ j then 1 else 0) := by
    intro j hj
    have hsum : P660193767271956533.f2 j = ∑ d ∈ Nat.divisors j, ((if d = 1 then 2 else 0) + (if d = 2 then 1 else 0)) := by
      simp only [P660193767271956533.f2, P660193767271956533.f3, SequenceMachineLib.memo_apply]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := by
        have hdvd : d ∣ j := (Nat.mem_divisors.mp hd).1
        rintro rfl
        simp at hdvd
        exact hj hdvd
      by_cases h1 : d = 1
      · subst h1
        decide
      by_cases h2 : d = 2
      · subst h2
        decide
      have hd3 : 2 < d := by omega
      rw [Nat.choose_eq_zero_of_lt hd3]
      simp [h1, h2]
    rw [hsum, Finset.sum_add_distrib]
    by_cases h2dvd : 2 ∣ j
    · have h1mem : 1 ∈ Nat.divisors j := by simp [Nat.mem_divisors, hj]
      have h2mem : 2 ∈ Nat.divisors j := by simp [Nat.mem_divisors, hj, h2dvd]
      simp [h1mem, h2mem, h2dvd]
    · have h1mem : 1 ∈ Nat.divisors j := by simp [Nat.mem_divisors, hj]
      have h2mem : 2 ∉ Nat.divisors j := by simp [Nat.mem_divisors, h2dvd]
      simp [h1mem, h2mem, h2dvd]
  have hf2_odd : ∀ m : ℕ, P660193767271956533.f2 (2 * m + 1) = 2 := by
    intro m
    have hndvd : ¬ 2 ∣ (2 * m + 1) := by
      rintro ⟨k, hk⟩
      omega
    rw [hf2_pos _ (by omega), if_neg hndvd]
  have hf2_even : ∀ m : ℕ, P660193767271956533.f2 (2 * m + 2) = 3 := by
    intro m
    have hdvd : 2 ∣ (2 * m + 2) := ⟨m + 1, by ring⟩
    rw [hf2_pos _ (by omega), if_pos hdvd]
  have hf1_succ : ∀ n : ℕ, P660193767271956533.f1 (n + 1) = P660193767271956533.f1 n + P660193767271956533.f2 (n + 1) := by
    intro n
    simp only [P660193767271956533.f1, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf1_formula : ∀ m : ℕ, P660193767271956533.f1 (2 * m) = 5 * m ∧ P660193767271956533.f1 (2 * m + 1) = 5 * m + 2 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [P660193767271956533.f1, hf2_zero]
      · have h0 : P660193767271956533.f1 0 = 0 := by simp [P660193767271956533.f1, hf2_zero]
        have h2 : P660193767271956533.f2 1 = 2 := by simpa using hf2_odd 0
        have h1 := hf1_succ 0
        simp only [Nat.zero_add] at h1
        show P660193767271956533.f1 1 = 2
        rw [h1, h0, h2]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have step1 : P660193767271956533.f1 (2 * (m + 1)) = 5 * (m + 1) := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        have ef : P660193767271956533.f2 (2 * m + 1 + 1) = 3 := hf2_even m
        rw [e, hf1_succ, ih2, ef] <;> ring
      have step2 : P660193767271956533.f1 (2 * (m + 1) + 1) = 5 * (m + 1) + 2 := by
        have e : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
        rw [e, hf1_succ, step1, hf2_odd (m + 1)] <;> ring
      exact ⟨step1, step2⟩
  have hf1_even : ∀ m : ℕ, P660193767271956533.f1 (2 * m) = 5 * m := fun m => (hf1_formula m).1
  have hf1_odd : ∀ m : ℕ, P660193767271956533.f1 (2 * m + 1) = 5 * m + 2 := fun m => (hf1_formula m).2
  have hp_iff : ∀ x : ℕ, (∀ j, P660193767271956533.f1 j ≠ x) ↔ x % 5 = 1 ∨ x % 5 = 3 ∨ x % 5 = 4 := by
    intro x
    constructor
    · intro hp
      have h0 : x % 5 ≠ 0 := by
        intro hmod
        apply hp (2 * (x / 5))
        rw [hf1_even]
        omega
      have h2mod : x % 5 ≠ 2 := by
        intro hmod
        apply hp (2 * (x / 5) + 1)
        rw [hf1_odd]
        omega
      have hlt : x % 5 < 5 := Nat.mod_lt _ (by norm_num)
      omega
    · intro hmod j hEq
      obtain ⟨m, hm⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
      rcases hm with rfl | rfl
      · rw [hf1_even] at hEq
        rcases hmod with h | h | h <;> omega
      · rw [hf1_odd] at hEq
        rcases hmod with h | h | h <;> omega
  have hinf : {x : ℕ | ∀ j, P660193767271956533.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 5 * m + 1)
    · intro a b hab
      dsimp only at hab
      omega
    · intro m
      show ∀ j, P660193767271956533.f1 j ≠ 5 * m + 1
      apply (hp_iff (5 * m + 1)).mpr
      left
      omega
  have hcount_add2 : ∀ N : ℕ, N % 5 = 1 → Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (N + 2) = Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) N + 1 := by
    intro N hN
    have h1 : (N + 1) % 5 = 2 := by omega
    rw [(show N + 2 = (N + 1) + 1 by ring), Nat.count_succ, Nat.count_succ]
    simp [hp_iff, hN, h1] <;> omega
  have hcount_add3 : ∀ N : ℕ, N % 5 = 1 → Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (N + 3) = Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) N + 2 := by
    intro N hN
    have h1 : (N + 1) % 5 = 2 := by omega
    have h2 : (N + 2) % 5 = 3 := by omega
    rw [(show N + 3 = (N + 2) + 1 by ring), Nat.count_succ, (show N + 2 = (N + 1) + 1 by ring), Nat.count_succ, Nat.count_succ]
    simp [hp_iff, hN, h1, h2] <;> omega
  have hcount_add5 : ∀ N : ℕ, N % 5 = 1 → Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (N + 5) = Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) N + 3 := by
    intro N hN
    have h1 : (N + 1) % 5 = 2 := by omega
    have h2 : (N + 2) % 5 = 3 := by omega
    have h3 : (N + 3) % 5 = 4 := by omega
    have h4 : (N + 4) % 5 = 0 := by omega
    rw [(show N + 5 = (N + 4) + 1 by ring), Nat.count_succ, (show N + 4 = (N + 3) + 1 by ring), Nat.count_succ, (show N + 3 = (N + 2) + 1 by ring), Nat.count_succ, (show N + 2 = (N + 1) + 1 by ring), Nat.count_succ, Nat.count_succ]
    simp [hp_iff, hN, h1, h2, h3, h4] <;> omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 1) = 3 * m := by
    intro m
    induction m with
    | zero =>
      rw [(show 5 * 0 + 1 = 0 + 1 by ring), Nat.count_succ]
      simp [hp_iff]
    | succ m ih =>
      rw [(show 5 * (m + 1) + 1 = (5 * m + 1) + 5 by ring), hcount_add5 _ (by omega), ih] <;> ring
  have hcount3 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 3) = 3 * m + 1 := by
    intro m
    rw [(show 5 * m + 3 = (5 * m + 1) + 2 by ring), hcount_add2 _ (by omega), hcount1] <;> ring
  have hcount4 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 4) = 3 * m + 2 := by
    intro m
    rw [(show 5 * m + 4 = (5 * m + 1) + 3 by ring), hcount_add3 _ (by omega), hcount1] <;> ring
  haveI : Infinite {x // ∀ j, P660193767271956533.f1 j ≠ x} := Set.infinite_coe_iff.mpr hinf
  have hnth1 : ∀ m : ℕ, Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (3 * m) = 5 * m + 1 := by
    intro m
    have hmem : ∀ j, P660193767271956533.f1 j ≠ 5 * m + 1 := (hp_iff (5 * m + 1)).mpr (Or.inl (by omega))
    have h : Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 1)) = 5 * m + 1 := Nat.nth_count hmem
    rw [hcount1 m] at h
    exact h
  have hnth2 : ∀ m : ℕ, Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (3 * m + 1) = 5 * m + 3 := by
    intro m
    have hmem : ∀ j, P660193767271956533.f1 j ≠ 5 * m + 3 := (hp_iff (5 * m + 3)).mpr (Or.inr (Or.inl (by omega)))
    have h : Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 3)) = 5 * m + 3 := Nat.nth_count hmem
    rw [hcount3 m] at h
    exact h
  have hnth3 : ∀ m : ℕ, Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (3 * m + 2) = 5 * m + 4 := by
    intro m
    have hmem : ∀ j, P660193767271956533.f1 j ≠ 5 * m + 4 := (hp_iff (5 * m + 4)).mpr (Or.inr (Or.inr (by omega)))
    have h : Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (Nat.count (fun x => ∀ j, P660193767271956533.f1 j ≠ x) (5 * m + 4)) = 5 * m + 4 := Nat.nth_count hmem
    rw [hcount4 m] at h
    exact h
  have hc0 : P5264832210253127635.a 0 = 1 := by
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 0 < ([1, 3, 4, 6] : List ℤ).length by norm_num)] <;> simp
  have hc1 : P5264832210253127635.a 1 = 3 := by
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 1 < ([1, 3, 4, 6] : List ℤ).length by norm_num)] <;> simp
  have hc2 : P5264832210253127635.a 2 = 4 := by
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 2 < ([1, 3, 4, 6] : List ℤ).length by norm_num)] <;> simp
  have hc3 : P5264832210253127635.a 3 = 6 := by
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 3 < ([1, 3, 4, 6] : List ℤ).length by norm_num)] <;> simp
  have hc_rec : ∀ n : ℕ, 4 ≤ n → P5264832210253127635.a n = P5264832210253127635.a (n - 1) + P5264832210253127635.a (n - 3) - P5264832210253127635.a (n - 4) := by
    intro n hn
    have hlen : ([1, 3, 4, 6] : List ℤ).length ≤ n := by simpa using hn
    simp only [P5264832210253127635.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have key : ∀ n : ℕ, (Nat.nth (fun x => ∀ j, P660193767271956533.f1 j ≠ x) n : ℤ) = P5264832210253127635.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · interval_cases n
      · have h := hnth1 0
        simp at h
        rw [h, hc0] <;> norm_num
      · have h := hnth2 0
        simp at h
        rw [h, hc1] <;> norm_num
      · have h := hnth3 0
        simp at h
        rw [h, hc2] <;> norm_num
      · have h := hnth1 1
        simp at h
        rw [h, hc3] <;> norm_num
    · have hn4le : 4 ≤ n := by omega
      rw [hc_rec n hn4le, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hmod with hcase | hcase | hcase
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 2) := ⟨n / 3 - 2, by omega⟩
        rw [(show 3 * (k + 2) - 1 = 3 * (k + 1) + 2 by omega), (show 3 * (k + 2) - 3 = 3 * (k + 1) by omega), (show 3 * (k + 2) - 4 = 3 * k + 2 by omega), hnth1 (k + 2), hnth3 (k + 1), hnth1 (k + 1), hnth3 k] <;> push_cast <;> ring
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) + 1 := ⟨n / 3 - 1, by omega⟩
        rw [(show 3 * (k + 1) + 1 - 1 = 3 * (k + 1) by omega), (show 3 * (k + 1) + 1 - 3 = 3 * k + 1 by omega), (show 3 * (k + 1) + 1 - 4 = 3 * k by omega), hnth2 (k + 1), hnth1 (k + 1), hnth2 k, hnth1 k] <;> push_cast <;> ring
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) + 2 := ⟨n / 3 - 1, by omega⟩
        rw [(show 3 * (k + 1) + 2 - 1 = 3 * (k + 1) + 1 by omega), (show 3 * (k + 1) + 2 - 3 = 3 * k + 2 by omega), (show 3 * (k + 1) + 2 - 4 = 3 * k + 1 by omega), hnth3 (k + 1), hnth2 (k + 1), hnth3 k, hnth2 k] <;> push_cast <;> ring
  intro n
  have hA : A047206 (n + 1) = P5264832210253127635.a n := rfl
  rw [hA]
  simp only [P660193767271956533.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  convert key n using 1 <;> congr <;> congr
