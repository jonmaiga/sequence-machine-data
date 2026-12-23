import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n-1)/3+n]+n` -/
theorem A047298.P478114944362758307.correct : A047298.P478114944362758307.Spec := by
  intro n
  have hp : ∀ j : ℕ, ((n : ℚ) < P478114944362758307.f1 j) ↔ 3 * n + 1 < 4 * j := by
    intro j
    simp only [P478114944362758307.f1, SequenceMachineLib.memo_apply]
    push_cast
    constructor
    · intro h
      have h' : (3 : ℚ) * (n : ℚ) + 1 < 4 * (j : ℚ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (3 : ℚ) * (n : ℚ) + 1 < 4 * (j : ℚ) := by exact_mod_cast h
      linarith
  have hcan : (n : ℚ) < P478114944362758307.f1 ((3 * n + 1) / 4 + 1) := by
    rw [hp]
    omega
  have hmin : ∀ j : ℕ, j < (3 * n + 1) / 4 + 1 → ¬ ((n : ℚ) < P478114944362758307.f1 j) := by
    intro j hj hmem
    rw [hp] at hmem
    omega
  have hgt : ∀ N : ℕ, ∃ j ∈ {j | (n : ℚ) < P478114944362758307.f1 j}, N < j := by
    intro N
    refine ⟨N + ((3 * n + 1) / 4 + 1) + 1, ?_, by omega⟩
    have hmem : (n : ℚ) < P478114944362758307.f1 (N + ((3 * n + 1) / 4 + 1) + 1) := by
      rw [hp]
      omega
    exact hmem
  have hsub : Set.Ici ((3 * n + 1) / 4 + 1) ⊆ {j | (n : ℚ) < P478114944362758307.f1 j} := by
    intro j hj
    have hj' : (3 * n + 1) / 4 + 1 ≤ j := hj
    have hmem : (n : ℚ) < P478114944362758307.f1 j := by
      rw [hp]
      omega
    exact hmem
  have hinf : {j | (n : ℚ) < P478114944362758307.f1 j}.Infinite := by
    first
    | exact Set.infinite_of_forall_exists_gt hgt
    | exact Set.Infinite.mono hsub Set.infinite_Ici
    | exact Set.infinite_Ici.mono hsub
    | exact Set.Ici_infinite.mono hsub
  have hmem_nth : (n : ℚ) < P478114944362758307.f1 (Nat.nth (fun j => (n : ℚ) < P478114944362758307.f1 j) 0) := by
    first
    | exact Nat.nth_mem_of_infinite hinf 0
    | exact Nat.nth_mem_of_infinite hinf _
    | exact Nat.nth_mem hinf 0
    | apply Nat.nth_mem_of_infinite hinf
  have hmono : Monotone (Nat.nth (fun j => (n : ℚ) < P478114944362758307.f1 j)) := by
    first
    | exact (Nat.nth_strictMono_of_infinite hinf).monotone
    | exact (Nat.strictMono_nth_of_infinite hinf).monotone
    | exact StrictMono.monotone (Nat.nth_strictMono_of_infinite hinf)
    | exact (Nat.nth_strictMono hinf).monotone
    | exact Nat.nth_monotone_of_infinite hinf
    | exact fun hab => Nat.nth_le_nth_of_infinite hinf hab
  have hex : ∃ k, Nat.nth (fun j => (n : ℚ) < P478114944362758307.f1 j) k = (3 * n + 1) / 4 + 1 := by
    first
    | exact ⟨Nat.count (fun j => (n : ℚ) < P478114944362758307.f1 j) ((3 * n + 1) / 4 + 1), Nat.nth_count hcan⟩
    | exact ⟨_, Nat.nth_count hcan⟩
    | exact (Nat.mem_range_nth_of_infinite hinf).mpr hcan
    | exact (Nat.mem_range_nth hinf).mpr hcan
    | exact Nat.range_nth_of_infinite hinf ▸ hcan
    | exact Nat.range_nth hinf ▸ hcan
  have hnth : Nat.nth (fun j => (n : ℚ) < P478114944362758307.f1 j) 0 = (3 * n + 1) / 4 + 1 := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := hex
      rw [← hk]
      exact hmono (Nat.zero_le k)
    · by_contra hlt
      have hlt' : Nat.nth (fun j => (n : ℚ) < P478114944362758307.f1 j) 0 < (3 * n + 1) / 4 + 1 := by omega
      exact hmin _ hlt' hmem_nth
  have hy1 : 7 * (n : ℤ) + 2 ≤ 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ := by
    have h := Int.le_ceil ((7 * (n : ℚ) + 2) / 2)
    have h2 : ((7 * (n : ℤ) + 2 : ℤ) : ℚ) ≤ ((2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hy2 : 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ ≤ 7 * (n : ℤ) + 3 := by
    have h := Int.ceil_lt_add_one ((7 * (n : ℚ) + 2) / 2)
    have h2 : ((2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) < (((7 * (n : ℤ) + 4) : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ < 7 * (n : ℤ) + 4 := by exact_mod_cast h2
    omega
  have hd1 : 4 * (((3 * n + 1) / 4 : ℕ) : ℤ) ≤ 3 * (n : ℤ) + 1 := by
    have h : 4 * ((3 * n + 1) / 4) ≤ 3 * n + 1 := by omega
    exact_mod_cast h
  have hd2 : 3 * (n : ℤ) + 1 < 4 * ((((3 * n + 1) / 4 : ℕ) : ℤ) + 1) := by
    have h : 3 * n + 1 < 4 * (((3 * n + 1) / 4) + 1) := by omega
    exact_mod_cast h
  have hzdef : (((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) = (n : ℤ) + (((3 * n + 1) / 4 : ℕ) : ℤ) + 1 := by
    push_cast
    ring
  have hz_low : 2 * (((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) - 2 < ⌈(7 * (n : ℚ) + 2) / 2⌉ := by omega
  have hz_high : ⌈(7 * (n : ℚ) + 2) / 2⌉ ≤ 2 * (((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) := by omega
  have houter : ⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) / 2⌉ = (((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) := by
    apply le_antisymm
    · rw [Int.ceil_le]
      have hc : (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) ≤ 2 * ((((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) : ℚ) := by exact_mod_cast hz_high
      push_cast at hc
      push_cast
      linarith
    · have hlt : (((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) - 1 < ⌈((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) / 2⌉ := by
        rw [Int.lt_ceil]
        have hc : 2 * ((((3 * n + 1) / 4 + 1 + n : ℕ) : ℤ) : ℚ) - 2 < (⌈(7 * (n : ℚ) + 2) / 2⌉ : ℚ) := by exact_mod_cast hz_low
        push_cast at hc
        push_cast
        linarith
      omega
  simp only [P478114944362758307.a, A047298, A047298.P550719812268701662.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq]
  first
  | rw [hnth]
  | simp only [hnth]
  exact houter.symm
