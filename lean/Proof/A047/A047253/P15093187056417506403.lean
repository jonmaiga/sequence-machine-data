import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[6-a(n-1)]]` with `a(0)=0` -/
theorem A047253.P15093187056417506403.correct : A047253.P15093187056417506403.Spec := by
  classical
  have hf2_zero : P15093187056417506403.f2 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := 0) (by simp)
    unfold P15093187056417506403.f2
    rw [h0]
    simp
  have hf2_succ : ∀ n, P15093187056417506403.f2 (n + 1) =
      6 - P15093187056417506403.f2 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := n + 1)
      (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P15093187056417506403.f2
    rw [hrec]
    simp
  have hf2_pair : ∀ k, P15093187056417506403.f2 (2 * k) = 0 ∧
      P15093187056417506403.f2 (2 * k + 1) = 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hf2_zero, ?_⟩
      have h := hf2_succ 0
      rw [hf2_zero] at h
      simpa using h
    | succ k ih =>
      have h1 : P15093187056417506403.f2 (2 * (k + 1)) = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hf2_succ, ih.2] <;> norm_num
      refine ⟨h1, ?_⟩
      rw [hf2_succ, h1] <;> norm_num
  have hf1_eqn : ∀ n, P15093187056417506403.f1 n =
      ∑ j ∈ Finset.range (n + 1), P15093187056417506403.f2 j := by
    intro n
    unfold P15093187056417506403.f1
    simp only [SequenceMachineLib.memo_apply]
  have hf1_succ : ∀ n, P15093187056417506403.f1 (n + 1) =
      P15093187056417506403.f1 n + P15093187056417506403.f2 (n + 1) := by
    intro n
    rw [hf1_eqn (n + 1), Finset.sum_range_succ, ← hf1_eqn n]
  have hf1_pair : ∀ k, P15093187056417506403.f1 (2 * k) = 6 * (k : ℤ) ∧
      P15093187056417506403.f1 (2 * k + 1) = 6 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      have h0 : P15093187056417506403.f1 0 = 0 := by
        rw [hf1_eqn]
        simp [hf2_zero]
      have h1 : P15093187056417506403.f1 1 = 6 := by
        rw [show (1 : ℕ) = 0 + 1 by norm_num, hf1_succ, h0]
        simpa using (hf2_pair 0).2
      refine ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      have hfirst : P15093187056417506403.f1 (2 * (k + 1)) =
          6 * (((k + 1 : ℕ)) : ℤ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hf1_succ, ih.2,
          show (2 * k + 1) + 1 = 2 * (k + 1) by ring, (hf2_pair (k + 1)).1]
        push_cast
        ring
      refine ⟨hfirst, ?_⟩
      rw [hf1_succ, hfirst, (hf2_pair (k + 1)).2]
  have hp_iff : ∀ x : ℕ, (∀ j, P15093187056417506403.f1 j ≠ (x : ℤ)) ↔
      x % 6 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h (2 * (x / 6))
      rw [(hf1_pair (x / 6)).1]
      have hx6 : 6 * (x / 6) = x := by omega
      exact_mod_cast hx6
    · intro hx j hj
      have hmult : ∃ k : ℕ, (x : ℤ) = 6 * (k : ℤ) := by
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k, ?_⟩
          have hjk : j = 2 * k := by omega
          rw [← hj, hjk, (hf1_pair k).1]
        · refine ⟨k + 1, ?_⟩
          rw [← hj, hk, (hf1_pair k).2]
          push_cast
          ring
      rcases hmult with ⟨k, hk⟩
      apply hx
      have hkx : x = 6 * k := by exact_mod_cast hk
      omega
  have hp_eq : (fun x : ℕ => ∀ j, P15093187056417506403.f1 j ≠ (x : ℤ)) =
      (fun x : ℕ => x % 6 ≠ 0) := by
    funext x
    exact propext (hp_iff x)
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q],
      p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  have hcount : ∀ N : ℕ, Nat.count (fun x : ℕ => x % 6 ≠ 0) N =
      N - (N + 5) / 6 := by
    intro N
    induction N with
    | zero =>
      simp [Nat.count]
    | succ N ih =>
      rw [Nat.count_succ, ih]
      by_cases h : N % 6 = 0 <;> simp [h] <;> omega
  intro n
  have hb_p : (fun x : ℕ => x % 6 ≠ 0) (n + (n + 5) / 5) := by
    show (n + (n + 5) / 5) % 6 ≠ 0
    omega
  have hcount_b : Nat.count (fun x : ℕ => x % 6 ≠ 0) (n + (n + 5) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => x % 6 ≠ 0) n = n + (n + 5) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => x % 6 ≠ 0) hb_p
    rw [hcount_b] at h
    exact h
  have ha_nth : P15093187056417506403.a n = n + (n + 5) / 5 := by
    have h1 : P15093187056417506403.a n =
        Nat.nth (fun x : ℕ => x % 6 ≠ 0) n := by
      simp only [P15093187056417506403.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact nth_congr hp_eq n
    rw [h1, hnth]
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = (((n + 5) / 5 : ℕ) : ℤ) := by
    have h1 : (n + 5) / 5 * 5 ≤ n + 5 := by omega
    have h2 : n + 5 < ((n + 5) / 5 + 1) * 5 := by omega
    have h1q : (((n + 5) / 5 : ℕ) : ℚ) * 5 ≤ (n : ℚ) + 5 := by
      exact_mod_cast h1
    have h2q : (n : ℚ) + 5 < ((((n + 5) / 5 : ℕ) : ℚ) + 1) * 5 := by
      exact_mod_cast h2
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact h1q
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact h2q
  rw [ha_nth]
  unfold A047253
  rw [show n + 1 - 1 = n by omega]
  unfold A047253.P308557480160559524.a
  simp only [SequenceMachineLib.memo_apply]
  rw [hfloor]
  push_cast <;> ring
