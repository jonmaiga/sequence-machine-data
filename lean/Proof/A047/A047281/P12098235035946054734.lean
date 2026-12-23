import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=1` -/
theorem A047281.P12098235035946054734.correct : A047281.P12098235035946054734.Spec := by
  unfold P12098235035946054734.Spec
  have hf0 : P12098235035946054734.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ) (fun n f1 => f1 (n - 3)) (show (0 : ℕ) < ([0, 3, 3, 1] : List ℕ).length by decide)
    unfold P12098235035946054734.f1
    exact h
  have hf1 : P12098235035946054734.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ) (fun n f1 => f1 (n - 3)) (show (1 : ℕ) < ([0, 3, 3, 1] : List ℕ).length by decide)
    unfold P12098235035946054734.f1
    exact h
  have hf2 : P12098235035946054734.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ) (fun n f1 => f1 (n - 3)) (show (2 : ℕ) < ([0, 3, 3, 1] : List ℕ).length by decide)
    unfold P12098235035946054734.f1
    exact h
  have hf_3 : P12098235035946054734.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 3, 1] : List ℕ) (fun n f1 => f1 (n - 3)) (show (3 : ℕ) < ([0, 3, 3, 1] : List ℕ).length by decide)
    unfold P12098235035946054734.f1
    exact h
  have hstep : ∀ n : ℕ, 4 ≤ n → P12098235035946054734.f1 n = P12098235035946054734.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 3, 3, 1] : List ℕ) (fun n f1 => f1 (n - 3)) (show ([0, 3, 3, 1] : List ℕ).length ≤ n by simpa using hn)
    simp [show n - 3 < n by omega] at h
    exact h
  have hf3 : ∀ n : ℕ, (1 ≤ n → P12098235035946054734.f1 n = if n % 3 = 0 then 1 else 3) ∧ (1 ≤ n + 1 → P12098235035946054734.f1 (n + 1) = if (n + 1) % 3 = 0 then 1 else 3) ∧ (1 ≤ n + 2 → P12098235035946054734.f1 (n + 2) = if (n + 2) % 3 = 0 then 1 else 3) := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro h
          exact absurd h (by omega)
        · intro _
          show P12098235035946054734.f1 1 = if (1 : ℕ) % 3 = 0 then 1 else 3
          rw [hf1]
          norm_num
        · intro _
          show P12098235035946054734.f1 2 = if (2 : ℕ) % 3 = 0 then 1 else 3
          rw [hf2]
          norm_num
    | succ n ih =>
        refine ⟨ih.2.1, ih.2.2, ?_⟩
        intro _
        by_cases hn : n = 0
        · subst hn
          show P12098235035946054734.f1 3 = if (3 : ℕ) % 3 = 0 then 1 else 3
          rw [hf_3]
          norm_num
        · have hn1 : 1 ≤ n := by omega
          have hfn := ih.1 hn1
          have hmod : (n + 3) % 3 = n % 3 := by omega
          have hstep' := hstep (n + 3) (by omega)
          rw [show n + 1 + 2 = n + 3 by omega, hstep', show n + 3 - 3 = n by omega, hfn, hmod]
  have hf : ∀ n : ℕ, 1 ≤ n → P12098235035946054734.f1 n = if n % 3 = 0 then 1 else 3 := fun n hn => (hf3 n).1 hn
  have hsum : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P12098235035946054734.f1 j : ℕ) : ℤ) = 3 * (n : ℤ) - 2 * ((n / 3 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_one, hf0]
    | succ n ih =>
        have hfval := hf (n + 1) (by omega)
        rw [Finset.sum_range_succ, Nat.cast_add, ih, hfval]
        by_cases hm : (n + 1) % 3 = 0
        · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
          rw [if_pos hm, hdiv]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          ring
        · have hdiv : (n + 1) / 3 = n / 3 := by omega
          rw [if_neg hm, hdiv]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          ring
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h1 : (n / 3) * 3 ≤ n := by omega
      exact_mod_cast h1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h2 : n < ((n / 3) + 1) * 3 := by omega
      exact_mod_cast h2
  intro n
  have ha : ((P12098235035946054734.a n : ℕ) : ℤ) = ((∑ j ∈ Finset.range (n + 1), P12098235035946054734.f1 j : ℕ) : ℤ) := by
    simp [P12098235035946054734.a]
  rw [ha, hsum n]
  simp only [A047281, A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]
  rw [hfloor n]
