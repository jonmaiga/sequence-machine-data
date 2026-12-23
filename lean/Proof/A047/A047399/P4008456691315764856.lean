import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=2` -/
theorem A047399.P4008456691315764856.correct : A047399.P4008456691315764856.Spec := by
  have hf_step : ∀ n : ℕ, 4 ≤ n →
      P4008456691315764856.f1 n = P4008456691315764856.f1 (n - 3) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have hlen : ([0, 3, 3, 2] : List ℕ).length ≤ n := hn
    unfold P4008456691315764856.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hB_form : ∀ k : ℕ,
      A047399.P14141221754204852956.a k =
        3 * (k : ℤ) - ((k / 3 : ℕ) : ℤ) := by
    intro k
    have hfloor : ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
      have hnat : k = 3 * (k / 3) + k % 3 := by omega
      have hkq : (k : ℚ) = 3 * ((k / 3 : ℕ) : ℚ) + ((k % 3 : ℕ) : ℚ) := by
        have h := congrArg (fun m : ℕ => (m : ℚ)) hnat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      have hmod : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      have hmodq : ((k % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod
      have hmodnn : (0 : ℚ) ≤ ((k % 3 : ℕ) : ℚ) := by
        exact_mod_cast Nat.zero_le (k % 3)
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      constructor <;> linarith
    simp only [A047399.P14141221754204852956.a, SequenceMachineLib.memo_apply, hfloor]
  have hB_step : ∀ n : ℕ, 4 ≤ n →
      A047399.P14141221754204852956.a n =
        A047399.P14141221754204852956.a (n - 1) +
        A047399.P14141221754204852956.a (n - 3) -
        A047399.P14141221754204852956.a (n - 4) := by
    intro n hn
    rw [hB_form n, hB_form (n - 1), hB_form (n - 3), hB_form (n - 4)]
    omega
  have hsum_step : ∀ k : ℕ, 1 ≤ k →
      (P4008456691315764856.a k : ℤ) =
        (P4008456691315764856.a (k - 1) : ℤ) + (P4008456691315764856.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hnat : P4008456691315764856.a k =
        P4008456691315764856.a (k - 1) + P4008456691315764856.f1 k := by
      simp only [P4008456691315764856.a, SequenceMachineLib.memo_apply, hk1]
      rw [Finset.sum_range_succ]
    rw [hnat]
    simp only [Nat.cast_add]
  have key : ∀ n : ℕ, (P4008456691315764856.a n : ℤ) =
      A047399.P14141221754204852956.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [P4008456691315764856.a, P4008456691315764856.f1, A047399.P14141221754204852956.a, hB_form, SequenceMachineLib.rec_of_lt, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hs1 := hsum_step n (by omega)
        have hs3 := hsum_step (n - 3) (by omega)
        have e43 : n - 3 - 1 = n - 4 := by omega
        rw [e43] at hs3
        have hfc : (P4008456691315764856.f1 n : ℤ) =
            (P4008456691315764856.f1 (n - 3) : ℤ) := by
          rw [hf_step n hn4]
        linarith [hs1, hs3, hfc, ih1, ih3, ih4, hB_step n hn4]
  intro n
  rw [key n]
  simp [A047399]
