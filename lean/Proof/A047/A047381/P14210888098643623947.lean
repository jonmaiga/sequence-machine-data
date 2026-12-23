import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[record[xor(3, n)]-ceil(n/2)]` -/
theorem A047381.P14210888098643623947.correct : A047381.P14210888098643623947.Spec := by
  classical
  have hf2 : ∀ j, P14210888098643623947.f2 j = Nat.xor 3 j := by
    intro j
    simp [P14210888098643623947.f2]
  have hxor : ∀ t : ℕ, Nat.xor 3 t = 4 * (t / 4) + (3 - t % 4) := by
    intro t
    have he : Nat.xor 3 t = (3 ^^^ t) := rfl
    have hdiv : (3 ^^^ t) / 4 = t / 4 := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4]
      first
        | rw [Nat.xor_div_two_pow]
        | rw [Nat.xor_div_pow_two]
        | simp
      simp
    have hmod : (3 ^^^ t) % 4 = 3 - t % 4 := by
      have hstep : (3 ^^^ t) % 2 ^ 2 = 3 ^^^ (t % 2 ^ 2) := by
        first
          | rw [Nat.xor_mod_two_pow]
          | rw [Nat.xor_mod_pow_two]
          | simp
      norm_num at hstep
      have hc : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by
        have hlt := Nat.mod_lt t (show 0 < 4 by norm_num)
        omega
      rcases hc with hc | hc | hc | hc <;> rw [hc] at hstep ⊢ <;> norm_num at hstep ⊢ <;> exact hstep
    rw [he]
    have hdm := Nat.div_add_mod (3 ^^^ t) 4
    omega
  have hrec : ∀ j, (∀ l < j, P14210888098643623947.f2 l < P14210888098643623947.f2 j) ↔ j % 4 = 0 := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have hl_lt : 4 * (j / 4) < j := by omega
      have hle := hj (4 * (j / 4)) hl_lt
      rw [hf2 (4 * (j / 4)), hf2 j, hxor (4 * (j / 4)), hxor j] at hle
      have hmod4 : (4 * (j / 4)) % 4 = 0 := by omega
      have hdiv4 : (4 * (j / 4)) / 4 = j / 4 := by omega
      rw [hmod4, hdiv4] at hle
      omega
    · intro hj l hl
      rw [hf2 l, hf2 j, hxor l, hxor j]
      omega
  have hcount_rec : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P14210888098643623947.f2 l < P14210888098643623947.f2 j) m = (m + 3) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 4 = 0
      · have hp : ∀ l < m, P14210888098643623947.f2 l < P14210888098643623947.f2 m := (hrec m).mpr hm
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ l < m, P14210888098643623947.f2 l < P14210888098643623947.f2 m) := fun h => hm ((hrec m).mp h)
        rw [if_neg hp]
        omega
  have hnth_rec : ∀ n : ℕ, Nat.nth (fun j => ∀ l < j, P14210888098643623947.f2 l < P14210888098643623947.f2 j) n = 4 * n := by
    intro n
    have hp : ∀ l < 4 * n, P14210888098643623947.f2 l < P14210888098643623947.f2 (4 * n) := (hrec (4 * n)).mpr (by omega)
    have hc : Nat.count (fun j => ∀ l < j, P14210888098643623947.f2 l < P14210888098643623947.f2 j) (4 * n) = n := by
      rw [hcount_rec]
      omega
    have h := Nat.nth_count (p := fun j => ∀ l < j, P14210888098643623947.f2 l < P14210888098643623947.f2 j) hp
    rw [hc] at h
    exact h
  have hceil_even : ∀ k : ℕ, ⌈(((2 * k : ℕ) : ℚ) / 2)⌉ = (k : ℤ) := by
    intro k
    have hEq : (((2 * k : ℕ) : ℚ) / 2) = (k : ℚ) := by
      push_cast
      ring
    rw [hEq, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil_odd : ∀ k : ℕ, ⌈(((2 * k + 1 : ℕ) : ℚ) / 2)⌉ = (k : ℤ) + 1 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf1e : ∀ k : ℕ, P14210888098643623947.f1 (2 * k) = 7 * (k : ℤ) + 3 := by
    intro k
    have hd : (4 * (2 * k)) / 4 = 2 * k := by omega
    have hm : (4 * (2 * k)) % 4 = 0 := by omega
    have hxval : Nat.xor 3 (4 * (2 * k)) = 4 * (2 * k) + 3 := by
      rw [hxor, hd, hm]
    simp only [P14210888098643623947.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth_rec (2 * k), hf2 (4 * (2 * k)), hxval, hceil_even k]
    push_cast
    ring
  have hf1o : ∀ k : ℕ, P14210888098643623947.f1 (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    have hd : (4 * (2 * k + 1)) / 4 = 2 * k + 1 := by omega
    have hm : (4 * (2 * k + 1)) % 4 = 0 := by omega
    have hxval : Nat.xor 3 (4 * (2 * k + 1)) = 4 * (2 * k + 1) + 3 := by
      rw [hxor, hd, hm]
    simp only [P14210888098643623947.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth_rec (2 * k + 1), hf2 (4 * (2 * k + 1)), hxval, hceil_odd k]
    push_cast
    ring
  have hcomp : ∀ x : ℕ, (∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hx3
        apply hx (2 * (x / 7))
        rw [hf1e (x / 7)]
        have hnat : x = 7 * (x / 7) + 3 := by omega
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 3 := by exact_mod_cast hnat
        exact hxeq.symm
      · intro hx6
        apply hx (2 * (x / 7) + 1)
        rw [hf1o (x / 7)]
        have hnat : x = 7 * (x / 7) + 6 := by omega
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 6 := by exact_mod_cast hnat
        exact hxeq.symm
    · intro hx j hj
      have hjcase : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hjcase with hjj | hjj
      · rw [hjj, hf1e (j / 2)] at hj
        have hxeq : x = 7 * (j / 2) + 3 := by exact_mod_cast hj.symm
        have hx7 : x % 7 = 3 := by omega
        exact hx.1 hx7
      · rw [hjj, hf1o (j / 2)] at hj
        have hxeq : x = 7 * (j / 2) + 6 := by exact_mod_cast hj.symm
        have hx7 : x % 7 = 6 := by omega
        exact hx.2 hx7
  have hcount_comp : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) m = 5 * (m / 7) + m % 7 - (if 4 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P14210888098643623947.f1 j ≠ (m : ℤ)
      · have hmres : m % 7 ≠ 3 ∧ m % 7 ≠ 6 := (hcomp m).mp hp
        rw [if_pos hp]
        split_ifs <;> omega
      · have hmres : m % 7 = 3 ∨ m % 7 = 6 := by
          by_contra hc
          push_neg at hc
          exact hp ((hcomp m).mpr hc)
        rw [if_neg hp]
        split_ifs <;> omega
  have ha_g : ∀ n : ℕ, P14210888098643623947.a n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
    intro n
    have hc5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    rcases hc5 with h | h | h | h | h
    · have hg : 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) = 7 * (n / 5) + 0 := by simp [h]
      have hp_g : ∀ j, P14210888098643623947.f1 j ≠ ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
        rw [hg]
        exact (hcomp _).mpr ⟨by omega, by omega⟩
      have hcount_g : Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) (7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0)) = n := by
        rw [hg, hcount_comp]
        have hd : (7 * (n / 5) + 0) / 7 = n / 5 := by omega
        have hmval : (7 * (n / 5) + 0) % 7 = 0 := by omega
        rw [hd, hmval]
        split_ifs <;> omega
      have hnth_g : Nat.nth (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
        have hh := Nat.nth_count (p := fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) hp_g
        rw [hcount_g] at hh
        exact hh
      simp only [P14210888098643623947.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_g
    · have hg : 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) = 7 * (n / 5) + 1 := by simp [h]
      have hp_g : ∀ j, P14210888098643623947.f1 j ≠ ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
        rw [hg]
        exact (hcomp _).mpr ⟨by omega, by omega⟩
      have hcount_g : Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) (7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0)) = n := by
        rw [hg, hcount_comp]
        have hd : (7 * (n / 5) + 1) / 7 = n / 5 := by omega
        have hmval : (7 * (n / 5) + 1) % 7 = 1 := by omega
        rw [hd, hmval]
        split_ifs <;> omega
      have hnth_g : Nat.nth (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
        have hh := Nat.nth_count (p := fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) hp_g
        rw [hcount_g] at hh
        exact hh
      simp only [P14210888098643623947.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_g
    · have hg : 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) = 7 * (n / 5) + 2 := by simp [h]
      have hp_g : ∀ j, P14210888098643623947.f1 j ≠ ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
        rw [hg]
        exact (hcomp _).mpr ⟨by omega, by omega⟩
      have hcount_g : Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) (7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0)) = n := by
        rw [hg, hcount_comp]
        have hd : (7 * (n / 5) + 2) / 7 = n / 5 := by omega
        have hmval : (7 * (n / 5) + 2) % 7 = 2 := by omega
        rw [hd, hmval]
        split_ifs <;> omega
      have hnth_g : Nat.nth (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
        have hh := Nat.nth_count (p := fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) hp_g
        rw [hcount_g] at hh
        exact hh
      simp only [P14210888098643623947.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_g
    · have hg : 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) = 7 * (n / 5) + 3 + 1 := by simp [h]
      have hp_g : ∀ j, P14210888098643623947.f1 j ≠ ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
        rw [hg]
        exact (hcomp _).mpr ⟨by omega, by omega⟩
      have hcount_g : Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) (7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0)) = n := by
        rw [hg, hcount_comp]
        have hd : (7 * (n / 5) + 3 + 1) / 7 = n / 5 := by omega
        have hmval : (7 * (n / 5) + 3 + 1) % 7 = 4 := by omega
        rw [hd, hmval]
        split_ifs <;> omega
      have hnth_g : Nat.nth (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
        have hh := Nat.nth_count (p := fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) hp_g
        rw [hcount_g] at hh
        exact hh
      simp only [P14210888098643623947.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_g
    · have hg : 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) = 7 * (n / 5) + 4 + 1 := by simp [h]
      have hp_g : ∀ j, P14210888098643623947.f1 j ≠ ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
        rw [hg]
        exact (hcomp _).mpr ⟨by omega, by omega⟩
      have hcount_g : Nat.count (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) (7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0)) = n := by
        rw [hg, hcount_comp]
        have hd : (7 * (n / 5) + 4 + 1) / 7 = n / 5 := by omega
        have hmval : (7 * (n / 5) + 4 + 1) % 7 = 5 := by omega
        rw [hd, hmval]
        split_ifs <;> omega
      have hnth_g : Nat.nth (fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) := by
        have hh := Nat.nth_count (p := fun x : ℕ => ∀ j, P14210888098643623947.f1 j ≠ (x : ℤ)) hp_g
        rw [hcount_g] at hh
        exact hh
      simp only [P14210888098643623947.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth_g
  have hFrec : ∀ n : ℕ, 6 ≤ n → ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) = ((7 * ((n - 1) / 5) + (n - 1) % 5 + (if 3 ≤ (n - 1) % 5 then 1 else 0) : ℕ) : ℤ) + ((7 * ((n - 5) / 5) + (n - 5) % 5 + (if 3 ≤ (n - 5) % 5 then 1 else 0) : ℕ) : ℤ) - ((7 * ((n - 6) / 5) + (n - 6) % 5 + (if 3 ≤ (n - 6) % 5 then 1 else 0) : ℕ) : ℤ) := by
    intro n hn
    have hc5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    rcases hc5 with h | h | h | h | h
    · have hm1 : (n - 1) % 5 = 4 := by omega
      have hm5 : (n - 5) % 5 = 0 := by omega
      have hm6 : (n - 6) % 5 = 4 := by omega
      have hd1 : (((n - 1) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd5 : (((n - 5) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd6 : (((n - 6) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 2 := by omega
      simp only [h, hm1, hm5, hm6]
      split_ifs <;> push_cast <;> omega
    · have hm1 : (n - 1) % 5 = 0 := by omega
      have hm5 : (n - 5) % 5 = 1 := by omega
      have hm6 : (n - 6) % 5 = 0 := by omega
      have hd1 : (((n - 1) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) := by omega
      have hd5 : (((n - 5) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd6 : (((n - 6) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      simp only [h, hm1, hm5, hm6]
      split_ifs <;> push_cast <;> omega
    · have hm1 : (n - 1) % 5 = 1 := by omega
      have hm5 : (n - 5) % 5 = 2 := by omega
      have hm6 : (n - 6) % 5 = 1 := by omega
      have hd1 : (((n - 1) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) := by omega
      have hd5 : (((n - 5) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd6 : (((n - 6) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      simp only [h, hm1, hm5, hm6]
      split_ifs <;> push_cast <;> omega
    · have hm1 : (n - 1) % 5 = 2 := by omega
      have hm5 : (n - 5) % 5 = 3 := by omega
      have hm6 : (n - 6) % 5 = 2 := by omega
      have hd1 : (((n - 1) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) := by omega
      have hd5 : (((n - 5) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd6 : (((n - 6) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      simp only [h, hm1, hm5, hm6]
      split_ifs <;> push_cast <;> omega
    · have hm1 : (n - 1) % 5 = 3 := by omega
      have hm5 : (n - 5) % 5 = 4 := by omega
      have hm6 : (n - 6) % 5 = 3 := by omega
      have hd1 : (((n - 1) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) := by omega
      have hd5 : (((n - 5) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      have hd6 : (((n - 6) / 5 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) - 1 := by omega
      simp only [h, hm1, hm5, hm6]
      split_ifs <;> push_cast <;> omega
  have hb_rec : ∀ n : ℕ, SequenceMachineLib.rec [0, 1, 2, 4, 5, 7] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) n = ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : 6 ≤ n
      · have hlen : ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ n := by simpa using hn6
        rw [SequenceMachineLib.rec_of_le [0, 1, 2, 4, 5, 7] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlen]
        dsimp only
        have h1 : n - 1 < n := by omega
        have h5 : n - 5 < n := by omega
        have h6 : n - 6 < n := by omega
        rw [if_pos h1, if_pos h5, if_pos h6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        exact (hFrec n hn6).symm
      · push_neg at hn6
        have hlt : n < ([0, 1, 2, 4, 5, 7] : List ℤ).length := by simpa using hn6
        rw [SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 5, 7] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlt]
        have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | decide | simp | norm_num
  intro n
  have hRHS : A047381 (n + 1) = ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
    simp only [A047381]
    rw [Nat.add_sub_cancel]
    exact hb_rec n
  rw [ha_g n, hRHS]
