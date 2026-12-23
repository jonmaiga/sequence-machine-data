import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*n-gcd(3, n)]` -/
theorem A047262.P2690295951973664760.correct : A047262.P2690295951973664760.Spec := by
  classical
  have hgcd : ∀ j : ℕ, Nat.gcd 3 j = if j % 3 = 0 then 3 else 1 := by
    intro j
    have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hj with hj | hj | hj <;> rw [Nat.gcd_rec, hj] <;> norm_num
  have hf0 : ∀ j : ℕ, j % 3 = 0 → P2690295951973664760.f1 j = 2 * (j : ℤ) - 3 := by
    intro j hj
    have hg : Nat.gcd 3 j = 3 := by
      rw [hgcd j]
      simp [hj]
    simp only [P2690295951973664760.f1, SequenceMachineLib.memo_apply]
    rw [hg]
    push_cast
    ring
  have hfne : ∀ j : ℕ, j % 3 ≠ 0 → P2690295951973664760.f1 j = 2 * (j : ℤ) - 1 := by
    intro j hj
    have hg : Nat.gcd 3 j = 1 := by
      rw [hgcd j]
      simp [hj]
    simp only [P2690295951973664760.f1, SequenceMachineLib.memo_apply]
    rw [hg]
    push_cast
    ring
  have hiff : ∀ x : ℕ, (∀ j, P2690295951973664760.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      have h1 : x % 6 ≠ 1 := by
        intro hx1
        apply hx (3 * (x / 6) + 1)
        rw [hfne _ (by omega)]
        have hxeq : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) + 1 := by
          have hnat : x = 6 * (x / 6) + 1 := by omega
          exact_mod_cast hnat
        rw [hxeq]
        push_cast
        ring
      have h3 : x % 6 ≠ 3 := by
        intro hx3
        apply hx (3 * (x / 6) + 2)
        rw [hfne _ (by omega)]
        have hxeq : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) + 3 := by
          have hnat : x = 6 * (x / 6) + 3 := by omega
          exact_mod_cast hnat
        rw [hxeq]
        push_cast
        ring
      omega
    · intro hx j hj_eq
      by_cases hj0 : j % 3 = 0
      · rw [hf0 j hj0] at hj_eq
        rcases hx with hx | hx | hx | hx <;> omega
      · rw [hfne j hj0] at hj_eq
        rcases hx with hx | hx | hx | hx <;> omega
  have hb0 : P17301446676815896594.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (by decide)
  have hb1 : P17301446676815896594.a 1 = 2 :=
    SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (by decide)
  have hb2 : P17301446676815896594.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (by decide)
  have hb3 : P17301446676815896594.a 3 = 5 :=
    SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (by decide)
  have hb : ∀ n : ℕ, P17301446676815896594.a n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3]
      · have h4 : 4 ≤ n := by omega
        have hstep : P17301446676815896594.a n = P17301446676815896594.a (n - 4) + 6 := by
          have hle : ([0, 2, 4, 5] : List ℕ).length ≤ n := by
            have h4' : 4 ≤ n := by omega
            simpa using h4'
          have h := SequenceMachineLib.rec_of_le [0, 2, 4, 5] (fun n a => a (n - 4) + 6) hle
          have hlt : n - 4 < n := by omega
          show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) n =
            SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n - 4) + 6
          rw [h]
          simp [hlt]
        rw [hstep, ih (n - 4) (by omega)]
        split_ifs <;> omega
  have hbmod : ∀ n : ℕ, (P17301446676815896594.a n) % 6 = 0 ∨
      (P17301446676815896594.a n) % 6 = 2 ∨ (P17301446676815896594.a n) % 6 = 4 ∨
      (P17301446676815896594.a n) % 6 = 5 := by
    intro n
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hn4 with h | h | h | h <;> rw [hb n] <;> simp [h] <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P2690295951973664760.f1 j ≠ (x : ℤ)) m =
        m - 2 * (m / 6) - (if 1 < m % 6 then 1 else 0) - (if 3 < m % 6 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P2690295951973664760.f1 j ≠ (m : ℤ)
      · rw [if_pos hp]
        have hm := (hiff m).mp hp
        split_ifs <;> omega
      · rw [if_neg hp]
        have hm : ¬ (m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 ∨ m % 6 = 5) :=
          fun hr => hp ((hiff m).mpr hr)
        split_ifs <;> omega
  have hcountb : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P2690295951973664760.f1 j ≠ (x : ℤ))
        (P17301446676815896594.a n) = n := by
    intro n
    rw [hcount (P17301446676815896594.a n), hb n]
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hn4 with h | h | h | h <;> simp [h] <;> (try split_ifs) <;> omega
  intro n
  have hpb : ∀ j, P2690295951973664760.f1 j ≠ ((P17301446676815896594.a n) : ℤ) :=
    (hiff _).mpr (hbmod n)
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P2690295951973664760.f1 j ≠ (x : ℤ)) n =
      P17301446676815896594.a n := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P2690295951973664760.f1 j ≠ (x : ℤ)) hpb
    rw [hcountb n] at h
    exact h
  have hA : A047262 (n + 1) = ((P17301446676815896594.a n) : ℤ) := rfl
  rw [hA]
  simp only [P2690295951973664760.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth]
