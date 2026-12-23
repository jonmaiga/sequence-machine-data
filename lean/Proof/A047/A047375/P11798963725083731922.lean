import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[1-n²%7+n]` -/
theorem A047375.P11798963725083731922.correct : A047375.P11798963725083731922.Spec := by
  classical
  intro n
  set p : ℕ → Prop := fun x => ∀ j, A047375.P11798963725083731922.f1 j ≠ (x : ℤ) with hpdef
  set E : ℕ → ℕ := fun n => n + 4 * (n / 3) + (if n % 3 = 0 then 0 else 3) with hEdef
  have hf : ∀ j, A047375.P11798963725083731922.f1 j =
      1 - ((j ^ 2 % 7 : ℕ) : ℤ) + (j : ℤ) := by
    intro j
    simp [A047375.P11798963725083731922.f1]
  have hsq : ∀ j, j ^ 2 % 7 = (j % 7) ^ 2 % 7 := by
    intro j
    rw [pow_two, Nat.mul_mod, ← pow_two]
  have hpiff : ∀ x, p x ↔ x % 7 = 0 ∨ x % 7 = 4 ∨ x % 7 = 5 := by
    intro x
    show (∀ j, A047375.P11798963725083731922.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 4 ∨ x % 7 = 5
    constructor
    · intro h
      have hx7 : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hx7 with hx | hx | hx | hx | hx | hx | hx
      · exact Or.inl hx
      · exfalso
        apply h (x - 1)
        have hm : (x - 1) % 7 = 0 := by omega
        have hs : (x - 1) ^ 2 % 7 = 0 := by simp [hsq, hm]
        rw [hf, hs]
        omega
      · exfalso
        apply h (x + 1)
        have hm : (x + 1) % 7 = 3 := by omega
        have hs : (x + 1) ^ 2 % 7 = 2 := by simp [hsq, hm]
        rw [hf, hs]
        omega
      · exfalso
        apply h (x + 1)
        have hm : (x + 1) % 7 = 4 := by omega
        have hs : (x + 1) ^ 2 % 7 = 2 := by simp [hsq, hm]
        rw [hf, hs]
        omega
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
      · exfalso
        apply h x
        have hs : x ^ 2 % 7 = 1 := by simp [hsq, hx]
        rw [hf, hs]
        omega
    · intro hx j heq
      have hj7 : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      rcases hj7 with hm | hm | hm | hm | hm | hm | hm
      · have hs : j ^ 2 % 7 = 0 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 1 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 4 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 2 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 2 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 4 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
      · have hs : j ^ 2 % 7 = 1 := by simp [hsq, hm]
        rw [hf j, hs] at heq
        omega
  have hcount_succ : ∀ y, Nat.count p (y + 1) =
      Nat.count p y + (if p y then 1 else 0) := by
    intro y
    rw [Nat.count_succ]
  have ha : ∀ m, p (7 * m) ∧ ¬ p (7 * m + 1) ∧ ¬ p (7 * m + 2) ∧
      ¬ p (7 * m + 3) ∧ p (7 * m + 4) ∧ p (7 * m + 5) ∧ ¬ p (7 * m + 6) := by
    intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpiff] <;> omega
  have hsteps : ∀ m, Nat.count p (7 * m + 1) = Nat.count p (7 * m) + 1 ∧
      Nat.count p (7 * m + 2) = Nat.count p (7 * m + 1) ∧
      Nat.count p (7 * m + 3) = Nat.count p (7 * m + 2) ∧
      Nat.count p (7 * m + 4) = Nat.count p (7 * m + 3) ∧
      Nat.count p (7 * m + 5) = Nat.count p (7 * m + 4) + 1 ∧
      Nat.count p (7 * m + 6) = Nat.count p (7 * m + 5) + 1 ∧
      Nat.count p (7 * m + 7) = Nat.count p (7 * m + 6) := by
    intro m
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := ha m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hcount_succ (7 * m), a0]
    · have e : 7 * m + 2 = (7 * m + 1) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 1), a1]
    · have e : 7 * m + 3 = (7 * m + 2) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 2), a2]
    · have e : 7 * m + 4 = (7 * m + 3) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 3), a3]
    · have e : 7 * m + 5 = (7 * m + 4) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 4), a4]
    · have e : 7 * m + 6 = (7 * m + 5) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 5), a5]
    · have e : 7 * m + 7 = (7 * m + 6) + 1 := by ring
      rw [e]
      simp [hcount_succ (7 * m + 6), a6]
  have hC0 : ∀ m, Nat.count p (7 * m) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hsteps m
      have e : 7 * (m + 1) = 7 * m + 7 := by ring
      rw [e]
      omega
  have hC4 : ∀ m, Nat.count p (7 * m + 4) = 3 * m + 1 := by
    intro m
    obtain ⟨s0, s1, s2, s3, _, _, _⟩ := hsteps m
    have h0 := hC0 m
    omega
  have hC5 : ∀ m, Nat.count p (7 * m + 5) = 3 * m + 2 := by
    intro m
    obtain ⟨s0, s1, s2, s3, s4, _, _⟩ := hsteps m
    have h0 := hC0 m
    omega
  have hEeq : ∀ k, (k % 3 = 0 → E k = 7 * (k / 3)) ∧
      (k % 3 = 1 → E k = 7 * (k / 3) + 4) ∧
      (k % 3 = 2 → E k = 7 * (k / 3) + 5) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro hr
      simp only [hEdef]
      split_ifs <;> omega
    · intro hr
      simp only [hEdef]
      split_ifs <;> omega
    · intro hr
      simp only [hEdef]
      split_ifs <;> omega
  have hmemE : ∀ n, p (E n) := by
    intro n
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hr with hr | hr | hr
    · rw [hpiff, (hEeq n).1 hr]
      omega
    · rw [hpiff, (hEeq n).2.1 hr]
      omega
    · rw [hpiff, (hEeq n).2.2 hr]
      omega
  have hcountE : ∀ n, Nat.count p (E n) = n := by
    intro n
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hr with hr | hr | hr
    · rw [(hEeq n).1 hr, hC0]
      omega
    · rw [(hEeq n).2.1 hr, hC4]
      omega
    · rw [(hEeq n).2.2 hr, hC5]
      omega
  have hnth : ∀ n, Nat.nth p n = E n := by
    intro n
    have h := Nat.nth_count (hmemE n)
    rw [hcountE n] at h
    exact h
  have hb0 : A047375.P15012479228159849092.a 0 = 0 := by
    simpa [A047375.P15012479228159849092.a] using
      @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0
        (show 0 < ([0, 4, 5, 7] : List ℤ).length by norm_num)
  have hb1 : A047375.P15012479228159849092.a 1 = 4 := by
    simpa [A047375.P15012479228159849092.a] using
      @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1
        (show 1 < ([0, 4, 5, 7] : List ℤ).length by norm_num)
  have hb2 : A047375.P15012479228159849092.a 2 = 5 := by
    simpa [A047375.P15012479228159849092.a] using
      @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2
        (show 2 < ([0, 4, 5, 7] : List ℤ).length by norm_num)
  have hb3 : A047375.P15012479228159849092.a 3 = 7 := by
    simpa [A047375.P15012479228159849092.a] using
      @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3
        (show 3 < ([0, 4, 5, 7] : List ℤ).length by norm_num)
  have hB : ∀ n, A047375.P15012479228159849092.a n = (E n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hEdef]
      · have hn4 : 4 ≤ n := by omega
        have hrec : A047375.P15012479228159849092.a n =
            A047375.P15012479228159849092.a (n - 1) +
            A047375.P15012479228159849092.a (n - 3) -
            A047375.P15012479228159849092.a (n - 4) := by
          have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 4, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n
            (show ([0, 4, 5, 7] : List ℤ).length ≤ n by
              simp
              omega)
          simpa [A047375.P15012479228159849092.a,
            show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega] using h
        rw [hrec, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        simp only [hEdef]
        push_cast
        split_ifs <;> omega
  have haa : P11798963725083731922.a n = Nat.nth p n := by
    simp only [P11798963725083731922.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpdef]
  have hA : A047375 (n + 1) = A047375.P15012479228159849092.a n := by
    simp [A047375]
  rw [haa, hnth n, hA, hB n]
