import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[1+n-n²%7]` -/
theorem A047286.P2539311143683084228.correct : A047286.P2539311143683084228.Spec := by
  have hsqmod : ∀ x : ℕ, x ^ 2 % 7 = (x % 7) ^ 2 % 7 := by
    intro x
    simp [pow_two, Nat.mul_mod]
  have hf_eq : ∀ x : ℕ, P2539311143683084228.f1 x = (x : ℤ) + 1 - (((x % 7) ^ 2 % 7 : ℕ) : ℤ) := by
    intro x
    simp only [P2539311143683084228.f1, SequenceMachineLib.memo_apply, hsqmod x]
    push_cast
    ring
  have hrec_iff : ∀ j : ℕ, (∀ l < j, P2539311143683084228.f1 l < P2539311143683084228.f1 j) ↔ (j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) := by
    intro j
    constructor
    · intro hrec
      have hjcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt : j % 7 < 7 := Nat.mod_lt j (by norm_num)
        omega
      rcases hjcases with h | h | h | h | h | h | h
      · exact Or.inl h
      · exfalso
        have hm1 : (j - 1) % 7 = 0 := by omega
        have hlt := hrec (j - 1) (by omega)
        rw [hf_eq (j - 1), hf_eq j, hm1, h] at hlt
        norm_num at hlt <;> omega
      · exfalso
        have hm1 : (j - 1) % 7 = 1 := by omega
        have hlt := hrec (j - 1) (by omega)
        rw [hf_eq (j - 1), hf_eq j, hm1, h] at hlt
        norm_num at hlt <;> omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso
        have hm1 : (j - 1) % 7 = 4 := by omega
        have hlt := hrec (j - 1) (by omega)
        rw [hf_eq (j - 1), hf_eq j, hm1, h] at hlt
        norm_num at hlt <;> omega
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hj l hl
      have hlcases : l % 7 = 0 ∨ l % 7 = 1 ∨ l % 7 = 2 ∨ l % 7 = 3 ∨ l % 7 = 4 ∨ l % 7 = 5 ∨ l % 7 = 6 := by
        have hlt : l % 7 < 7 := Nat.mod_lt l (by norm_num)
        omega
      rcases hj with h | h | h | h <;> rcases hlcases with hl7 | hl7 | hl7 | hl7 | hl7 | hl7 | hl7
      all_goals rw [hf_eq l, hf_eq j, hl7, h]
      all_goals norm_num
      all_goals omega
  have hfun : (fun j => ∀ l < j, P2539311143683084228.f1 l < P2539311143683084228.f1 j) = (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) := by
    funext j
    exact propext (hrec_iff j)
  have hstrong : ∀ q : ℕ,
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q) = 4 * q ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 3) = 4 * q + 1 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 4) = 4 * q + 2 ∧
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 6) = 4 * q + 3 := by
    intro q
    induction q with
    | zero => exact ⟨by decide, by decide, by decide, by decide⟩
    | succ q ih =>
      obtain ⟨h0, h3, h4, h6⟩ := ih
      have s7 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 7) = 4 * q + 4 := by
        have e : 7 * q + 7 = (7 * q + 6) + 1 := by ring
        rw [e, Nat.count_succ, h6]
        have hm : (7 * q + 6) % 7 = 6 := by omega
        simp [hm] <;> omega
      have s8 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 8) = 4 * q + 5 := by
        have e : 7 * q + 8 = (7 * q + 7) + 1 := by ring
        rw [e, Nat.count_succ, s7]
        have hm : (7 * q + 7) % 7 = 0 := by omega
        simp [hm] <;> omega
      have s9 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 9) = 4 * q + 5 := by
        have e : 7 * q + 9 = (7 * q + 8) + 1 := by ring
        rw [e, Nat.count_succ, s8]
        have hm : (7 * q + 8) % 7 = 1 := by omega
        simp [hm] <;> omega
      have s10 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 10) = 4 * q + 5 := by
        have e : 7 * q + 10 = (7 * q + 9) + 1 := by ring
        rw [e, Nat.count_succ, s9]
        have hm : (7 * q + 9) % 7 = 2 := by omega
        simp [hm] <;> omega
      have s11 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 11) = 4 * q + 6 := by
        have e : 7 * q + 11 = (7 * q + 10) + 1 := by ring
        rw [e, Nat.count_succ, s10]
        have hm : (7 * q + 10) % 7 = 3 := by omega
        simp [hm] <;> omega
      have s12 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 12) = 4 * q + 7 := by
        have e : 7 * q + 12 = (7 * q + 11) + 1 := by ring
        rw [e, Nat.count_succ, s11]
        have hm : (7 * q + 11) % 7 = 4 := by omega
        simp [hm] <;> omega
      have s13 : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 13) = 4 * q + 7 := by
        have e : 7 * q + 13 = (7 * q + 12) + 1 := by ring
        rw [e, Nat.count_succ, s12]
        have hm : (7 * q + 12) % 7 = 5 := by omega
        simp [hm] <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 7 * (q + 1) = 7 * q + 7 := by ring
        rw [e, s7] <;> omega
      · have e : 7 * (q + 1) + 3 = 7 * q + 10 := by ring
        rw [e, s10] <;> omega
      · have e : 7 * (q + 1) + 4 = 7 * q + 11 := by ring
        rw [e, s11] <;> omega
      · have e : 7 * (q + 1) + 6 = 7 * q + 13 := by ring
        rw [e, s13] <;> omega
  have hinf : {j | j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hm : 7 * (B + 1) ∈ {j | j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6} := by
      simp only [Set.mem_setOf_eq]
      left
      omega
    have hle : 7 * (B + 1) ≤ B := hB hm
    omega
  have hb0 : A047286.P1797588909138045173.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < ([1, 2, 3, 6, 8] : List ℤ).length by norm_num)
    simpa [A047286.P1797588909138045173.a] using h
  have hb1 : A047286.P1797588909138045173.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < ([1, 2, 3, 6, 8] : List ℤ).length by norm_num)
    simpa [A047286.P1797588909138045173.a] using h
  have hb2 : A047286.P1797588909138045173.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < ([1, 2, 3, 6, 8] : List ℤ).length by norm_num)
    simpa [A047286.P1797588909138045173.a] using h
  have hb3 : A047286.P1797588909138045173.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < ([1, 2, 3, 6, 8] : List ℤ).length by norm_num)
    simpa [A047286.P1797588909138045173.a] using h
  have hb4 : A047286.P1797588909138045173.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < ([1, 2, 3, 6, 8] : List ℤ).length by norm_num)
    simpa [A047286.P1797588909138045173.a] using h
  have hbrec : ∀ n : ℕ, 5 ≤ n → A047286.P1797588909138045173.a n = A047286.P1797588909138045173.a (n - 1) + A047286.P1797588909138045173.a (n - 4) - A047286.P1797588909138045173.a (n - 5) := by
    intro n hn
    have hlen : ([1, 2, 3, 6, 8] : List ℤ).length ≤ n := by
      have h5 : ([1, 2, 3, 6, 8] : List ℤ).length = 5 := by norm_num
      omega
    simp only [A047286.P1797588909138045173.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega), if_pos (show n - 5 < n by omega)]
  have hbR : ∀ n : ℕ, A047286.P1797588909138045173.a n = ((7 * (n / 4) : ℕ) : ℤ) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 6) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4]
      · have hn5' : 5 ≤ n := by omega
        rw [hbrec n hn5', ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
          have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
          omega
        rcases hcases with h | h | h | h
        · have m1 : (n - 1) % 4 = 3 := by omega
          have m4 : (n - 4) % 4 = 0 := by omega
          have m5 : (n - 5) % 4 = 3 := by omega
          simp [h, m1, m4, m5] <;> omega
        · have m1 : (n - 1) % 4 = 0 := by omega
          have m4 : (n - 4) % 4 = 1 := by omega
          have m5 : (n - 5) % 4 = 0 := by omega
          simp [h, m1, m4, m5] <;> omega
        · have m1 : (n - 1) % 4 = 1 := by omega
          have m4 : (n - 4) % 4 = 2 := by omega
          have m5 : (n - 5) % 4 = 1 := by omega
          simp [h, m1, m4, m5] <;> omega
        · have m1 : (n - 1) % 4 = 2 := by omega
          have m4 : (n - 4) % 4 = 3 := by omega
          have m5 : (n - 5) % 4 = 2 := by omega
          simp [h, m1, m4, m5] <;> omega
  intro n
  have hncases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    omega
  rcases hncases with hs | hs | hs | hs
  · have hcand_mod : (7 * (n / 4)) % 7 = 0 := by omega
    have hcount : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4)) = n := by
      rw [(hstrong (n / 4)).1]
      omega
    have hpj : (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4)) := Or.inl hcand_mod
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) n = 7 * (n / 4) := by
      have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4))) = 7 * (n / 4) := by
        first
          | apply Nat.nth_count <;> assumption
          | apply Nat.nth_count_of_infinite <;> assumption
          | apply Nat.nth_count_of_forall_exists <;> assumption
      rw [hcount] at h1
      exact h1
    simp only [P2539311143683084228.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth]
    simp only [A047286]
    have e : n + 1 - 1 = n := by omega
    rw [e, hbR n, hf_eq (7 * (n / 4)), hcand_mod]
    simp [hs] <;> push_cast <;> ring
  · have hcand_mod : (7 * (n / 4) + 3) % 7 = 3 := by omega
    have hcount : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 3) = n := by
      rw [(hstrong (n / 4)).2.1]
      omega
    have hpj : (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 3) := Or.inr (Or.inl hcand_mod)
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) n = 7 * (n / 4) + 3 := by
      have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 3)) = 7 * (n / 4) + 3 := by
        first
          | apply Nat.nth_count <;> assumption
          | apply Nat.nth_count_of_infinite <;> assumption
          | apply Nat.nth_count_of_forall_exists <;> assumption
      rw [hcount] at h1
      exact h1
    simp only [P2539311143683084228.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth]
    simp only [A047286]
    have e : n + 1 - 1 = n := by omega
    rw [e, hbR n, hf_eq (7 * (n / 4) + 3), hcand_mod]
    simp [hs] <;> push_cast <;> ring
  · have hcand_mod : (7 * (n / 4) + 4) % 7 = 4 := by omega
    have hcount : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 4) = n := by
      rw [(hstrong (n / 4)).2.2.1]
      omega
    have hpj : (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 4) := Or.inr (Or.inr (Or.inl hcand_mod))
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) n = 7 * (n / 4) + 4 := by
      have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 4)) = 7 * (n / 4) + 4 := by
        first
          | apply Nat.nth_count <;> assumption
          | apply Nat.nth_count_of_infinite <;> assumption
          | apply Nat.nth_count_of_forall_exists <;> assumption
      rw [hcount] at h1
      exact h1
    simp only [P2539311143683084228.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth]
    simp only [A047286]
    have e : n + 1 - 1 = n := by omega
    rw [e, hbR n, hf_eq (7 * (n / 4) + 4), hcand_mod]
    simp [hs] <;> push_cast <;> ring
  · have hcand_mod : (7 * (n / 4) + 6) % 7 = 6 := by omega
    have hcount : Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 6) = n := by
      rw [(hstrong (n / 4)).2.2.2]
      omega
    have hpj : (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 6) := Or.inr (Or.inr (Or.inr hcand_mod))
    have hnth : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) n = 7 * (n / 4) + 6 := by
      have h1 : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 6)) = 7 * (n / 4) + 6 := by
        first
          | apply Nat.nth_count <;> assumption
          | apply Nat.nth_count_of_infinite <;> assumption
          | apply Nat.nth_count_of_forall_exists <;> assumption
      rw [hcount] at h1
      exact h1
    simp only [P2539311143683084228.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    rw [hnth]
    simp only [A047286]
    have e : n + 1 - 1 = n := by omega
    rw [e, hbR n, hf_eq (7 * (n / 4) + 6), hcand_mod]
    simp [hs] <;> push_cast <;> ring
