import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=2, a(5)=1` -/
theorem A047301.P1982525215968837340.correct : A047301.P1982525215968837340.Spec := by
  intro n
  have hf0 : P1982525215968837340.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf1 : P1982525215968837340.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf2 : P1982525215968837340.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf3 : P1982525215968837340.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf4 : P1982525215968837340.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf5 : P1982525215968837340.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2, 1] : List ℕ)
      (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by norm_num)
    simpa [P1982525215968837340.f1] using h
  have hf : ∀ k, P1982525215968837340.f1 k =
      if k = 0 then 0 else if k % 5 = 1 ∨ k % 5 = 4 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4, hf5]
      · have hk6 : 6 ≤ k := by omega
        have hk5lt : k - 5 < k := by omega
        have hk1lt : k - 1 < k := by omega
        have hrec : P1982525215968837340.f1 k =
            P1982525215968837340.f1 (k - 5) ^ P1982525215968837340.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le ([0, 2, 1, 1, 2, 1] : List ℕ)
            (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := k) (by simp; omega)
          simpa [P1982525215968837340.f1, hk5lt, hk1lt] using h
        rw [hrec, ih (k - 5) hk5lt, ih (k - 1) hk1lt]
        have hkne : k ≠ 0 := by omega
        have hk5ne : k - 5 ≠ 0 := by omega
        have hk1ne : k - 1 ≠ 0 := by omega
        have hlt : k % 5 < 5 := Nat.mod_lt k (by norm_num)
        have hc : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
        rcases hc with hm | hm | hm | hm | hm
        · have hm5 : (k - 5) % 5 = 0 := by omega
          have hm1 : (k - 1) % 5 = 4 := by omega
          simp [hm, hm5, hm1, hkne, hk5ne, hk1ne]
        · have hm5 : (k - 5) % 5 = 1 := by omega
          have hm1 : (k - 1) % 5 = 0 := by omega
          simp [hm, hm5, hm1, hkne, hk5ne, hk1ne]
        · have hm5 : (k - 5) % 5 = 2 := by omega
          have hm1 : (k - 1) % 5 = 1 := by omega
          simp [hm, hm5, hm1, hkne, hk5ne, hk1ne]
        · have hm5 : (k - 5) % 5 = 3 := by omega
          have hm1 : (k - 1) % 5 = 2 := by omega
          simp [hm, hm5, hm1, hkne, hk5ne, hk1ne]
        · have hm5 : (k - 5) % 5 = 4 := by omega
          have hm1 : (k - 1) % 5 = 3 := by omega
          simp [hm, hm5, hm1, hkne, hk5ne, hk1ne]
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P1982525215968837340.f1 j =
      7 * (k / 5) + (if k % 5 = 0 then 0 else if k % 5 = 1 then 2 else
        if k % 5 = 2 then 3 else if k % 5 = 3 then 4 else 6) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hlt : k % 5 < 5 := Nat.mod_lt k (by norm_num)
      have hc : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rcases hc with hm | hm | hm | hm | hm
      · have hm1 : (k + 1) % 5 = 1 := by omega
        have hd : (k + 1) / 5 = k / 5 := by omega
        simp [hm, hm1, hd]
      · have hm1 : (k + 1) % 5 = 2 := by omega
        have hd : (k + 1) / 5 = k / 5 := by omega
        simp [hm, hm1, hd]
      · have hm1 : (k + 1) % 5 = 3 := by omega
        have hd : (k + 1) / 5 = k / 5 := by omega
        simp [hm, hm1, hd]
      · have hm1 : (k + 1) % 5 = 4 := by omega
        have hd : (k + 1) / 5 = k / 5 := by omega
        simp [hm, hm1, hd]
      · have hm1 : (k + 1) % 5 = 0 := by omega
        have hd : (k + 1) / 5 = k / 5 + 1 := by omega
        simp [hm, hm1, hd]; ring
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have hdiv : (5 * q + r) / 5 = q := by omega
  have hmod : (5 * q + r) % 5 = r := by omega
  have hx : (0 : ℚ) ≤ (1 + 7 * ((5 * q + r : ℕ) : ℚ)) / 5 := by positivity
  simp only [P1982525215968837340.a, A047301,
    A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum (5 * q + r), hdiv, hmod]
  unfold SequenceMachineLib.roundAway
  rw [if_pos hx]
  symm
  rw [Int.floor_eq_iff]
  interval_cases r <;> simp <;> constructor <;> push_cast <;> linarith
