import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*n-a(n-2)]` with `a(0)=3, a(1)=4` -/
theorem A047240.P526158182679765495.correct : A047240.P526158182679765495.Spec := by
  classical
  have hf0 : P526158182679765495.f1 0 = 3 := by
    have h0 := SequenceMachineLib.rec_of_lt ([3, 4] : List ℤ)
      (fun n f => (3 * (n : ℤ)) - f (n - 2)) (n := 0) (by simp)
    unfold P526158182679765495.f1
    rw [h0]
    simp
  have hf1v : P526158182679765495.f1 1 = 4 := by
    have h1 := SequenceMachineLib.rec_of_lt ([3, 4] : List ℤ)
      (fun n f => (3 * (n : ℤ)) - f (n - 2)) (n := 1) (by simp)
    unfold P526158182679765495.f1
    rw [h1]
    simp
  have hf_step : ∀ n, P526158182679765495.f1 (n + 2) =
      3 * ((n + 2 : ℕ) : ℤ) - P526158182679765495.f1 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([3, 4] : List ℤ)
      (fun n f => (3 * (n : ℤ)) - f (n - 2)) (n := n + 2) (by
        simp only [List.length_cons, List.length_nil]; omega)
    unfold P526158182679765495.f1
    rw [hrec]
    simp
  have hf2v : P526158182679765495.f1 2 = 3 := by
    show P526158182679765495.f1 (0 + 2) = 3
    rw [hf_step 0, hf0]
    norm_num
  have hf3v : P526158182679765495.f1 3 = 5 := by
    show P526158182679765495.f1 (1 + 2) = 5
    rw [hf_step 1, hf1v]
    norm_num
  have hform : ∀ t, P526158182679765495.f1 (4 * t) = 6 * (t : ℤ) + 3 ∧
      P526158182679765495.f1 (4 * t + 2) = 6 * (t : ℤ) + 3 ∧
      P526158182679765495.f1 (4 * t + 1) = 6 * (t : ℤ) + 4 ∧
      P526158182679765495.f1 (4 * t + 3) = 6 * (t : ℤ) + 5 := by
    intro t
    induction t with
    | zero => norm_num [hf0, hf1v, hf2v, hf3v]
    | succ t ih =>
      obtain ⟨hA, hB, hC, hD⟩ := ih
      have hA' : P526158182679765495.f1 (4 * (t + 1)) =
          6 * ((t + 1 : ℕ) : ℤ) + 3 := by
        have e : 4 * (t + 1) = (4 * t + 2) + 2 := by ring
        rw [e, hf_step (4 * t + 2), hB]
        push_cast
        ring
      have hB' : P526158182679765495.f1 (4 * (t + 1) + 2) =
          6 * ((t + 1 : ℕ) : ℤ) + 3 := by
        have e : 4 * (t + 1) + 2 = (4 * (t + 1)) + 2 := by ring
        rw [e, hf_step (4 * (t + 1)), hA']
        push_cast
        ring
      have hC' : P526158182679765495.f1 (4 * (t + 1) + 1) =
          6 * ((t + 1 : ℕ) : ℤ) + 4 := by
        have e : 4 * (t + 1) + 1 = (4 * t + 3) + 2 := by ring
        rw [e, hf_step (4 * t + 3), hD]
        push_cast
        ring
      have hD' : P526158182679765495.f1 (4 * (t + 1) + 3) =
          6 * ((t + 1 : ℕ) : ℤ) + 5 := by
        have e : 4 * (t + 1) + 3 = (4 * (t + 1) + 1) + 2 := by ring
        rw [e, hf_step (4 * (t + 1) + 1), hC']
        push_cast
        ring
      exact ⟨hA', hB', hC', hD'⟩
  have hfA : ∀ t, P526158182679765495.f1 (4 * t) = 6 * (t : ℤ) + 3 :=
    fun t => (hform t).1
  have hfB : ∀ t, P526158182679765495.f1 (4 * t + 2) = 6 * (t : ℤ) + 3 :=
    fun t => (hform t).2.1
  have hfC : ∀ t, P526158182679765495.f1 (4 * t + 1) = 6 * (t : ℤ) + 4 :=
    fun t => (hform t).2.2.1
  have hfD : ∀ t, P526158182679765495.f1 (4 * t + 3) = 6 * (t : ℤ) + 5 :=
    fun t => (hform t).2.2.2
  have hmem : ∀ x : ℕ, (∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) ↔ x % 6 < 3 := by
    intro x
    constructor
    · intro hx
      by_contra hlt
      have hlt6 : x % 6 < 6 := Nat.mod_lt x (by norm_num)
      have hr : x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hr with hr | hr | hr
      · have hxeq : x = 6 * (x / 6) + 3 := by omega
        apply hx (4 * (x / 6))
        rw [hfA (x / 6)]
        omega
      · have hxeq : x = 6 * (x / 6) + 4 := by omega
        apply hx (4 * (x / 6) + 1)
        rw [hfC (x / 6)]
        omega
      · have hxeq : x = 6 * (x / 6) + 5 := by omega
        apply hx (4 * (x / 6) + 3)
        rw [hfD (x / 6)]
        omega
    · intro hx j hj
      have hlt4 : j % 4 < 4 := Nat.mod_lt j (by norm_num)
      have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hj4 with hj4 | hj4 | hj4 | hj4
      · have hjeq : j = 4 * (j / 4) := by omega
        rw [hjeq, hfA (j / 4)] at hj
        have hxeq : x = 6 * (j / 4) + 3 := by omega
        omega
      · have hjeq : j = 4 * (j / 4) + 1 := by omega
        rw [hjeq, hfC (j / 4)] at hj
        have hxeq : x = 6 * (j / 4) + 4 := by omega
        omega
      · have hjeq : j = 4 * (j / 4) + 2 := by omega
        rw [hjeq, hfB (j / 4)] at hj
        have hxeq : x = 6 * (j / 4) + 3 := by omega
        omega
      · have hjeq : j = 4 * (j / 4) + 3 := by omega
        rw [hjeq, hfD (j / 4)] at hj
        have hxeq : x = 6 * (j / 4) + 5 := by omega
        omega
  have hstepT : ∀ k, k % 6 < 3 →
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (k + 1) =
        Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) k + 1 := by
    intro k hk
    have hp : (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) k :=
      (hmem k).mpr hk
    simp [Nat.count_succ, hp]
  have hstepF : ∀ k, ¬ k % 6 < 3 →
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (k + 1) =
        Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) k := by
    intro k hk
    have hp : ¬ (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) k := by
      intro h
      exact hk ((hmem k).mp h)
    simp [Nat.count_succ, hp]
  have hcount6 : ∀ m,
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * (m + 1))
          = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 6) := by
            rw [show 6 * (m + 1) = 6 * m + 6 by ring]
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 5) := by
            have h := hstepF (6 * m + 5) (by omega)
            rw [show 6 * m + 5 + 1 = 6 * m + 6 by ring] at h
            exact h
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 4) := by
            have h := hstepF (6 * m + 4) (by omega)
            rw [show 6 * m + 4 + 1 = 6 * m + 5 by ring] at h
            exact h
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 3) := by
            have h := hstepF (6 * m + 3) (by omega)
            rw [show 6 * m + 3 + 1 = 6 * m + 4 by ring] at h
            exact h
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 2) + 1 := by
            have h := hstepT (6 * m + 2) (by omega)
            rw [show 6 * m + 2 + 1 = 6 * m + 3 by ring] at h
            exact h
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m + 1) + 1 + 1 := by
            have h := hstepT (6 * m + 1) (by omega)
            rw [show 6 * m + 1 + 1 = 6 * m + 2 by ring] at h
            rw [h]
        _ = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * m) + 1 + 1 + 1 := by
            have h := hstepT (6 * m) (by omega)
            rw [h]
        _ = 3 * (m + 1) := by
            rw [ih]
            ring
  have hcount1 : ∀ q,
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * q + 1) = 3 * q + 1 := by
    intro q
    rw [hstepT (6 * q) (by omega), hcount6 q]
  have hcount2 : ∀ q,
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * q + 2) = 3 * q + 2 := by
    intro q
    calc Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * q + 2)
        = Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (6 * q + 1) + 1 := by
          have h := hstepT (6 * q + 1) (by omega)
          rwa [show 6 * q + 1 + 1 = 6 * q + 2 by ring] at h
      _ = 3 * q + 2 := by
          rw [hcount1 q]
  have hcount : ∀ n,
      Nat.count (fun x => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (n + 3 * (n / 3)) = n := by
    intro n
    have hBn : n + 3 * (n / 3) = 6 * (n / 3) + n % 3 := by omega
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · rw [hBn, hr]
      simp only [Nat.add_zero]
      rw [hcount6 (n / 3)]
      omega
    · rw [hBn, hr, hcount1 (n / 3)]
      omega
    · rw [hBn, hr, hcount2 (n / 3)]
      omega
  have hpB : ∀ n : ℕ,
      ∀ j, P526158182679765495.f1 j ≠ (((n + 3 * (n / 3) : ℕ)) : ℤ) := by
    intro n
    apply (hmem (n + 3 * (n / 3))).mpr
    omega
  have ha_nth : ∀ n : ℕ,
      Nat.nth (fun x : ℕ => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) n =
        n + 3 * (n / 3) := by
    intro n
    have h1 : Nat.nth (fun x : ℕ => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (n + 3 * (n / 3))) =
        n + 3 * (n / 3) :=
      Nat.nth_count (p := fun x : ℕ => ∀ j, P526158182679765495.f1 j ≠ (x : ℤ)) (hpB n)
    rw [hcount n] at h1
    exact h1
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hnat : (n / 3) * 3 ≤ n := by omega
      have hq : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast hnat
      exact hq
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hnat : n < ((n / 3) + 1) * 3 := by omega
      have hq : (n : ℚ) < (((n / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast hnat
      exact hq
  intro n
  have han : P526158182679765495.a n = n + 3 * (n / 3) := by
    unfold P526158182679765495.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact ha_nth n
  rw [han]
  unfold A047240
  rw [show n + 1 - 1 = n by omega]
  unfold P12426326229461583847.a
  simp only [SequenceMachineLib.memo_apply]
  rw [hfloor n]
  push_cast
  ring
