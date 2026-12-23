import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[2*n, ∑[gcd(2, n)]]` -/
theorem A047248.P3114697164272134424.correct : A047248.P3114697164272134424.Spec := by
  classical
  intro n
  have hf3 : ∀ j, P3114697164272134424.f3 j = if j % 2 = 0 then 2 else 1 := by
    intro j
    have hd : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have hg : Nat.gcd 2 j = Nat.gcd (j % 2) 2 := Nat.gcd_rec 2 j
    simp only [P3114697164272134424.f3, SequenceMachineLib.memo_apply]
    rw [hg]
    rcases hd with hd | hd <;> rw [hd] <;> rfl
  have hf1 : ∀ j, P3114697164272134424.f1 j = 2 * j := by
    intro j
    simp [P3114697164272134424.f1]
  have hf3even : ∀ k, P3114697164272134424.f3 (2 * k) = 2 := by
    intro k
    rw [hf3 (2 * k), if_pos (by omega)]
  have hf3odd : ∀ k, P3114697164272134424.f3 (2 * k + 1) = 1 := by
    intro k
    rw [hf3 (2 * k + 1), if_neg (by omega)]
  have hf2rec : ∀ m, P3114697164272134424.f2 (m + 1) =
      P3114697164272134424.f2 m + P3114697164272134424.f3 (m + 1) := by
    intro m
    simp only [P3114697164272134424.f2, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf2pair : ∀ k, P3114697164272134424.f2 (2 * k) = 3 * k + 2 ∧
      P3114697164272134424.f2 (2 * k + 1) = 3 * k + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩ <;>
        simp [P3114697164272134424.f2, Finset.sum_range_succ, hf3]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hstep : P3114697164272134424.f2 (2 * (k + 1)) = 3 * (k + 1) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hf2rec (2 * k + 1), ih1]
        have h3 : P3114697164272134424.f3 (2 * k + 1 + 1) = 2 := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
          exact hf3even (k + 1)
        rw [h3]
        ring
      refine ⟨hstep, ?_⟩
      rw [hf2rec (2 * (k + 1)), hstep, hf3odd (k + 1)]
  have hf2even : ∀ k, P3114697164272134424.f2 (2 * k) = 3 * k + 2 :=
    fun k => (hf2pair k).1
  have hf2odd : ∀ k, P3114697164272134424.f2 (2 * k + 1) = 3 * k + 3 :=
    fun k => (hf2pair k).2
  have hp_iff : ∀ x, ((∃ j, P3114697164272134424.f1 j = x) ∨
      ∃ j, P3114697164272134424.f2 j = x) ↔ x % 6 ≠ 1 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1 j] at hj
        omega
      · rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hjk : j = 2 * k := by omega
          rw [hjk, hf2even k] at hj
          omega
        · rw [hk, hf2odd k] at hj
          omega
    · intro hx
      have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨
          x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hx6 with h | h | h | h | h | h
      · refine Or.inl ⟨x / 2, ?_⟩
        rw [hf1 (x / 2)]
        omega
      · exact absurd h hx
      · refine Or.inl ⟨x / 2, ?_⟩
        rw [hf1 (x / 2)]
        omega
      · refine Or.inr ⟨2 * (x / 3 - 1) + 1, ?_⟩
        rw [hf2odd (x / 3 - 1)]
        omega
      · refine Or.inl ⟨x / 2, ?_⟩
        rw [hf1 (x / 2)]
        omega
      · refine Or.inr ⟨2 * (x / 3), ?_⟩
        rw [hf2even (x / 3)]
        omega
  have hnum0 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hnum1 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 1 0 = 2 := rfl
  have hnum2 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hnum3 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hnum4 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hnum5 : ([0, 2, 1, 1, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hden1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hden2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hden3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hden4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hden5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hden6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hnum1, hden1]
  have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hnum2, hden1, hden2]
  have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hnum3, hden1, hden2, hden3]
  have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hnum4, hden1, hden2, hden3, hden4]
  have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hnum5, hden1, hden2, hden3, hden4, hden5]
  have hogf : ∀ m, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] m = ((m + (m + 4) / 5 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 6
      · interval_cases m <;> simp [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hm6 : 6 ≤ m := by omega
        have hlag := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] m (by show 6 ≤ m; omega)
          (by show 7 ≤ m + 1; omega)
        simp [Finset.sum_range_succ, hden1, hden2, hden3, hden4, hden5, hden6] at hlag
        rw [hlag, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
        omega
  have hp_g : ∀ m, (m + (m + 4) / 5) % 6 ≠ 1 := by
    intro m
    omega
  have hcount : ∀ m, Nat.count (fun x : ℕ => x % 6 ≠ 1) (m + (m + 4) / 5) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm5 : m % 5 = 0
      · have e : (m + 1) + ((m + 1 + 4) / 5) = (m + (m + 4) / 5) + 2 := by omega
        have e2 : (m + (m + 4) / 5) + 2 = ((m + (m + 4) / 5) + 1) + 1 := by omega
        have hp1 : ¬ (((m + (m + 4) / 5) + 1) % 6 ≠ 1) := by omega
        rw [e, e2]
        simp [Nat.count_succ, hp_g m, hp1, ih]
      · have e : (m + 1) + ((m + 1 + 4) / 5) = (m + (m + 4) / 5) + 1 := by omega
        rw [e]
        simp [Nat.count_succ, hp_g m, ih]
  have hnth_g : Nat.nth (fun x : ℕ => x % 6 ≠ 1) n = n + (n + 4) / 5 := by
    have h : Nat.nth (fun x : ℕ => x % 6 ≠ 1)
        (Nat.count (fun x : ℕ => x % 6 ≠ 1) (n + (n + 4) / 5)) =
        n + (n + 4) / 5 := Nat.nth_count (hp_g n)
    rwa [hcount n] at h
  have hnth_congr : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
      p = q → ∀ k, Nat.nth p k = Nat.nth q k := by
    intro p q ip iq hpq k
    subst hpq
    have hi : ip = iq := Subsingleton.elim ip iq
    subst hi
    rfl
  have hp_eq : (fun x : ℕ => (∃ j, P3114697164272134424.f1 j = x) ∨
      ∃ j, P3114697164272134424.f2 j = x) = (fun x : ℕ => x % 6 ≠ 1) := by
    funext x
    exact propext (hp_iff x)
  have hLHS : P3114697164272134424.a n = n + (n + 4) / 5 := by
    simp only [P3114697164272134424.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact (hnth_congr _ _ hp_eq n).trans hnth_g
  have hRHS : A047248 (n + 1) = ((n + (n + 4) / 5 : ℕ) : ℤ) := by
    simp only [A047248, show n + 1 - 1 = n by omega,
      P18055925771588462977.a, SequenceMachineLib.memo_apply]
    exact hogf n
  rw [hLHS, hRHS]
