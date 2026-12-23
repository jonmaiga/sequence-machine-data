import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[6-a(n-1)]]` with `a(0)=2, a(1)=1` -/
theorem A047260.P11877921284372519560.correct : A047260.P11877921284372519560.Spec := by
  intro n
  classical
  have hf2_0 : P11877921284372519560.f2 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := 0) (by decide)
    simpa [P11877921284372519560.f2] using h
  have hf2_1 : P11877921284372519560.f2 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := 1) (by decide)
    simpa [P11877921284372519560.f2] using h
  have hf2_rec : ∀ n, P11877921284372519560.f2 (n + 2) =
      6 - P11877921284372519560.f2 (n + 1) := by
    intro n
    have hlen2 : ([2, 1] : List ℤ).length = 2 := rfl
    have hlen : ([2, 1] : List ℤ).length ≤ n + 2 := by
      rw [hlen2]
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := n + 2) hlen
    simp only [P11877921284372519560.f2]
    rw [h]
    simp
  have hf2_form : ∀ m, P11877921284372519560.f2 (2 * m + 1) = 1 ∧
      P11877921284372519560.f2 (2 * m + 2) = 5 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf2_1
      · have h := hf2_rec 0
        simpa [hf2_1] using h
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h1 : P11877921284372519560.f2 (2 * (m + 1) + 1) = 1 := by
        have h := hf2_rec (2 * m + 1)
        have e1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
        have e2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
        rw [e1, e2, ih2] at h
        simpa using h
      have h2 : P11877921284372519560.f2 (2 * (m + 1) + 2) = 5 := by
        have h := hf2_rec (2 * m + 2)
        have e1 : 2 * m + 2 + 2 = 2 * (m + 1) + 2 := by ring
        have e2 : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by ring
        rw [e1, e2, h1] at h
        simpa using h
      exact ⟨h1, h2⟩
  have hf1_eq : ∀ n, P11877921284372519560.f1 n =
      ∑ j ∈ Finset.range (n + 1), P11877921284372519560.f2 j := by
    intro n
    simp only [P11877921284372519560.f1, SequenceMachineLib.memo_apply]
  have hf1_step : ∀ n, P11877921284372519560.f1 (n + 1) =
      P11877921284372519560.f1 n + P11877921284372519560.f2 (n + 1) := by
    intro n
    rw [hf1_eq (n + 1), hf1_eq n, Finset.sum_range_succ]
  have hf1_zero : P11877921284372519560.f1 0 = 2 := by
    rw [hf1_eq 0]
    simp [hf2_0]
  have hf1_form : ∀ m, P11877921284372519560.f1 (2 * m) = 6 * (m : ℤ) + 2 ∧
      P11877921284372519560.f1 (2 * m + 1) = 6 * (m : ℤ) + 3 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf1_zero
      · simpa [hf1_zero, hf2_1] using hf1_step 0
    | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have heven : P11877921284372519560.f1 (2 * (m + 1)) =
          6 * ((m + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e, hf1_step (2 * m + 1)]
        have e2 : (2 * m + 1) + 1 = 2 * m + 2 := by ring
        rw [e2, ih_odd, (hf2_form m).2]
        push_cast
        ring
      have hodd : P11877921284372519560.f1 (2 * (m + 1) + 1) =
          6 * ((m + 1 : ℕ) : ℤ) + 3 := by
        have e : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
        rw [e, hf1_step (2 * (m + 1)), heven, (hf2_form (m + 1)).1]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hp_iff : ∀ x : ℕ, (∀ j, P11877921284372519560.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      have h2 : x % 6 ≠ 2 := by
        intro hmod
        have hxeq : x = 6 * (x / 6) + 2 := by omega
        apply hx (2 * (x / 6))
        rw [(hf1_form (x / 6)).1]
        omega
      have h3 : x % 6 ≠ 3 := by
        intro hmod
        have hxeq : x = 6 * (x / 6) + 3 := by omega
        apply hx (2 * (x / 6) + 1)
        rw [(hf1_form (x / 6)).2]
        omega
      have hlt : x % 6 < 6 := Nat.mod_lt _ (by norm_num)
      omega
    · intro hmod j hj
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hjj : j = 2 * m := by omega
        subst hjj
        have hf := (hf1_form m).1
        omega
      · subst hm
        have hf := (hf1_form m).2
        omega
  have hp0 : ∀ t, ∀ j, P11877921284372519560.f1 j ≠ ((6 * t : ℕ) : ℤ) := by
    intro t
    exact (hp_iff (6 * t)).mpr (by omega)
  have hp1 : ∀ t, ∀ j, P11877921284372519560.f1 j ≠ ((6 * t + 1 : ℕ) : ℤ) := by
    intro t
    exact (hp_iff (6 * t + 1)).mpr (by omega)
  have hp2not : ∀ t, ¬ ∀ j, P11877921284372519560.f1 j ≠ ((6 * t + 2 : ℕ) : ℤ) := by
    intro t hp
    have hmod := (hp_iff (6 * t + 2)).mp hp
    omega
  have hp3not : ∀ t, ¬ ∀ j, P11877921284372519560.f1 j ≠ ((6 * t + 3 : ℕ) : ℤ) := by
    intro t hp
    have hmod := (hp_iff (6 * t + 3)).mp hp
    omega
  have hp4 : ∀ t, ∀ j, P11877921284372519560.f1 j ≠ ((6 * t + 4 : ℕ) : ℤ) := by
    intro t
    exact (hp_iff (6 * t + 4)).mpr (by omega)
  have hp5 : ∀ t, ∀ j, P11877921284372519560.f1 j ≠ ((6 * t + 5 : ℕ) : ℤ) := by
    intro t
    exact (hp_iff (6 * t + 5)).mpr (by omega)
  have hb0 : P13222535487743843889.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb1 : P13222535487743843889.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb2 : P13222535487743843889.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb3 : P13222535487743843889.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb_rec : ∀ n, P13222535487743843889.a (n + 4) =
      P13222535487743843889.a n + 6 := by
    intro n
    have hlen4 : ([0, 1, 4, 5] : List ℕ).length = 4 := rfl
    have hlen : ([0, 1, 4, 5] : List ℕ).length ≤ n + 4 := by
      rw [hlen4]
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := n + 4) hlen
    simp only [P13222535487743843889.a]
    rw [h]
    simp
  have hb_form : ∀ t, P13222535487743843889.a (4 * t) = 6 * t ∧
      P13222535487743843889.a (4 * t + 1) = 6 * t + 1 ∧
      P13222535487743843889.a (4 * t + 2) = 6 * t + 4 ∧
      P13222535487743843889.a (4 * t + 3) = 6 * t + 5 := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
    | succ t ih =>
      obtain ⟨i0, i1, i2, i3⟩ := ih
      have h0 : P13222535487743843889.a (4 * (t + 1)) = 6 * (t + 1) := by
        have e : 4 * (t + 1) = 4 * t + 4 := by ring
        rw [e, hb_rec (4 * t), i0]
        ring
      have h1 : P13222535487743843889.a (4 * (t + 1) + 1) = 6 * (t + 1) + 1 := by
        have e : 4 * (t + 1) + 1 = 4 * t + 1 + 4 := by ring
        rw [e, hb_rec (4 * t + 1), i1]
        ring
      have h2 : P13222535487743843889.a (4 * (t + 1) + 2) = 6 * (t + 1) + 4 := by
        have e : 4 * (t + 1) + 2 = 4 * t + 2 + 4 := by ring
        rw [e, hb_rec (4 * t + 2), i2]
        ring
      have h3 : P13222535487743843889.a (4 * (t + 1) + 3) = 6 * (t + 1) + 5 := by
        have e : 4 * (t + 1) + 3 = 4 * t + 3 + 4 := by ring
        rw [e, hb_rec (4 * t + 3), i3]
        ring
      exact ⟨h0, h1, h2, h3⟩
  have hcount_succ : ∀ N : ℕ,
      Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ)) (N + 1) =
      Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ)) N +
      (if ∀ j, P11877921284372519560.f1 j ≠ (N : ℤ) then 1 else 0) := by
    intro N
    rw [Nat.count_succ]
  have hc0 : ∀ t, Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
      (6 * t) = 4 * t := by
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      have s0 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (6 * t + 1) = 4 * t + 1 := by
        have h := hcount_succ (6 * t)
        rw [if_pos (hp0 t), ih] at h
        omega
      have s1 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (6 * t + 2) = 4 * t + 2 := by
        have h := hcount_succ (6 * t + 1)
        rw [if_pos (hp1 t), s0] at h
        have e : (6 * t + 1) + 1 = 6 * t + 2 := by ring
        rw [e] at h
        omega
      have s2 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (6 * t + 3) = 4 * t + 2 := by
        have h := hcount_succ (6 * t + 2)
        rw [if_neg (hp2not t), s1] at h
        have e : (6 * t + 2) + 1 = 6 * t + 3 := by ring
        rw [e] at h
        omega
      have s3 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (6 * t + 4) = 4 * t + 2 := by
        have h := hcount_succ (6 * t + 3)
        rw [if_neg (hp3not t), s2] at h
        have e : (6 * t + 3) + 1 = 6 * t + 4 := by ring
        rw [e] at h
        omega
      have s4 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (6 * t + 5) = 4 * t + 3 := by
        have h := hcount_succ (6 * t + 4)
        rw [if_pos (hp4 t), s3] at h
        have e : (6 * t + 4) + 1 = 6 * t + 5 := by ring
        rw [e] at h
        omega
      have h := hcount_succ (6 * t + 5)
      rw [if_pos (hp5 t), s4] at h
      have e : (6 * t + 5) + 1 = 6 * (t + 1) := by ring
      rw [e] at h
      omega
  have hc1 : ∀ t, Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
      (6 * t + 1) = 4 * t + 1 := by
    intro t
    have h := hcount_succ (6 * t)
    rw [if_pos (hp0 t), hc0 t] at h
    omega
  have hc4 : ∀ t, Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
      (6 * t + 4) = 4 * t + 2 := by
    intro t
    have s1 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
        (6 * t + 2) = 4 * t + 2 := by
      have h := hcount_succ (6 * t + 1)
      rw [if_pos (hp1 t), hc1 t] at h
      have e : (6 * t + 1) + 1 = 6 * t + 2 := by ring
      rw [e] at h
      omega
    have s2 : Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
        (6 * t + 3) = 4 * t + 2 := by
      have h := hcount_succ (6 * t + 2)
      rw [if_neg (hp2not t), s1] at h
      have e : (6 * t + 2) + 1 = 6 * t + 3 := by ring
      rw [e] at h
      omega
    have h := hcount_succ (6 * t + 3)
    rw [if_neg (hp3not t), s2] at h
    have e : (6 * t + 3) + 1 = 6 * t + 4 := by ring
    rw [e] at h
    omega
  have hc5 : ∀ t, Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
      (6 * t + 5) = 4 * t + 3 := by
    intro t
    have h := hcount_succ (6 * t + 4)
    rw [if_pos (hp4 t), hc4 t] at h
    have e : (6 * t + 4) + 1 = 6 * t + 5 := by ring
    rw [e] at h
    omega
  have hp_b : ∀ k, ∀ j, P11877921284372519560.f1 j ≠
      ((P13222535487743843889.a k : ℕ) : ℤ) := by
    intro k
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ k = 4 * t + r :=
      ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · apply (hp_iff _).mpr
      have hbb : P13222535487743843889.a (4 * t + 0) = 6 * t := by
        simpa using (hb_form t).1
      rw [hbb]
      omega
    · apply (hp_iff _).mpr
      have hbb : P13222535487743843889.a (4 * t + 1) = 6 * t + 1 :=
        (hb_form t).2.1
      rw [hbb]
      omega
    · apply (hp_iff _).mpr
      have hbb : P13222535487743843889.a (4 * t + 2) = 6 * t + 4 :=
        (hb_form t).2.2.1
      rw [hbb]
      omega
    · apply (hp_iff _).mpr
      have hbb : P13222535487743843889.a (4 * t + 3) = 6 * t + 5 :=
        (hb_form t).2.2.2
      rw [hbb]
      omega
  have hcount_b : ∀ k, Nat.count
      (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
      (P13222535487743843889.a k) = k := by
    intro k
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ k = 4 * t + r :=
      ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · simpa [(hb_form t).1] using hc0 t
    · simpa [(hb_form t).2.1] using hc1 t
    · simpa [(hb_form t).2.2.1] using hc4 t
    · simpa [(hb_form t).2.2.2] using hc5 t
  have ha_eq_b : ∀ k, P11877921284372519560.a k = P13222535487743843889.a k := by
    intro k
    have hnth : Nat.nth (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
        (Nat.count (fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
          (P13222535487743843889.a k)) = P13222535487743843889.a k :=
      Nat.nth_count (p := fun x => ∀ j, P11877921284372519560.f1 j ≠ (x : ℤ))
        (hp_b k)
    rw [hcount_b k] at hnth
    simp only [P11877921284372519560.a, SequenceMachineLib.memo_apply]
    exact hnth
  rw [ha_eq_b n]
  simp [A047260]
