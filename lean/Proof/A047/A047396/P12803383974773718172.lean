import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[xor(n-3, (n+2)%8), n-2]` -/
theorem A047396.P12803383974773718172.correct : A047396.P12803383974773718172.Spec := by
  unfold P12803383974773718172.Spec
  intro n
  have hpred : (fun j => P12803383974773718172.f1 j < P12803383974773718172.f2 j) =
      (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) := by
    funext j
    simp only [P12803383974773718172.f1, P12803383974773718172.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj : j < 3
    · interval_cases j <;> first | decide | norm_num | rfl
    · have hj3 : 3 ≤ j := by omega
      obtain ⟨q, r, hr, hk⟩ : ∃ q r : ℕ, r < 8 ∧ j - 3 = 8 * q + r :=
        ⟨(j - 3) / 8, (j - 3) % 8, Nat.mod_lt _ (by norm_num), by omega⟩
      have hj_eq : j = 8 * q + r + 3 := by omega
      have hmod_r : (j - 3) % 8 = r := by omega
      have hdiv_q : (j - 3) / 8 = q := by omega
      have hk_lt : (j + 2) % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hk_eq : (j + 2) % 8 = (r + 5) % 8 := by omega
      have hmod_aux : Nat.xor (j - 3) ((j + 2) % 8) % 8 =
          Nat.xor r ((j + 2) % 8) := by
        have h : Nat.xor (j - 3) ((j + 2) % 8) % (2 ^ 3) =
            Nat.xor ((j - 3) % (2 ^ 3)) (((j + 2) % 8) % (2 ^ 3)) :=
          Nat.xor_mod_two_pow
        simpa [hmod_r, Nat.mod_mod ((j + 2) % 8) 8] using h
      have hdiv_aux : Nat.xor (j - 3) ((j + 2) % 8) / 8 = q := by
        have h : Nat.xor (j - 3) ((j + 2) % 8) / (2 ^ 3) =
            Nat.xor ((j - 3) / (2 ^ 3)) (((j + 2) % 8) / (2 ^ 3)) :=
          Nat.xor_div_two_pow
        have h2 : ((j + 2) % 8) / 8 = 0 := Nat.div_eq_of_lt hk_lt
        simpa [hdiv_q, h2] using h
      have hx_nat : Nat.xor (j - 3) ((j + 2) % 8) =
          8 * q + Nat.xor r ((j + 2) % 8) := by
        have h := Nat.div_add_mod (Nat.xor (j - 3) ((j + 2) % 8)) 8
        rw [hdiv_aux, hmod_aux] at h
        exact h.symm
      have h1z : ((j : ℤ) - 3) = (((j - 3 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hj3]
        norm_num
      have hint : Int.xor ((j : ℤ) - 3) (((j + 2) % 8 : ℕ) : ℤ) =
          (((8 * q + Nat.xor r ((j + 2) % 8) : ℕ) : ℤ)) := by
        have hint0 : Int.xor ((j : ℤ) - 3) (((j + 2) % 8 : ℕ) : ℤ) =
            (((Nat.xor (j - 3) ((j + 2) % 8) : ℕ) : ℤ)) := by
          rw [h1z]
          first
            | rfl
            | exact (Int.natCast_xor (j - 3) ((j + 2) % 8)).symm
            | simp only [Int.natCast_xor]
        rw [hint0, hx_nat]
      rw [hint, hk_eq]
      have hjz : (j : ℤ) = 8 * (q : ℤ) + (r : ℤ) + 3 := by exact_mod_cast hj_eq
      have hmodj : j % 8 = (r + 3) % 8 := by omega
      rw [hjz, hmodj]
      push_cast
      interval_cases r <;> norm_num <;> omega
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 8 →
      Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * k + N) =
        3 * k + Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 8 * (k + 1) + N = (8 * k + N) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm : ∀ t : ℕ, (8 * k + N + t) % 8 = (N + t) % 8 := by
        intro t
        rw [show 8 * k + N + t = (N + t) + 8 * k by ring, Nat.add_mul_mod_self_left]
      have hm0 : (8 * k + N) % 8 = N % 8 := by
        have h := hm 0
        simpa using h
      simp only [hm0, hm]
      interval_cases N <;> norm_num [Nat.count_succ] <;> omega
  have hb0 : A047396.P3219746775049119401.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    show SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 1
    simpa using h
  have hb1 : A047396.P3219746775049119401.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    show SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    simpa using h
  have hb2 : A047396.P3219746775049119401.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    show SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6
    simpa using h
  have hb3 : A047396.P3219746775049119401.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    show SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 9
    simpa using h
  have hrec : ∀ n : ℕ, 4 ≤ n →
      A047396.P3219746775049119401.a n =
        A047396.P3219746775049119401.a (n - 1) +
        A047396.P3219746775049119401.a (n - 3) -
        A047396.P3219746775049119401.a (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
      SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
      SequenceMachineLib.rec ([1, 2, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    dsimp only
    rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n),
      if_pos (by omega : n - 4 < n)]
  have htriple : ∀ q : ℕ,
      A047396.P3219746775049119401.a (3 * q) = 8 * (q : ℤ) + 1 ∧
      A047396.P3219746775049119401.a (3 * q + 1) = 8 * (q : ℤ) + 2 ∧
      A047396.P3219746775049119401.a (3 * q + 2) = 8 * (q : ℤ) + 6 := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      by_cases hq0 : q = 0
      · subst hq0
        refine ⟨?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2]
      · have hq1 : 1 ≤ q := by omega
        have hc1 : (((q - 1 : ℕ)) : ℤ) = (q : ℤ) - 1 := by
          rw [Nat.cast_sub hq1]
          norm_num
        obtain ⟨hprev0, hprev1, hprev2⟩ := ih (q - 1) (by omega)
        have h1 : A047396.P3219746775049119401.a (3 * q) =
            8 * (q : ℤ) + 1 := by
          by_cases hq1eq : q = 1
          · subst hq1eq
            simpa using hb3
          · have hq2 : 2 ≤ q := by omega
            have hc2 : (((q - 2 : ℕ)) : ℤ) = (q : ℤ) - 2 := by
              rw [Nat.cast_sub hq2]
              norm_num
            obtain ⟨hp20, hp21, hp22⟩ := ih (q - 2) (by omega)
            have hr := hrec (3 * q) (by omega)
            have e1 : 3 * q - 1 = 3 * (q - 1) + 2 := by omega
            have e3 : 3 * q - 3 = 3 * (q - 1) := by omega
            have e4 : 3 * q - 4 = 3 * (q - 2) + 2 := by omega
            rw [e1, e3, e4, hprev2, hprev0, hp22] at hr
            rw [hr, hc1, hc2]
            ring
        have h2 : A047396.P3219746775049119401.a (3 * q + 1) =
            8 * (q : ℤ) + 2 := by
          have hr := hrec (3 * q + 1) (by omega)
          have e1 : 3 * q + 1 - 1 = 3 * q := by omega
          have e3 : 3 * q + 1 - 3 = 3 * (q - 1) + 1 := by omega
          have e4 : 3 * q + 1 - 4 = 3 * (q - 1) := by omega
          rw [e1, e3, e4, h1, hprev1, hprev0] at hr
          rw [hr, hc1]
          ring
        have h3 : A047396.P3219746775049119401.a (3 * q + 2) =
            8 * (q : ℤ) + 6 := by
          have hr := hrec (3 * q + 2) (by omega)
          have e1 : 3 * q + 2 - 1 = 3 * q + 1 := by omega
          have e3 : 3 * q + 2 - 3 = 3 * (q - 1) + 2 := by omega
          have e4 : 3 * q + 2 - 4 = 3 * (q - 1) + 1 := by omega
          rw [e1, e3, e4, h2, hprev2, hprev1] at hr
          rw [hr, hc1]
          ring
        exact ⟨h1, h2, h3⟩
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have ha : (P12803383974773718172.a n : ℤ) =
      (Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) n : ℤ) := by
    simp only [P12803383974773718172.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have hRHS : A047396 (n + 1) =
      A047396.P3219746775049119401.a n := by
    simp [A047396]
  rw [ha, hRHS]
  interval_cases r
  · have hp_val : (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 1) := by
      show (8 * q + 1) % 8 = 1 ∨ (8 * q + 1) % 8 = 2 ∨ (8 * q + 1) % 8 = 6
      have hmod : (8 * q + 1) % 8 = 1 := by omega
      rw [hmod]
      exact Or.inl rfl
    have hoff : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) 1 = 0 := by
      first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
    have hcount_val : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
        (8 * q + 1) = n := by
      have hc := hcount q 1 (by norm_num)
      rw [hoff] at hc
      rw [hc]
      omega
    have hnth : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) n =
        8 * q + 1 := by
      have h : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
          (Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 1)) =
          8 * q + 1 := Nat.nth_count hp_val
      rwa [hcount_val] at h
    rw [hnth, hn_eq]
    simp only [add_zero]
    rw [(htriple q).1]
    push_cast
    ring
  · have hp_val : (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 2) := by
      show (8 * q + 2) % 8 = 1 ∨ (8 * q + 2) % 8 = 2 ∨ (8 * q + 2) % 8 = 6
      have hmod : (8 * q + 2) % 8 = 2 := by omega
      rw [hmod]
      exact Or.inr (Or.inl rfl)
    have hoff : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) 2 = 1 := by
      first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
    have hcount_val : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
        (8 * q + 2) = n := by
      have hc := hcount q 2 (by norm_num)
      rw [hoff] at hc
      rw [hc]
      omega
    have hnth : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) n =
        8 * q + 2 := by
      have h : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
          (Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 2)) =
          8 * q + 2 := Nat.nth_count hp_val
      rwa [hcount_val] at h
    rw [hnth, hn_eq, (htriple q).2.1]
    push_cast
    ring
  · have hp_val : (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 6) := by
      show (8 * q + 6) % 8 = 1 ∨ (8 * q + 6) % 8 = 2 ∨ (8 * q + 6) % 8 = 6
      have hmod : (8 * q + 6) % 8 = 6 := by omega
      rw [hmod]
      exact Or.inr (Or.inr rfl)
    have hoff : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
    have hcount_val : Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
        (8 * q + 6) = n := by
      have hc := hcount q 6 (by norm_num)
      rw [hoff] at hc
      rw [hc]
      omega
    have hnth : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) n =
        8 * q + 6 := by
      have h : Nat.nth (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6)
          (Nat.count (fun j => j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 6) (8 * q + 6)) =
          8 * q + 6 := Nat.nth_count hp_val
      rwa [hcount_val] at h
    rw [hnth, hn_eq, (htriple q).2.2]
    push_cast
    ring
