import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[fp[round(2*n/5)]]` -/
theorem A047220.P12207947568547262448.correct : A047220.P12207947568547262448.Spec := by
  intro n
  classical
  have count_zero : ∀ (q : ℕ → Prop) [DecidablePred q] (T : ℕ),
      (∀ j, j < T → ¬ q j) → Nat.count q T = 0 := by
    intro q _ T
    induction T with
    | zero =>
        intro _
        simp
    | succ T ih =>
        intro h
        rw [Nat.count_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
          if_neg (h T (Nat.lt_succ_self T))]
  have hf2_floor : ∀ j : ℕ, P12207947568547262448.f2 j =
      ⌊(2 * (j : ℚ)) / 5 + 1 / 2⌋ := by
    intro j
    have hjQ : (0 : ℚ) ≤ (j : ℚ) := by exact_mod_cast Nat.zero_le j
    have hnonneg : (0 : ℚ) ≤ (2 * (j : ℚ)) / 5 := by linarith
    simp only [P12207947568547262448.f2, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnonneg]
  have hf1_even : ∀ k : ℕ, P12207947568547262448.f1 (2 * k) = 5 * k + 2 := by
    intro k
    have hTval : ((2 * k : ℤ) + 1) ≤ P12207947568547262448.f2 (5 * k + 2) := by
      rw [hf2_floor]
      apply Int.le_floor.mpr
      have hkQ : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_cast
      linarith
    have hQ : ((2 * k : ℕ) : ℤ) < P12207947568547262448.f2 (5 * k + 2) := by
      push_cast
      omega
    have hmin : ∀ j : ℕ, j < 5 * k + 2 →
        ¬ (((2 * k : ℕ) : ℤ) < P12207947568547262448.f2 j) := by
      intro j hj hlt
      have hjle : j ≤ 5 * k + 1 := by omega
      have hle : ((2 * k : ℤ) + 1) ≤ P12207947568547262448.f2 j := by
        push_cast at hlt
        omega
      rw [hf2_floor] at hle
      have hrat := Int.le_floor.mp hle
      have hjQ : (j : ℚ) ≤ 5 * (k : ℚ) + 1 := by exact_mod_cast hjle
      push_cast at hrat
      linarith
    have hc : Nat.count (fun j => ((2 * k : ℕ) : ℤ) <
        P12207947568547262448.f2 j) (5 * k + 2) = 0 :=
      count_zero _ (5 * k + 2) hmin
    have hnth : Nat.nth (fun j => ((2 * k : ℕ) : ℤ) <
        P12207947568547262448.f2 j)
        (Nat.count (fun j => ((2 * k : ℕ) : ℤ) <
        P12207947568547262448.f2 j) (5 * k + 2)) = 5 * k + 2 :=
      Nat.nth_count hQ
    rw [hc] at hnth
    simp only [P12207947568547262448.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hf1_odd : ∀ k : ℕ, P12207947568547262448.f1 (2 * k + 1) = 5 * k + 4 := by
    intro k
    have hTval : ((2 * k + 1 : ℤ) + 1) ≤ P12207947568547262448.f2 (5 * k + 4) := by
      rw [hf2_floor]
      apply Int.le_floor.mpr
      have hkQ : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_cast
      linarith
    have hQ : ((2 * k + 1 : ℕ) : ℤ) < P12207947568547262448.f2 (5 * k + 4) := by
      push_cast
      omega
    have hmin : ∀ j : ℕ, j < 5 * k + 4 →
        ¬ (((2 * k + 1 : ℕ) : ℤ) < P12207947568547262448.f2 j) := by
      intro j hj hlt
      have hjle : j ≤ 5 * k + 3 := by omega
      have hle : ((2 * k + 1 : ℤ) + 1) ≤ P12207947568547262448.f2 j := by
        push_cast at hlt
        omega
      rw [hf2_floor] at hle
      have hrat := Int.le_floor.mp hle
      have hjQ : (j : ℚ) ≤ 5 * (k : ℚ) + 3 := by exact_mod_cast hjle
      push_cast at hrat
      linarith
    have hc : Nat.count (fun j => ((2 * k + 1 : ℕ) : ℤ) <
        P12207947568547262448.f2 j) (5 * k + 4) = 0 :=
      count_zero _ (5 * k + 4) hmin
    have hnth : Nat.nth (fun j => ((2 * k + 1 : ℕ) : ℤ) <
        P12207947568547262448.f2 j)
        (Nat.count (fun j => ((2 * k + 1 : ℕ) : ℤ) <
        P12207947568547262448.f2 j) (5 * k + 4)) = 5 * k + 4 :=
      Nat.nth_count hQ
    rw [hc] at hnth
    simp only [P12207947568547262448.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hf1_mod : ∀ j : ℕ, P12207947568547262448.f1 j % 5 = 2 ∨
      P12207947568547262448.f1 j % 5 = 4 := by
    intro j
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hj : j = 2 * k := by omega
      rw [hj, hf1_even]
      omega
    · rw [hk, hf1_odd]
      omega
  have hpA_iff : ∀ x : ℕ, (∀ j, P12207947568547262448.f1 j ≠ x) ↔
      x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3 := by
    intro x
    constructor
    · intro h
      have hne2 : x % 5 ≠ 2 := by
        intro hx2
        have hex : ∃ k, x = 5 * k + 2 := ⟨x / 5, by omega⟩
        obtain ⟨k, rfl⟩ := hex
        exact h (2 * k) (hf1_even k)
      have hne4 : x % 5 ≠ 4 := by
        intro hx4
        have hex : ∃ k, x = 5 * k + 4 := ⟨x / 5, by omega⟩
        obtain ⟨k, rfl⟩ := hex
        exact h (2 * k + 1) (hf1_odd k)
      have hxlt : x % 5 < 5 := Nat.mod_lt x (by norm_num)
      omega
    · intro hx j heq
      have hm := hf1_mod j
      rw [heq] at hm
      omega
  have hp_true0 : ∀ m : ℕ, ∀ j, P12207947568547262448.f1 j ≠ 5 * m :=
    fun m => (hpA_iff (5 * m)).mpr (by omega)
  have hp_true1 : ∀ m : ℕ, ∀ j, P12207947568547262448.f1 j ≠ 5 * m + 1 :=
    fun m => (hpA_iff (5 * m + 1)).mpr (by omega)
  have hp_true3 : ∀ m : ℕ, ∀ j, P12207947568547262448.f1 j ≠ 5 * m + 3 :=
    fun m => (hpA_iff (5 * m + 3)).mpr (by omega)
  have hp_false2 : ∀ m : ℕ, ¬ (∀ j, P12207947568547262448.f1 j ≠ 5 * m + 2) := by
    intro m h
    have hm := (hpA_iff (5 * m + 2)).mp h
    omega
  have hp_false4 : ∀ m : ℕ, ¬ (∀ j, P12207947568547262448.f1 j ≠ 5 * m + 4) := by
    intro m h
    have hm := (hpA_iff (5 * m + 4)).mp h
    omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m) = 3 * m ∧
      Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m + 1) =
        3 * m + 1 ∧
      Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m + 3) =
        3 * m + 2 := by
    intro m
    induction m with
    | zero =>
        have hc1 : Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) 1 = 1 := by
          rw [show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ,
            if_pos (hp_true0 0)]
          simp
        have hc2 : Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) 2 = 2 := by
          rw [show (2 : ℕ) = 1 + 1 by norm_num, Nat.count_succ,
            if_pos (hp_true1 0), hc1]
        have hc3 : Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) 3 = 2 := by
          rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.count_succ,
            if_neg (hp_false2 0), hc2]
        exact ⟨by simp, by simpa using hc1, by simpa using hc3⟩
    | succ m ih =>
        obtain ⟨ih0, ih1, ih3⟩ := ih
        have ht0 := hp_true0 m
        have ht1 := hp_true1 m
        have ht3 := hp_true3 m
        have hf2 := hp_false2 m
        have hf4 := hp_false4 m
        have ht5 : ∀ j, P12207947568547262448.f1 j ≠ 5 * m + 5 := by
          have h := hp_true0 (m + 1)
          rwa [show 5 * (m + 1) = 5 * m + 5 by ring] at h
        have ht6 : ∀ j, P12207947568547262448.f1 j ≠ 5 * m + 6 := by
          have h := hp_true1 (m + 1)
          rwa [show 5 * (m + 1) + 1 = 5 * m + 6 by ring] at h
        have hf7 : ¬ (∀ j, P12207947568547262448.f1 j ≠ 5 * m + 7) := by
          have h := hp_false2 (m + 1)
          rwa [show 5 * (m + 1) + 2 = 5 * m + 7 by ring] at h
        have e5 : Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x)
            (5 * m + 5) =
            Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m) + 3 := by
          rw [show 5 * m + 5 = (5 * m + 4) + 1 by omega, Nat.count_succ, if_neg hf4,
            show 5 * m + 4 = (5 * m + 3) + 1 by omega, Nat.count_succ, if_pos ht3,
            show 5 * m + 3 = (5 * m + 2) + 1 by omega, Nat.count_succ, if_neg hf2,
            show 5 * m + 2 = (5 * m + 1) + 1 by omega, Nat.count_succ, if_pos ht1,
            show 5 * m + 1 = (5 * m) + 1 by omega, Nat.count_succ, if_pos ht0]
        refine ⟨?_, ?_, ?_⟩
        · rw [show 5 * (m + 1) = 5 * m + 5 by ring, e5, ih0]
          ring
        · rw [show 5 * (m + 1) + 1 = (5 * m + 5) + 1 by ring, Nat.count_succ,
            if_pos ht5, e5, ih0]
          ring
        · rw [show 5 * (m + 1) + 3 = (5 * m + 7) + 1 by ring, Nat.count_succ,
            if_neg hf7, show 5 * m + 7 = (5 * m + 6) + 1 by ring, Nat.count_succ,
            if_pos ht6, show 5 * m + 6 = (5 * m + 5) + 1 by ring, Nat.count_succ,
            if_pos ht5, e5, ih0]
          ring
  have ha_eq : ∀ m : ℕ, P12207947568547262448.a (3 * m) = 5 * m ∧
      P12207947568547262448.a (3 * m + 1) = 5 * m + 1 ∧
      P12207947568547262448.a (3 * m + 2) = 5 * m + 3 := by
    intro m
    obtain ⟨hc0, hc1, hc2⟩ := hcount m
    refine ⟨?_, ?_, ?_⟩
    · have hnth : Nat.nth (fun x => ∀ j, P12207947568547262448.f1 j ≠ x)
          (Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m)) =
          5 * m := Nat.nth_count (hp_true0 m)
      rw [hc0] at hnth
      simp only [P12207947568547262448.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
    · have hnth : Nat.nth (fun x => ∀ j, P12207947568547262448.f1 j ≠ x)
          (Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m + 1)) =
          5 * m + 1 := Nat.nth_count (hp_true1 m)
      rw [hc1] at hnth
      simp only [P12207947568547262448.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
    · have hnth : Nat.nth (fun x => ∀ j, P12207947568547262448.f1 j ≠ x)
          (Nat.count (fun x => ∀ j, P12207947568547262448.f1 j ≠ x) (5 * m + 3)) =
          5 * m + 3 := Nat.nth_count (hp_true3 m)
      rw [hc2] at hnth
      simp only [P12207947568547262448.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
  have hb_seed0 : P4379332822883347461.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by norm_num)
    simpa [P4379332822883347461.a] using h
  have hb_seed1 : P4379332822883347461.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by norm_num)
    simpa [P4379332822883347461.a] using h
  have hb_seed2 : P4379332822883347461.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by norm_num)
    simpa [P4379332822883347461.a] using h
  have hb_seed3 : P4379332822883347461.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by norm_num)
    simpa [P4379332822883347461.a] using h
  have hrec : ∀ n : ℕ, 4 ≤ n → P4379332822883347461.a n =
      P4379332822883347461.a (n - 1) + P4379332822883347461.a (n - 3) -
        P4379332822883347461.a (n - 4) := by
    intro n hn
    have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [P4379332822883347461.a]
    rw [h]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have hb_eq : ∀ m : ℕ, P4379332822883347461.a (3 * m) = 5 * (m : ℤ) ∧
      P4379332822883347461.a (3 * m + 1) = 5 * (m : ℤ) + 1 ∧
      P4379332822883347461.a (3 * m + 2) = 5 * (m : ℤ) + 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨by simpa using hb_seed0, by simpa using hb_seed1,
            by simpa using hb_seed2⟩
        · have hm_pos : 1 ≤ m := by omega
          obtain ⟨hprev0, hprev1, hprev2⟩ := ih (m - 1) (by omega)
          have e1cast : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
            rw [Nat.cast_sub hm_pos]
            simp
          rw [e1cast] at hprev0 hprev1 hprev2
          have hfirst : P4379332822883347461.a (3 * m) = 5 * (m : ℤ) := by
            by_cases hm1 : m = 1
            · subst hm1
              simpa using hb_seed3
            · have hm2 : 2 ≤ m := by omega
              obtain ⟨hprev20, hprev21, hprev22⟩ := ih (m - 2) (by omega)
              have e2cast : (((m - 2 : ℕ)) : ℤ) = (m : ℤ) - 2 := by
                rw [Nat.cast_sub hm2]
                norm_num
              rw [e2cast] at hprev20 hprev21 hprev22
              rw [hrec (3 * m) (by omega),
                show 3 * m - 1 = 3 * (m - 1) + 2 by omega,
                show 3 * m - 3 = 3 * (m - 1) by omega,
                show 3 * m - 4 = 3 * (m - 2) + 2 by omega,
                hprev2, hprev0, hprev22]
              ring
          have hsecond : P4379332822883347461.a (3 * m + 1) =
              5 * (m : ℤ) + 1 := by
            rw [hrec (3 * m + 1) (by omega),
              show 3 * m + 1 - 1 = 3 * m by omega,
              show 3 * m + 1 - 3 = 3 * (m - 1) + 1 by omega,
              show 3 * m + 1 - 4 = 3 * (m - 1) by omega,
              hfirst, hprev1, hprev0]
            ring
          have hthird : P4379332822883347461.a (3 * m + 2) =
              5 * (m : ℤ) + 3 := by
            rw [hrec (3 * m + 2) (by omega),
              show 3 * m + 2 - 1 = 3 * m + 1 by omega,
              show 3 * m + 2 - 3 = 3 * (m - 1) + 2 by omega,
              show 3 * m + 2 - 4 = 3 * (m - 1) + 1 by omega,
              hsecond, hprev2, hprev1]
            ring
          exact ⟨hfirst, hsecond, hthird⟩
  simp only [A047220, Nat.add_sub_cancel]
  obtain ⟨m, r, hr, hn⟩ : ∃ m r : ℕ, r < 3 ∧ n = 3 * m + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hn
  obtain ⟨ha0, ha1, ha2⟩ := ha_eq m
  obtain ⟨hb_first, hb_second, hb_third⟩ := hb_eq m
  interval_cases r
  · simp only [Nat.add_zero]
    rw [ha0, hb_first]
    norm_cast
  · rw [ha1, hb_second]
    norm_cast
  · rw [ha2, hb_third]
    norm_cast
