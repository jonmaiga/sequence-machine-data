import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=1, a(1)=2` -/
theorem A047250.P1362375883268891309.correct : A047250.P1362375883268891309.Spec := by
  classical
  have hf0 : P1362375883268891309.f1 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 2] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := 0) (by simp)
    unfold P1362375883268891309.f1
    rw [h0]
    simp
  have hf1 : P1362375883268891309.f1 1 = 2 := by
    have h1 := SequenceMachineLib.rec_of_lt ([1, 2] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := 1) (by simp)
    unfold P1362375883268891309.f1
    rw [h1]
    simp
  have hf_step : ∀ n, P1362375883268891309.f1 (n + 2) = P1362375883268891309.f1 n + 6 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([1, 2] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := n + 2) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P1362375883268891309.f1
    rw [hrec]
    simp
  have hf_pair : ∀ q, P1362375883268891309.f1 (2 * q) = 6 * q + 1 ∧ P1362375883268891309.f1 (2 * q + 1) = 6 * q + 2 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hf0
      · simpa using hf1
    | succ q ih =>
      refine ⟨?_, ?_⟩
      · rw [show 2 * (q + 1) = 2 * q + 2 by ring, hf_step (2 * q), ih.1]
        ring
      · rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, hf_step (2 * q + 1), ih.2]
        ring
  have hf_form : ∀ n, P1362375883268891309.f1 n = 6 * (n / 2) + (n % 2) + 1 := by
    intro n
    have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hcase : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hdecomp : n = 2 * (n / 2) + (n % 2) := by omega
    rcases hcase with hm | hm
    · have hn : n = 2 * (n / 2) := by omega
      have h := (hf_pair (n / 2)).1
      rw [← hn] at h
      omega
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have h := (hf_pair (n / 2)).2
      rw [← hn] at h
      omega
  have hg0 : A047250.P17730186097441094621.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 0) (by simp)
    unfold A047250.P17730186097441094621.a
    rw [h0]
    simp
  have hg1 : A047250.P17730186097441094621.a 1 = 3 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 1) (by simp)
    unfold A047250.P17730186097441094621.a
    rw [h1]
    simp
  have hg2 : A047250.P17730186097441094621.a 2 = 4 := by
    have h2 := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 2) (by simp)
    unfold A047250.P17730186097441094621.a
    rw [h2]
    simp
  have hg3 : A047250.P17730186097441094621.a 3 = 5 := by
    have h3 := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 3) (by simp)
    unfold A047250.P17730186097441094621.a
    rw [h3]
    simp
  have hg_step : ∀ n, A047250.P17730186097441094621.a (n + 4) = A047250.P17730186097441094621.a n + 6 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := n + 4) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold A047250.P17730186097441094621.a
    rw [hrec]
    simp
  have hg_quad : ∀ q, A047250.P17730186097441094621.a (4 * q) = 6 * q ∧ A047250.P17730186097441094621.a (4 * q + 1) = 6 * q + 3 ∧ A047250.P17730186097441094621.a (4 * q + 2) = 6 * q + 4 ∧ A047250.P17730186097441094621.a (4 * q + 3) = 6 * q + 5 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hg0
      · simpa using hg1
      · simpa using hg2
      · simpa using hg3
    | succ q ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (q + 1) = 4 * q + 4 by ring, hg_step (4 * q), ih.1]
        ring
      · rw [show 4 * (q + 1) + 1 = (4 * q + 1) + 4 by ring, hg_step (4 * q + 1), ih.2.1]
        ring
      · rw [show 4 * (q + 1) + 2 = (4 * q + 2) + 4 by ring, hg_step (4 * q + 2), ih.2.2.1]
        ring
      · rw [show 4 * (q + 1) + 3 = (4 * q + 3) + 4 by ring, hg_step (4 * q + 3), ih.2.2.2]
        ring
  have hp_iff : ∀ x, (∀ j, P1362375883268891309.f1 j ≠ x) ↔ x % 6 = 0 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      have hne1 : x % 6 ≠ 1 := by
        intro h1
        apply hx (2 * (x / 6))
        rw [(hf_pair (x / 6)).1]
        omega
      have hne2 : x % 6 ≠ 2 := by
        intro h2
        apply hx (2 * (x / 6) + 1)
        rw [(hf_pair (x / 6)).2]
        omega
      have hlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
      omega
    · intro hx j hj
      have hform := hf_form j
      rw [hj] at hform
      omega
  have hptrue : ∀ m, m % 6 = 0 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 → ∀ j, P1362375883268891309.f1 j ≠ m := by
    intro m hm
    exact (hp_iff m).mpr hm
  have hpfalse : ∀ m, m % 6 = 1 ∨ m % 6 = 2 → ¬ (∀ j, P1362375883268891309.f1 j ≠ m) := by
    intro m hm hpm
    have h2 := (hp_iff m).mp hpm
    omega
  have hunbounded : ∀ N, ∃ x, N ≤ x ∧ (∀ j, P1362375883268891309.f1 j ≠ x) := by
    intro N
    exact ⟨6 * (N + 1), by omega, (hp_iff _).mpr (by omega)⟩
  have hinfinite : Set.Infinite {x | ∀ j, P1362375883268891309.f1 j ≠ x} := by
    first
      | (apply Set.infinite_of_forall_exists_gt; intro N; refine ⟨6 * (N + 1), ?_, by omega⟩; show ∀ j, P1362375883268891309.f1 j ≠ 6 * (N + 1); rw [hp_iff]; omega)
      | (apply Set.Infinite.of_forall_exists_gt; intro N; refine ⟨6 * (N + 1), ?_, by omega⟩; show ∀ j, P1362375883268891309.f1 j ≠ 6 * (N + 1); rw [hp_iff]; omega)
      | (apply Set.infinite_of_forall_exists_gt; intro N; exact ⟨6 * (N + 1), (hp_iff _).mpr (by omega), by omega⟩)
  have hcount_true : ∀ m, (∀ j, P1362375883268891309.f1 j ≠ m) → Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (m + 1) = Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_false : ∀ m, ¬ (∀ j, P1362375883268891309.f1 j ≠ m) → Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (m + 1) = Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) m := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_pack : ∀ q, Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q) = 4 * q ∧ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 3) = 4 * q + 1 ∧ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 4) = 4 * q + 2 ∧ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 5) = 4 * q + 3 := by
    intro q
    induction q with
    | zero =>
      have c0 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 0 = 0 := by simp
      have c1 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 1 = 1 := by
        rw [show (1 : ℕ) = 0 + 1 by norm_num, hcount_true 0 ((hp_iff 0).mpr (by decide)), c0]
      have c2 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 2 = 1 := by
        rw [show (2 : ℕ) = 1 + 1 by norm_num, hcount_false 1 (hpfalse 1 (by decide)), c1]
      have c3 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 3 = 1 := by
        rw [show (3 : ℕ) = 2 + 1 by norm_num, hcount_false 2 (hpfalse 2 (by decide)), c2]
      have c4 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 4 = 2 := by
        rw [show (4 : ℕ) = 3 + 1 by norm_num, hcount_true 3 ((hp_iff 3).mpr (by decide)), c3]
      have c5 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) 5 = 3 := by
        rw [show (5 : ℕ) = 4 + 1 by norm_num, hcount_true 4 ((hp_iff 4).mpr (by decide)), c4]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using c0
      · simpa using c3
      · simpa using c4
      · simpa using c5
    | succ q ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have s6 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 6) = 4 * q + 4 := by
        rw [show 6 * q + 6 = (6 * q + 5) + 1 by ring, hcount_true (6 * q + 5) ((hp_iff (6 * q + 5)).mpr (by omega)), h3]
      have s7 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 7) = 4 * q + 5 := by
        rw [show 6 * q + 7 = (6 * q + 6) + 1 by ring, hcount_true (6 * q + 6) ((hp_iff (6 * q + 6)).mpr (by omega)), s6]
      have s8 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 8) = 4 * q + 5 := by
        rw [show 6 * q + 8 = (6 * q + 7) + 1 by ring, hcount_false (6 * q + 7) (hpfalse (6 * q + 7) (by omega)), s7]
      have s9 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 9) = 4 * q + 5 := by
        rw [show 6 * q + 9 = (6 * q + 8) + 1 by ring, hcount_false (6 * q + 8) (hpfalse (6 * q + 8) (by omega)), s8]
      have s10 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 10) = 4 * q + 6 := by
        rw [show 6 * q + 10 = (6 * q + 9) + 1 by ring, hcount_true (6 * q + 9) ((hp_iff (6 * q + 9)).mpr (by omega)), s9]
      have s11 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (6 * q + 11) = 4 * q + 7 := by
        rw [show 6 * q + 11 = (6 * q + 10) + 1 by ring, hcount_true (6 * q + 10) ((hp_iff (6 * q + 10)).mpr (by omega)), s10]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 6 * (q + 1) = 6 * q + 6 by ring, s6]
        ring
      · rw [show 6 * (q + 1) + 3 = 6 * q + 9 by ring, s9]
        ring
      · rw [show 6 * (q + 1) + 4 = 6 * q + 10 by ring, s10]
        ring
      · rw [show 6 * (q + 1) + 5 = 6 * q + 11 by ring, s11]
        ring
  have hmain : ∀ n, Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (A047250.P17730186097441094621.a n) = n ∧ (∀ j, P1362375883268891309.f1 j ≠ A047250.P17730186097441094621.a n) := by
    intro n
    have hdecomp : n = 4 * (n / 4) + (n % 4) := by omega
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hcase : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcase with hm | hm | hm | hm
    · have hn : n = 4 * (n / 4) := by omega
      have hg_eq := (hg_quad (n / 4)).1
      rw [← hn] at hg_eq
      have hc := (hcount_pack (n / 4)).1
      constructor
      · rw [hg_eq, hc]
        omega
      · rw [hp_iff, hg_eq]
        omega
    · have hn : n = 4 * (n / 4) + 1 := by omega
      have hg_eq := (hg_quad (n / 4)).2.1
      rw [← hn] at hg_eq
      have hc := (hcount_pack (n / 4)).2.1
      constructor
      · rw [hg_eq, hc]
        omega
      · rw [hp_iff, hg_eq]
        omega
    · have hn : n = 4 * (n / 4) + 2 := by omega
      have hg_eq := (hg_quad (n / 4)).2.2.1
      rw [← hn] at hg_eq
      have hc := (hcount_pack (n / 4)).2.2.1
      constructor
      · rw [hg_eq, hc]
        omega
      · rw [hp_iff, hg_eq]
        omega
    · have hn : n = 4 * (n / 4) + 3 := by omega
      have hg_eq := (hg_quad (n / 4)).2.2.2
      rw [← hn] at hg_eq
      have hc := (hcount_pack (n / 4)).2.2.2
      constructor
      · rw [hg_eq, hc]
        omega
      · rw [hp_iff, hg_eq]
        omega
  have hcount_nth : ∀ n, Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n) = n := by
    intro n
    first
      | exact Nat.count_nth_of_infinite hinfinite n
      | exact Nat.count_nth hinfinite n
      | exact Nat.count_nth_of_infinite hinfinite
      | exact Nat.count_nth hinfinite
      | exact Nat.count_nth_ofInfinite hinfinite n
      | exact Nat.count_nth_ofInfinite hinfinite
      | exact?
  have hnth_mem : ∀ n, ∀ j, P1362375883268891309.f1 j ≠ Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n := by
    intro n
    first
      | exact Nat.nth_mem_of_infinite hinfinite n
      | exact Nat.nth_mem_of_infinite hinfinite
      | exact Nat.nth_mem hinfinite n
      | exact Nat.nth_mem hinfinite
      | exact Nat.nth_mem_ofInfinite hinfinite n
      | exact Nat.nth_mem_ofInfinite hinfinite
      | exact?
  have hcount_mono_k : ∀ (k a : ℕ), Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) a ≤ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (a + k) := by
    intro k
    induction k with
    | zero =>
      intro a
      simp
    | succ k ih =>
      intro a
      have h1 := ih a
      have h2 : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (a + k) ≤ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (a + k + 1) := by
        rw [Nat.count_succ]
        by_cases hh : (∀ j, P1362375883268891309.f1 j ≠ a + k) <;> simp [hh] <;> omega
      have he : a + (k + 1) = a + k + 1 := by ring
      rw [he]
      exact le_trans h1 h2
  have hcount_mono : ∀ {a b : ℕ}, a ≤ b → Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) a ≤ Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) b := by
    intro a b hab
    have hk : b = a + (b - a) := by omega
    rw [hk]
    exact hcount_mono_k (b - a) a
  have hnth : ∀ n, Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n = A047250.P17730186097441094621.a n := by
    intro n
    rcases lt_trichotomy (Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n) (A047250.P17730186097441094621.a n) with hlt | heq | hgt
    · have hstep : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n + 1) = n + 1 := by
        rw [Nat.count_succ]
        simp [hnth_mem n, hcount_nth n]
      have hle := hcount_mono (a := Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n + 1) (b := A047250.P17730186097441094621.a n) (by omega)
      rw [hstep, (hmain n).1] at hle
      omega
    · exact heq
    · have hstep : Nat.count (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) (A047250.P17730186097441094621.a n + 1) = n + 1 := by
        rw [Nat.count_succ]
        simp [(hmain n).2, (hmain n).1]
      have hle := hcount_mono (a := A047250.P17730186097441094621.a n + 1) (b := Nat.nth (fun x => ∀ j, P1362375883268891309.f1 j ≠ x) n) (by omega)
      rw [hstep, hcount_nth n] at hle
      omega
  have ha_eq : ∀ n, P1362375883268891309.a n = A047250.P17730186097441094621.a n := by
    intro n
    unfold P1362375883268891309.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  intro n
  unfold A047250
  rw [show n + 1 - 1 = n by omega, ha_eq n]
