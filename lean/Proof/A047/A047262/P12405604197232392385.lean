import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=1, a(1)=3` -/
theorem A047262.P12405604197232392385.correct : A047262.P12405604197232392385.Spec := by
  intro n
  classical
  have hf_shift : ∀ m : ℕ, A047262.P12405604197232392385.f1 (m + 2) =
      A047262.P12405604197232392385.f1 m + 6 := by
    intro m
    have hlen : [1, 3].length ≤ m + 2 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [1, 3]
      (fun n f => f (n - 2) + 6) (m + 2) hlen
    simpa [A047262.P12405604197232392385.f1,
      show m < m + 2 by omega] using h
  have hb_shift : ∀ m : ℕ, A047262.P17301446676815896594.a (m + 4) =
      A047262.P17301446676815896594.a m + 6 := by
    intro m
    have hlen : [0, 2, 4, 5].length ≤ m + 4 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 2, 4, 5]
      (fun n f => f (n - 4) + 6) (m + 4) hlen
    simpa [A047262.P17301446676815896594.a,
      show m < m + 4 by omega] using h
  have hf_seeds : A047262.P12405604197232392385.f1 0 = 1 ∧
      A047262.P12405604197232392385.f1 1 = 3 := by
    simp [A047262.P12405604197232392385.f1, SequenceMachineLib.rec_of_lt]
  have hb_seeds : A047262.P17301446676815896594.a 0 = 0 ∧
      A047262.P17301446676815896594.a 1 = 2 ∧
      A047262.P17301446676815896594.a 2 = 4 ∧
      A047262.P17301446676815896594.a 3 = 5 := by
    simp [A047262.P17301446676815896594.a, SequenceMachineLib.rec_of_lt]
  have hf_form : ∀ k : ℕ,
      A047262.P12405604197232392385.f1 (2 * k) = 6 * k + 1 ∧
      A047262.P12405604197232392385.f1 (2 * k + 1) = 6 * k + 3 := by
    intro k
    induction k with
    | zero => simp [hf_seeds.1, hf_seeds.2]
    | succ k ih =>
      constructor
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, hf_shift, ih.1]
        ring
      · have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [e, hf_shift, ih.2]
        ring
  have hb_form : ∀ k : ℕ,
      A047262.P17301446676815896594.a (4 * k) = 6 * k ∧
      A047262.P17301446676815896594.a (4 * k + 1) = 6 * k + 2 ∧
      A047262.P17301446676815896594.a (4 * k + 2) = 6 * k + 4 ∧
      A047262.P17301446676815896594.a (4 * k + 3) = 6 * k + 5 := by
    intro k
    induction k with
    | zero => simp [hb_seeds.1, hb_seeds.2.1, hb_seeds.2.2.1, hb_seeds.2.2.2]
    | succ k ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 4 * (k + 1) = (4 * k) + 4 := by ring
        rw [e, hb_shift, ih.1]
        ring
      · have e : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by ring
        rw [e, hb_shift, ih.2.1]
        ring
      · have e : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by ring
        rw [e, hb_shift, ih.2.2.1]
        ring
      · have e : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by ring
        rw [e, hb_shift, ih.2.2.2]
        ring
  have hP : ∀ x : ℕ, (∀ j : ℕ,
        A047262.P12405604197232392385.f1 j ≠ x) ↔
      (x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5) := by
    intro x
    constructor
    · intro hx
      have h1 : x % 6 ≠ 1 := by
        intro hm
        apply hx (2 * (x / 6))
        rw [(hf_form (x / 6)).1]
        omega
      have h3 : x % 6 ≠ 3 := by
        intro hm
        apply hx (2 * (x / 6) + 1)
        rw [(hf_form (x / 6)).2]
        omega
      have hlt : x % 6 < 6 := by omega
      omega
    · intro hx j hj
      obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      rcases hk with rfl | rfl
      · rw [(hf_form k).1] at hj
        have hm : x % 6 = 1 := by omega
        rcases hx with h | h | h | h <;> omega
      · rw [(hf_form k).2] at hj
        have hm : x % 6 = 3 := by omega
        rcases hx with h | h | h | h <;> omega
  have hq0 : ∀ k : ℕ, ((6 * k) % 6 = 0 ∨ (6 * k) % 6 = 2 ∨
      (6 * k) % 6 = 4 ∨ (6 * k) % 6 = 5) := by
    intro k
    exact Or.inl (by omega)
  have hq1 : ∀ k : ℕ, ¬((6 * k + 1) % 6 = 0 ∨ (6 * k + 1) % 6 = 2 ∨
      (6 * k + 1) % 6 = 4 ∨ (6 * k + 1) % 6 = 5) := by
    intro k
    omega
  have hq2 : ∀ k : ℕ, ((6 * k + 2) % 6 = 0 ∨ (6 * k + 2) % 6 = 2 ∨
      (6 * k + 2) % 6 = 4 ∨ (6 * k + 2) % 6 = 5) := by
    intro k
    exact Or.inr (Or.inl (by omega))
  have hq3 : ∀ k : ℕ, ¬((6 * k + 3) % 6 = 0 ∨ (6 * k + 3) % 6 = 2 ∨
      (6 * k + 3) % 6 = 4 ∨ (6 * k + 3) % 6 = 5) := by
    intro k
    omega
  have hq4 : ∀ k : ℕ, ((6 * k + 4) % 6 = 0 ∨ (6 * k + 4) % 6 = 2 ∨
      (6 * k + 4) % 6 = 4 ∨ (6 * k + 4) % 6 = 5) := by
    intro k
    exact Or.inr (Or.inr (Or.inl (by omega)))
  have hq5 : ∀ k : ℕ, ((6 * k + 5) % 6 = 0 ∨ (6 * k + 5) % 6 = 2 ∨
      (6 * k + 5) % 6 = 4 ∨ (6 * k + 5) % 6 = 5) := by
    intro k
    exact Or.inr (Or.inr (Or.inr (by omega)))
  have expand2 : ∀ k : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k + 2) =
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k) + 1 := by
    intro k
    rw [show 6 * k + 2 = (6 * k + 1) + 1 by ring]
    simp only [Nat.count_succ]
    simp [hq0 k, hq1 k] <;> omega
  have expand4 : ∀ k : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k + 4) =
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k) + 2 := by
    intro k
    rw [show 6 * k + 4 = (6 * k + 3) + 1 by ring]
    simp only [Nat.count_succ]
    simp [hq0 k, hq1 k, hq2 k, hq3 k] <;> omega
  have expand5 : ∀ k : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k + 5) =
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k) + 3 := by
    intro k
    rw [show 6 * k + 5 = (6 * k + 4) + 1 by ring]
    simp only [Nat.count_succ]
    simp [hq0 k, hq1 k, hq2 k, hq3 k, hq4 k] <;> omega
  have expand6 : ∀ k : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k + 6) =
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
        x % 6 = 4 ∨ x % 6 = 5) (6 * k) + 4 := by
    intro k
    rw [show 6 * k + 6 = (6 * k + 5) + 1 by ring]
    simp only [Nat.count_succ]
    simp [hq0 k, hq1 k, hq2 k, hq3 k, hq4 k, hq5 k] <;> omega
  have hcountQ : ∀ k : ℕ,
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) (6 * k) = 4 * k ∧
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) (6 * k + 2) = 4 * k + 1 ∧
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) (6 * k + 4) = 4 * k + 2 ∧
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) (6 * k + 5) = 4 * k + 3 := by
    intro k
    induction k with
    | zero => refine ⟨by decide, by decide, by decide, by decide⟩
    | succ k ih =>
      have hbase : Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨
          x % 6 = 4 ∨ x % 6 = 5) (6 * (k + 1)) = 4 * (k + 1) := by
        rw [show 6 * (k + 1) = 6 * k + 6 by ring, expand6 k, ih.1]
        ring
      refine ⟨hbase, ?_, ?_, ?_⟩
      · rw [expand2 (k + 1), hbase]
      · rw [expand4 (k + 1), hbase]
      · rw [expand5 (k + 1), hbase]
  have hPredEq : (fun x : ℕ => ∀ j : ℕ,
        A047262.P12405604197232392385.f1 j ≠ x) =
      (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5) := by
    funext x
    apply propext
    exact hP x
  have haQ : ∀ m : ℕ, A047262.P12405604197232392385.a m =
      Nat.nth (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) m := by
    intro m
    simp only [A047262.P12405604197232392385.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hPredEq] <;> congr 1
  have hbQ : ∀ m : ℕ, (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
        x % 6 = 5) (A047262.P17301446676815896594.a m) := by
    intro m
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 4 * k ∨ m = 4 * k + 1 ∨
        m = 4 * k + 2 ∨ m = 4 * k + 3 := ⟨m / 4, by omega⟩
    rcases hk with rfl | rfl | rfl | rfl
    · rw [(hb_form k).1]
      exact Or.inl (by omega)
    · rw [(hb_form k).2.1]
      exact Or.inr (Or.inl (by omega))
    · rw [(hb_form k).2.2.1]
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [(hb_form k).2.2.2]
      exact Or.inr (Or.inr (Or.inr (by omega)))
  have hbcount : ∀ m : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨
        x % 6 = 2 ∨ x % 6 = 4 ∨ x % 6 = 5)
      (A047262.P17301446676815896594.a m) = m := by
    intro m
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 4 * k ∨ m = 4 * k + 1 ∨
        m = 4 * k + 2 ∨ m = 4 * k + 3 := ⟨m / 4, by omega⟩
    rcases hk with rfl | rfl | rfl | rfl
    · rw [(hb_form k).1]
      exact (hcountQ k).1
    · rw [(hb_form k).2.1]
      exact (hcountQ k).2.1
    · rw [(hb_form k).2.2.1]
      exact (hcountQ k).2.2.1
    · rw [(hb_form k).2.2.2]
      exact (hcountQ k).2.2.2
  have key : A047262.P12405604197232392385.a n =
      A047262.P17301446676815896594.a n := by
    rw [haQ n]
    have h : Nat.nth (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
          x % 6 = 5)
        (Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 ∨
          x % 6 = 5) (A047262.P17301446676815896594.a n)) =
        A047262.P17301446676815896594.a n :=
      Nat.nth_count (hbQ n)
    rwa [hbcount n] at h
  have hgoal : (A047262.P12405604197232392385.a n : ℤ) =
      (A047262.P17301446676815896594.a n : ℤ) := by
    exact_mod_cast key
  simpa [A047262] using hgoal
