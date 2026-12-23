import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+3-(2*n)%7]` -/
theorem A047280.P5027885635771532186.correct : A047280.P5027885635771532186.Spec := by
  intro n
  have hf : ∀ x : ℕ, A047280.P5027885635771532186.f1 x =
      (x + 3 : ℤ) - ((2 * x % 7 : ℕ) : ℤ) := by
    intro x
    simp [A047280.P5027885635771532186.f1]
  have hrecord : ∀ j : ℕ,
      (∀ l < j, A047280.P5027885635771532186.f1 l <
        A047280.P5027885635771532186.f1 j) ↔
        j % 7 = 0 ∨ j % 7 = 4 := by
    intro j
    constructor
    · intro hj
      by_contra hcon
      push Not at hcon
      have hr : j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 5 ∨
          j % 7 = 6 := by omega
      rcases hr with hr | hr | hr | hr | hr
      · have hlt := hj (j - 1) (by omega)
        rw [hf (j - 1), hf j] at hlt
        have e1 : (2 * (j - 1)) % 7 = 0 := by omega
        have e2 : (2 * j) % 7 = 2 := by omega
        rw [e1, e2] at hlt
        omega
      · have hlt := hj (j - 2) (by omega)
        rw [hf (j - 2), hf j] at hlt
        have e1 : (2 * (j - 2)) % 7 = 0 := by omega
        have e2 : (2 * j) % 7 = 4 := by omega
        rw [e1, e2] at hlt
        omega
      · have hlt := hj (j - 3) (by omega)
        rw [hf (j - 3), hf j] at hlt
        have e1 : (2 * (j - 3)) % 7 = 0 := by omega
        have e2 : (2 * j) % 7 = 6 := by omega
        rw [e1, e2] at hlt
        omega
      · have hlt := hj (j - 1) (by omega)
        rw [hf (j - 1), hf j] at hlt
        have e1 : (2 * (j - 1)) % 7 = 1 := by omega
        have e2 : (2 * j) % 7 = 3 := by omega
        rw [e1, e2] at hlt
        omega
      · have hlt := hj (j - 2) (by omega)
        rw [hf (j - 2), hf j] at hlt
        have e1 : (2 * (j - 2)) % 7 = 1 := by omega
        have e2 : (2 * j) % 7 = 5 := by omega
        rw [e1, e2] at hlt
        omega
    · intro hr
      rcases hr with hr | hr
      · intro l hl
        rw [hf l, hf j]
        have e2 : (2 * j) % 7 = 0 := by omega
        have e1 : (2 * l) % 7 ≤ 6 := by omega
        rw [e2]
        omega
      · intro l hl
        rw [hf l, hf j]
        have ej : (2 * j) % 7 = 1 := by omega
        rw [ej]
        have hcases : l ≤ j - 5 ∨ l = j - 4 ∨ l = j - 3 ∨ l = j - 2 ∨
            l = j - 1 := by omega
        rcases hcases with hc | hc | hc | hc | hc
        · have e1 : (2 * l) % 7 ≤ 6 := by omega
          omega
        · have e1 : (2 * l) % 7 = 0 := by omega
          rw [e1]
          omega
        · have e1 : (2 * l) % 7 = 2 := by omega
          rw [e1]
          omega
        · have e1 : (2 * l) % 7 = 4 := by omega
          rw [e1]
          omega
        · have e1 : (2 * l) % 7 = 6 := by omega
          rw [e1]
          omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j) m =
        2 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 ≤ 4 then 1 else 2) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hpm : ∀ l < m, A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 m
      · rw [if_pos hpm]
        have hr := (hrecord m).mp hpm
        split_ifs <;> omega
      · rw [if_neg hpm]
        have hnr : ¬ (m % 7 = 0 ∨ m % 7 = 4) :=
          fun hr => hpm ((hrecord m).mpr hr)
        have hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 5 ∨
            m % 7 = 6 := by omega
        split_ifs <;> omega
  have hcount0 : ∀ q : ℕ,
      Nat.count (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j) (7 * q) = 2 * q := by
    intro q
    have h := hcount (7 * q)
    have hd : (7 * q) / 7 = q := by omega
    have hm : (7 * q) % 7 = 0 := by omega
    rw [hd, hm] at h
    simpa using h
  have hcount1 : ∀ q : ℕ,
      Nat.count (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j) (7 * q + 4) = 2 * q + 1 := by
    intro q
    have h := hcount (7 * q + 4)
    have hd : (7 * q + 4) / 7 = q := by omega
    have hm : (7 * q + 4) % 7 = 4 := by omega
    rw [hd, hm] at h
    simpa using h
  have hnth0 : ∀ q : ℕ,
      Nat.nth (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j) (2 * q) = 7 * q := by
    intro q
    have hp : ∀ l < 7 * q, A047280.P5027885635771532186.f1 l <
        A047280.P5027885635771532186.f1 (7 * q) :=
      (hrecord _).mpr (Or.inl (by omega))
    have h : Nat.nth (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j)
        (Nat.count (fun j => ∀ l < j,
          A047280.P5027885635771532186.f1 l <
            A047280.P5027885635771532186.f1 j) (7 * q)) = 7 * q :=
      Nat.nth_count hp
    rwa [hcount0 q] at h
  have hnth1 : ∀ q : ℕ,
      Nat.nth (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j) (2 * q + 1) = 7 * q + 4 := by
    intro q
    have hp : ∀ l < 7 * q + 4, A047280.P5027885635771532186.f1 l <
        A047280.P5027885635771532186.f1 (7 * q + 4) :=
      (hrecord _).mpr (Or.inr (by omega))
    have h : Nat.nth (fun j => ∀ l < j,
        A047280.P5027885635771532186.f1 l <
          A047280.P5027885635771532186.f1 j)
        (Nat.count (fun j => ∀ l < j,
          A047280.P5027885635771532186.f1 l <
            A047280.P5027885635771532186.f1 j) (7 * q + 4)) = 7 * q + 4 :=
      Nat.nth_count hp
    rwa [hcount1 q] at h
  have haDef : ∀ k : ℕ, A047280.P12146941231578351570.a k =
      SequenceMachineLib.rec [3] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) k :=
    fun k => rfl
  have hrec : ∀ k : ℕ, 1 ≤ k →
      A047280.P12146941231578351570.a k =
        (7 * (k + 1) : ℤ) - A047280.P12146941231578351570.a (k - 1) - 5 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [3]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hk
    have hlt : k - 1 < k := by omega
    rw [haDef k, haDef (k - 1)]
    simpa [hlt] using h
  have ht : ∀ q : ℕ,
      A047280.P12146941231578351570.a (2 * q) = 7 * (q : ℤ) + 3 ∧
      A047280.P12146941231578351570.a (2 * q + 1) = 7 * (q : ℤ) + 6 := by
    intro q
    induction q with
    | zero =>
      have h0 : A047280.P12146941231578351570.a 0 = 3 := by
        rw [haDef 0]
        exact SequenceMachineLib.rec_of_lt [3]
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (by decide)
      constructor
      · simpa using h0
      · have hr1 := hrec 1 (by omega)
        rw [show (1 : ℕ) - 1 = 0 by omega, h0] at hr1
        norm_num at hr1
        simpa using hr1
    | succ q ih =>
      have heven : A047280.P12146941231578351570.a (2 * q + 2) =
          7 * (q : ℤ) + 10 := by
        have hk := hrec (2 * q + 2) (by omega)
        rw [show (2 * q + 2) - 1 = 2 * q + 1 by omega, ih.2] at hk
        rw [hk]
        push_cast
        ring
      constructor
      · rw [show 2 * (q + 1) = 2 * q + 2 by ring, heven]
        push_cast
        ring
      · have hk := hrec (2 * q + 3) (by omega)
        rw [show (2 * q + 3) - 1 = 2 * q + 2 by omega, heven] at hk
        rw [show 2 * (q + 1) + 1 = 2 * q + 3 by ring, hk]
        push_cast
        ring
  have hA : A047280 (n + 1) =
      A047280.P12146941231578351570.a n := by
    simp [A047280]
  rw [hA]
  obtain ⟨q, rfl | rfl⟩ : ∃ q, n = 2 * q ∨ n = 2 * q + 1 :=
    ⟨n / 2, by omega⟩
  · have ha : A047280.P5027885635771532186.a (2 * q) =
        7 * (q : ℤ) + 3 := by
      simp only [A047280.P5027885635771532186.a,
        SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth0 q]
      rw [hf (7 * q)]
      have e : (2 * (7 * q)) % 7 = 0 := by omega
      rw [e]
      push_cast
      ring
    rw [ha, (ht q).1]
  · have ha : A047280.P5027885635771532186.a (2 * q + 1) =
        7 * (q : ℤ) + 6 := by
      simp only [A047280.P5027885635771532186.a,
        SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth1 q]
      rw [hf (7 * q + 4)]
      have e : (2 * (7 * q + 4)) % 7 = 1 := by omega
      rw [e]
      push_cast
      ring
    rw [ha, (ht q).2]
