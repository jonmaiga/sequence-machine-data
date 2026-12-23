import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, n*(n+1)%6]` -/
theorem A047227.P17465542558830097466.correct : A047227.P17465542558830097466.Spec := by
  intro n
  have hpred : ∀ j : ℕ, (j < j * ((j + 1) % 6)) ↔
      (j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4) := by
    intro j
    have hc : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by
      omega
    rcases hc with h | h | h | h | h | h
    · have h2 : (j + 1) % 6 = 1 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
    · have h2 : (j + 1) % 6 = 2 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
    · have h2 : (j + 1) % 6 = 3 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
    · have h2 : (j + 1) % 6 = 4 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
    · have h2 : (j + 1) % 6 = 5 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
    · have h2 : (j + 1) % 6 = 0 := by omega
      rw [h2]
      constructor <;> intro hj <;> omega
  have hstep : ∀ y : ℕ,
      Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (y + 1) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) y +
          (if y < y * ((y + 1) % 6) then 1 else 0) := by
    intro y
    exact Nat.count_succ _ _
  have hI0 : ∀ q : ℕ, (if 6 * q < 6 * q * ((6 * q + 1) % 6) then 1 else 0) = 0 := by
    intro q
    have hn : ¬ (6 * q < 6 * q * ((6 * q + 1) % 6)) := by
      intro hc
      have hd := (hpred (6 * q)).mp hc
      have hm : (6 * q) % 6 = 0 := by omega
      omega
    simp [hn]
  have hI1 : ∀ q : ℕ,
      (if 6 * q + 1 < (6 * q + 1) * (((6 * q + 1) + 1) % 6) then 1 else 0) = 1 := by
    intro q
    have hp : 6 * q + 1 < (6 * q + 1) * (((6 * q + 1) + 1) % 6) :=
      (hpred (6 * q + 1)).mpr (Or.inl (by omega))
    simp [hp]
  have hI2 : ∀ q : ℕ,
      (if 6 * q + 2 < (6 * q + 2) * (((6 * q + 2) + 1) % 6) then 1 else 0) = 1 := by
    intro q
    have hp : 6 * q + 2 < (6 * q + 2) * (((6 * q + 2) + 1) % 6) :=
      (hpred (6 * q + 2)).mpr (Or.inr (Or.inl (by omega)))
    simp [hp]
  have hI3 : ∀ q : ℕ,
      (if 6 * q + 3 < (6 * q + 3) * (((6 * q + 3) + 1) % 6) then 1 else 0) = 1 := by
    intro q
    have hp : 6 * q + 3 < (6 * q + 3) * (((6 * q + 3) + 1) % 6) :=
      (hpred (6 * q + 3)).mpr (Or.inr (Or.inr (Or.inl (by omega))))
    simp [hp]
  have hI4 : ∀ q : ℕ,
      (if 6 * q + 4 < (6 * q + 4) * (((6 * q + 4) + 1) % 6) then 1 else 0) = 1 := by
    intro q
    have hp : 6 * q + 4 < (6 * q + 4) * (((6 * q + 4) + 1) % 6) :=
      (hpred (6 * q + 4)).mpr (Or.inr (Or.inr (Or.inr (by omega))))
    simp [hp]
  have hI5 : ∀ q : ℕ,
      (if 6 * q + 5 < (6 * q + 5) * (((6 * q + 5) + 1) % 6) then 1 else 0) = 0 := by
    intro q
    have hn : ¬ (6 * q + 5 < (6 * q + 5) * (((6 * q + 5) + 1) % 6)) := by
      intro hc
      have hd := (hpred (6 * q + 5)).mp hc
      have hm : (6 * q + 5) % 6 = 5 := by omega
      omega
    simp [hn]
  have hcount6 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 6) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q) + 4 := by
    intro q
    have e5 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 6) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 5) +
          (if 6 * q + 5 < (6 * q + 5) * (((6 * q + 5) + 1) % 6) then 1 else 0) := by
      rw [show 6 * q + 6 = (6 * q + 5) + 1 by omega]
      exact hstep _
    have e4 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 5) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 4) +
          (if 6 * q + 4 < (6 * q + 4) * (((6 * q + 4) + 1) % 6) then 1 else 0) := by
      rw [show 6 * q + 5 = (6 * q + 4) + 1 by omega]
      exact hstep _
    have e3 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 4) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 3) +
          (if 6 * q + 3 < (6 * q + 3) * (((6 * q + 3) + 1) % 6) then 1 else 0) := by
      rw [show 6 * q + 4 = (6 * q + 3) + 1 by omega]
      exact hstep _
    have e2 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 3) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 2) +
          (if 6 * q + 2 < (6 * q + 2) * (((6 * q + 2) + 1) % 6) then 1 else 0) := by
      rw [show 6 * q + 3 = (6 * q + 2) + 1 by omega]
      exact hstep _
    have e1 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 2) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 1) +
          (if 6 * q + 1 < (6 * q + 1) * (((6 * q + 1) + 1) % 6) then 1 else 0) := by
      rw [show 6 * q + 2 = (6 * q + 1) + 1 by omega]
      exact hstep _
    have e0 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q + 1) =
        Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q) +
          (if 6 * q < 6 * q * ((6 * q + 1) % 6) then 1 else 0) :=
      hstep _
    rw [e5, e4, e3, e2, e1, e0, hI5 q, hI4 q, hI3 q, hI2 q, hI1 q, hI0 q]
  have hcount6q : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * q) = 4 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have he : 6 * (q + 1) = 6 * q + 6 := by ring
      rw [he, hcount6 q, ih]
      ring
  have hcountb : ∀ m : ℕ,
      Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + (m % 4) + 1) = m := by
    intro m
    have hm_eq : 4 * (m / 4) + m % 4 = m := by omega
    have hc : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · have hb : 6 * (m / 4) + (m % 4) + 1 = 6 * (m / 4) + 1 := by omega
      have e0 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4)) +
            (if 6 * (m / 4) < 6 * (m / 4) * ((6 * (m / 4) + 1) % 6) then 1 else 0) :=
        hstep _
      rw [hb, e0, hI0 _, hcount6q]
      omega
    · have hb : 6 * (m / 4) + (m % 4) + 1 = 6 * (m / 4) + 2 := by omega
      have e1 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 2) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) +
            (if 6 * (m / 4) + 1 < (6 * (m / 4) + 1) * (((6 * (m / 4) + 1) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 2 = (6 * (m / 4) + 1) + 1 by omega]
        exact hstep _
      have e0 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4)) +
            (if 6 * (m / 4) < 6 * (m / 4) * ((6 * (m / 4) + 1) % 6) then 1 else 0) :=
        hstep _
      rw [hb, e1, e0, hI1 _, hI0 _, hcount6q]
      omega
    · have hb : 6 * (m / 4) + (m % 4) + 1 = 6 * (m / 4) + 3 := by omega
      have e2 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 3) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 2) +
            (if 6 * (m / 4) + 2 < (6 * (m / 4) + 2) * (((6 * (m / 4) + 2) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 3 = (6 * (m / 4) + 2) + 1 by omega]
        exact hstep _
      have e1 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 2) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) +
            (if 6 * (m / 4) + 1 < (6 * (m / 4) + 1) * (((6 * (m / 4) + 1) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 2 = (6 * (m / 4) + 1) + 1 by omega]
        exact hstep _
      have e0 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4)) +
            (if 6 * (m / 4) < 6 * (m / 4) * ((6 * (m / 4) + 1) % 6) then 1 else 0) :=
        hstep _
      rw [hb, e2, e1, e0, hI2 _, hI1 _, hI0 _, hcount6q]
      omega
    · have hb : 6 * (m / 4) + (m % 4) + 1 = 6 * (m / 4) + 4 := by omega
      have e3 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 4) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 3) +
            (if 6 * (m / 4) + 3 < (6 * (m / 4) + 3) * (((6 * (m / 4) + 3) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 4 = (6 * (m / 4) + 3) + 1 by omega]
        exact hstep _
      have e2 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 3) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 2) +
            (if 6 * (m / 4) + 2 < (6 * (m / 4) + 2) * (((6 * (m / 4) + 2) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 3 = (6 * (m / 4) + 2) + 1 by omega]
        exact hstep _
      have e1 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 2) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) +
            (if 6 * (m / 4) + 1 < (6 * (m / 4) + 1) * (((6 * (m / 4) + 1) + 1) % 6) then 1 else 0) := by
        rw [show 6 * (m / 4) + 2 = (6 * (m / 4) + 1) + 1 by omega]
        exact hstep _
      have e0 : Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + 1) =
          Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4)) +
            (if 6 * (m / 4) < 6 * (m / 4) * ((6 * (m / 4) + 1) % 6) then 1 else 0) :=
        hstep _
      rw [hb, e3, e2, e1, e0, hI3 _, hI2 _, hI1 _, hI0 _, hcount6q]
      omega
  have hnth : ∀ m : ℕ,
      Nat.nth (fun j : ℕ => j < j * ((j + 1) % 6)) m = 6 * (m / 4) + (m % 4) + 1 := by
    intro m
    have hpm : (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + (m % 4) + 1) :=
      (hpred _).mpr (by omega)
    have h : Nat.nth (fun j : ℕ => j < j * ((j + 1) % 6))
        (Nat.count (fun j : ℕ => j < j * ((j + 1) % 6)) (6 * (m / 4) + (m % 4) + 1)) =
        6 * (m / 4) + (m % 4) + 1 :=
      Nat.nth_count hpm
    rw [hcountb m] at h
    exact h
  have hseed : ∀ k : ℕ, ∀ hk : k < 5,
      P11666463329436393676.a k = ([1, 2, 3, 4, 7] : List ℤ)[k]'(by simpa using hk) := by
    intro k hk
    exact SequenceMachineLib.rec_of_lt _ _ (by simpa using hk)
  have hrecb : ∀ m : ℕ,
      ((6 * (m / 4) + (m % 4) + 1 : ℕ) : ℤ) = P11666463329436393676.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m
        · rw [hseed 0 (by decide)]
          decide
        · rw [hseed 1 (by decide)]
          decide
        · rw [hseed 2 (by decide)]
          decide
        · rw [hseed 3 (by decide)]
          decide
        · rw [hseed 4 (by decide)]
          decide
      · have hm5 : 5 ≤ m := by omega
        have hstep_rec : P11666463329436393676.a m =
            P11666463329436393676.a (m - 1) + P11666463329436393676.a (m - 4) -
              P11666463329436393676.a (m - 5) := by
          have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ m := by
            show (5 : ℕ) ≤ m
            omega
          have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          have s1 : m - 1 < m := by omega
          have s4 : m - 4 < m := by omega
          have s5 : m - 5 < m := by omega
          simpa [P11666463329436393676.a, s1, s4, s5] using h
        rw [hstep_rec, ← ih (m - 1) (by omega), ← ih (m - 4) (by omega),
          ← ih (m - 5) (by omega)]
        omega
  have han : P17465542558830097466.a n = 6 * (n / 4) + (n % 4) + 1 := by
    simp only [P17465542558830097466.a, P17465542558830097466.f1,
      P17465542558830097466.f2, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth n
  simp only [A047227, Nat.add_sub_cancel, han]
  exact hrecb n
