import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(A047459(n+1)/2+n)` -/
theorem A047343.P16525134020620355770.correct : A047343.P16525134020620355770.Spec := by
  intro n
  have key : ∀ N n, n < N →
      (2 * A047343.P17643466756452464864.a n =
        A047459.P10654649881041469820.a n + 2 * (n : ℤ) +
          (if n % 3 = 2 then (0 : ℤ) else 1)) ∧
      1 ≤ A047343.P17643466756452464864.a n ∧
      1 ≤ A047459.P10654649881041469820.a n ∧
      A047343.P17643466756452464864.a (n - 1) ≤
        A047343.P17643466756452464864.a n ∧
      A047459.P10654649881041469820.a (n - 1) ≤
        A047459.P10654649881041469820.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      exfalso
      omega
    | succ N IH =>
      intro n hn
      by_cases hlt : n < 4
      · interval_cases n <;>
          norm_num [A047343.P17643466756452464864.a,
            A047459.P10654649881041469820.a,
            SequenceMachineLib.rec_of_lt]
      · have hge : 4 ≤ n := by omega
        have hXstep : A047343.P17643466756452464864.a n =
            A047343.P17643466756452464864.a (n - 1) +
              A047343.P17643466756452464864.a (n - 3) -
                A047343.P17643466756452464864.a (n - 4) := by
          have h1 : n - 1 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hge
          simp [h1, h3, h4] at h
          exact h
        have hYstep : A047459.P10654649881041469820.a n =
            A047459.P10654649881041469820.a (n - 1) +
              A047459.P10654649881041469820.a (n - 3) -
                A047459.P10654649881041469820.a (n - 4) := by
          have h1 : n - 1 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hge
          simp [h1, h3, h4] at h
          exact h
        obtain ⟨r1, px1, py1, mx1, my1⟩ := IH (n - 1) (by omega)
        obtain ⟨r3, px3, py3, mx3, my3⟩ := IH (n - 3) (by omega)
        obtain ⟨r4, px4, py4, mx4, my4⟩ := IH (n - 4) (by omega)
        have hn34 : n - 3 - 1 = n - 4 := by omega
        rw [hn34] at mx3 my3
        have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have hc3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        have hc4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [hc1] at r1
        rw [hc3] at r3
        rw [hc4] at r4
        have hmod3 : (n - 3) % 3 = n % 3 := by omega
        have hmod4 : (n - 4) % 3 = (n - 1) % 3 := by omega
        have eE3 : (if (n - 3) % 3 = 2 then (0 : ℤ) else 1) =
            (if n % 3 = 2 then (0 : ℤ) else 1) := by rw [hmod3]
        have eE4 : (if (n - 4) % 3 = 2 then (0 : ℤ) else 1) =
            (if (n - 1) % 3 = 2 then (0 : ℤ) else 1) := by rw [hmod4]
        rw [eE3] at r3
        rw [eE4] at r4
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hn := key (n + 1) n (by omega)
  obtain ⟨rel, px, py, mx, my⟩ := hn
  have he0Q : (0 : ℚ) ≤ (if n % 3 = 2 then (0 : ℚ) else 1) := by
    by_cases hmod : n % 3 = 2
    · rw [if_pos hmod]
    · rw [if_neg hmod]; norm_num
  have he1Q : (if n % 3 = 2 then (0 : ℚ) else 1) ≤ 1 := by
    by_cases hmod : n % 3 = 2
    · rw [if_pos hmod]; norm_num
    · rw [if_neg hmod]
  have hXQ : (1 : ℚ) ≤ (A047343.P17643466756452464864.a n : ℚ) := by
    exact_mod_cast px
  have harg : ((A047459.P10654649881041469820.a n : ℚ) / 2 + (n : ℚ)) =
      (A047343.P17643466756452464864.a n : ℚ) -
        (if n % 3 = 2 then (0 : ℚ) else 1) / 2 := by
    have hzi : A047459.P10654649881041469820.a n =
        2 * A047343.P17643466756452464864.a n - 2 * (n : ℤ) -
          (if n % 3 = 2 then (0 : ℤ) else 1) := by
      linarith
    have h2 : (A047459.P10654649881041469820.a n : ℚ) =
        2 * (A047343.P17643466756452464864.a n : ℚ) - 2 * (n : ℚ) -
          (if n % 3 = 2 then (0 : ℚ) else 1) := by
      have hcast := congrArg (fun z : ℤ => (z : ℚ)) hzi
      push_cast at hcast
      linarith
    linarith
  have hnonneg : (0 : ℚ) ≤
      (A047343.P17643466756452464864.a n : ℚ) -
        (if n % 3 = 2 then (0 : ℚ) else 1) / 2 := by
    linarith
  simp only [P16525134020620355770.a, SequenceMachineLib.memo_apply,
    A047343, A047459, Nat.add_sub_cancel]
  rw [harg]
  unfold SequenceMachineLib.roundAway
  rw [if_pos hnonneg, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith
