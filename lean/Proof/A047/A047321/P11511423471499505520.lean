import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A004773(A092200(n))+n` -/
theorem A047321.P11511423471499505520.correct : A047321.P11511423471499505520.Spec := by
  intro n
  have hA : ∀ m, A092200 m =
      SequenceMachineLib.ogf [1, 2] [1, -1, 0, -1, 1] m := by
    intro m
    simp [A092200, A092200.P10169269576706140299.a]
  have hb0 : A092200 0 = 1 := by
    rw [hA 0, SequenceMachineLib.ogf_zero]
    decide
  have hb1 : A092200 1 = 3 := by
    rw [hA 1, SequenceMachineLib.ogf_apply [1, 2] [1, -1, 0, -1, 1] 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hb2 : A092200 2 = 3 := by
    rw [hA 2, SequenceMachineLib.ogf_apply [1, 2] [1, -1, 0, -1, 1] 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [← hA 0, ← hA 1, hb0, hb1]
    decide
  have hb3 : A092200 3 = 4 := by
    rw [hA 3, SequenceMachineLib.ogf_apply [1, 2] [1, -1, 0, -1, 1] 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [← hA 0, ← hA 1, ← hA 2, hb0, hb1, hb2]
    decide
  have Hb : ∀ m, A092200 m = (m : ℤ) + 1 +
      (if m % 3 = 1 then 1 else 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have hrec : A092200 m = A092200 (m - 1) + A092200 (m - 3) -
            A092200 (m - 4) := by
          have hlag := SequenceMachineLib.ogf_eq_lags [1, 2]
            [1, -1, 0, -1, 1] m (by norm_num; omega) (by norm_num; omega)
          simp only [← hA] at hlag
          simp [Finset.sum_range_succ] at hlag
          linarith [hlag]
        rw [hrec, ih (m - 1) (by omega), ih (m - 3) (by omega),
          ih (m - 4) (by omega)]
        omega
  have Hc0 : ∀ q : ℕ, P11511423471499505520.a (3 * q) = 7 * (q : ℤ) + 1 := by
    intro q
    have hb := Hb (3 * q)
    have hmod : ¬ ((3 * q) % 3 = 1) := by omega
    rw [if_neg hmod] at hb
    have hbv : A092200 (3 * q) = ((3 * q + 1 : ℕ) : ℤ) := by
      rw [hb]
      push_cast
      ring
    have hto : (A092200 (3 * q)).toNat = 3 * q + 1 := by
      rw [hbv]
      omega
    have hf : ⌊(4 * ((3 * q + 1 : ℕ) : ℚ)) / 3⌋ = 4 * (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    simp only [P11511423471499505520.a, SequenceMachineLib.memo_apply,
      A004773, A004773.P4600344600828530214.a]
    rw [hto, hf]
    push_cast
    ring
  have Hc1 : ∀ q : ℕ, P11511423471499505520.a (3 * q + 1) = 7 * (q : ℤ) + 5 := by
    intro q
    have hb := Hb (3 * q + 1)
    have hmod : (3 * q + 1) % 3 = 1 := by omega
    rw [if_pos hmod] at hb
    have hbv : A092200 (3 * q + 1) = ((3 * q + 3 : ℕ) : ℤ) := by
      rw [hb]
      push_cast
      ring
    have hto : (A092200 (3 * q + 1)).toNat = 3 * q + 3 := by
      rw [hbv]
      omega
    have hf : ⌊(4 * ((3 * q + 3 : ℕ) : ℚ)) / 3⌋ = 4 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    simp only [P11511423471499505520.a, SequenceMachineLib.memo_apply,
      A004773, A004773.P4600344600828530214.a]
    rw [hto, hf]
    push_cast
    ring
  have Hc2 : ∀ q : ℕ, P11511423471499505520.a (3 * q + 2) = 7 * (q : ℤ) + 6 := by
    intro q
    have hb := Hb (3 * q + 2)
    have hmod : ¬ ((3 * q + 2) % 3 = 1) := by omega
    rw [if_neg hmod] at hb
    have hbv : A092200 (3 * q + 2) = ((3 * q + 3 : ℕ) : ℤ) := by
      rw [hb]
      push_cast
      ring
    have hto : (A092200 (3 * q + 2)).toNat = 3 * q + 3 := by
      rw [hbv]
      omega
    have hf : ⌊(4 * ((3 * q + 3 : ℕ) : ℚ)) / 3⌋ = 4 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> ring_nf <;> linarith
    simp only [P11511423471499505520.a, SequenceMachineLib.memo_apply,
      A004773, A004773.P4600344600828530214.a]
    rw [hto, hf]
    push_cast
    ring
  have hC0 : P11511423471499505520.a 0 = 1 := by simpa using Hc0 0
  have hC1 : P11511423471499505520.a 1 = 5 := by simpa using Hc1 0
  have hC2 : P11511423471499505520.a 2 = 6 := by simpa using Hc2 0
  have hC3 : P11511423471499505520.a 3 = 8 := by simpa using Hc0 1
  have hB0 : A047321.P4063445747886517755.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    exact h
  have hB1 : A047321.P4063445747886517755.a 1 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    exact h
  have hB2 : A047321.P4063445747886517755.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    exact h
  have hB3 : A047321.P4063445747886517755.a 3 = 8 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    exact h
  have hBrec : ∀ m, 4 ≤ m → A047321.P4063445747886517755.a m =
      A047321.P4063445747886517755.a (m - 1) +
      A047321.P4063445747886517755.a (m - 3) -
      A047321.P4063445747886517755.a (m - 4) := by
    intro m hm
    have hlen : ([1, 5, 6, 8] : List ℤ).length ≤ m := by
      show 4 ≤ m
      omega
    have h1 : m - 1 < m := by omega
    have h2 : m - 3 < m := by omega
    have h3 : m - 4 < m := by omega
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_le ([1, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen]
    simp [h1, h2, h3]
  have key : ∀ m, A047321.P4063445747886517755.a m =
      P11511423471499505520.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hB0, hC0]
        · rw [hB1, hC1]
        · rw [hB2, hC2]
        · rw [hB3, hC3]
      · have hm4 : 4 ≤ m := by omega
        rw [hBrec m hm4, ih (m - 1) (by omega), ih (m - 3) (by omega),
          ih (m - 4) (by omega)]
        have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hr with hr | hr | hr
        · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q := ⟨m / 3, by omega⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
          have e1 : 3 * (q' + 2) - 1 = 3 * (q' + 1) + 2 := by omega
          have e3 : 3 * (q' + 2) - 3 = 3 * (q' + 1) := by omega
          have e4 : 3 * (q' + 2) - 4 = 3 * q' + 2 := by omega
          rw [e1, e3, e4, Hc2 (q' + 1), Hc0 (q' + 1), Hc2 q', Hc0 (q' + 2)]
          push_cast
          ring
        · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q + 1 := ⟨m / 3, by omega⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          have e1 : 3 * (q' + 1) + 1 - 1 = 3 * (q' + 1) := by omega
          have e3 : 3 * (q' + 1) + 1 - 3 = 3 * q' + 1 := by omega
          have e4 : 3 * (q' + 1) + 1 - 4 = 3 * q' := by omega
          rw [e1, e3, e4, Hc0 (q' + 1), Hc1 q', Hc0 q', Hc1 (q' + 1)]
          push_cast
          ring
        · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q + 2 := ⟨m / 3, by omega⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          have e1 : 3 * (q' + 1) + 2 - 1 = 3 * (q' + 1) + 1 := by omega
          have e3 : 3 * (q' + 1) + 2 - 3 = 3 * q' + 2 := by omega
          have e4 : 3 * (q' + 1) + 2 - 4 = 3 * q' + 1 := by omega
          rw [e1, e3, e4, Hc1 (q' + 1), Hc2 q', Hc1 q', Hc2 (q' + 1)]
          push_cast
          ring
  have hnRHS : A047321 (n + 1) = A047321.P4063445747886517755.a n := by
    simp [A047321]
  rw [hnRHS]
  exact (key n).symm
