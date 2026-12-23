import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((1-n²)%3)²+1]` -/
theorem A047339.P5918856587097223587.correct : A047339.P5918856587097223587.Spec := by
  intro n
  have hf : ∀ k, P5918856587097223587.f1 k =
      Int.tmod (1 - (k ^ 2 : ℤ)) 3 ^ 2 + 1 := by
    intro k
    simp only [P5918856587097223587.f1, SequenceMachineLib.memo_apply]
  have hf0 : P5918856587097223587.f1 0 = 2 := by
    rw [hf 0]
    decide
  have hf_val : ∀ k, 1 ≤ k → P5918856587097223587.f1 k =
      ((((k ^ 2 - 1) % 3 : ℕ) : ℤ)) ^ 2 + 1 := by
    intro k hk
    have hk2 : 1 ≤ k ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hk hk
    have hX : 1 - (k ^ 2 : ℤ) = -(((k ^ 2 - 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub hk2]
      push_cast
      ring
    rw [hf k, hX]
    have ht : Int.tmod (-(((k ^ 2 - 1 : ℕ) : ℤ))) 3 =
        -((((k ^ 2 - 1) % 3 : ℕ) : ℤ)) := by
      simp
      first | rfl | omega
    rw [ht]
    simp
  have hf_one : P5918856587097223587.f1 1 = 1 := by
    rw [hf_val 1 (by omega)]
    norm_num
  have hf_two : P5918856587097223587.f1 2 = 1 := by
    rw [hf_val 2 (by omega)]
    norm_num
  have hf_three : P5918856587097223587.f1 3 = 5 := by
    rw [hf_val 3 (by omega)]
    norm_num
  have hf_per : ∀ k, 1 ≤ k →
      P5918856587097223587.f1 (k + 3) = P5918856587097223587.f1 k := by
    intro k hk
    rw [hf_val (k + 3) (by omega), hf_val k hk]
    have hk2 : 1 ≤ k ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hk hk
    have hexp : (k + 3) ^ 2 = k ^ 2 + 6 * k + 9 := by ring
    have hmod : ((k + 3) ^ 2 - 1) % 3 = (k ^ 2 - 1) % 3 := by omega
    rw [hmod]
  have ha_eq : ∀ k, P5918856587097223587.a k =
      ∑ j ∈ Finset.range (k + 1), P5918856587097223587.f1 j := by
    intro k
    simp only [P5918856587097223587.a, SequenceMachineLib.memo_apply]
  have ha_step : ∀ k, 1 ≤ k → P5918856587097223587.a k =
      P5918856587097223587.a (k - 1) + P5918856587097223587.f1 k := by
    intro k hk
    rw [ha_eq k, ha_eq (k - 1)]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, Finset.sum_range_succ]
  have hb0 : A047339.P14315633760646662671.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([2, 3, 4, 9] : List ℤ).length by decide)
    simpa [A047339.P14315633760646662671.a] using h
  have hb1 : A047339.P14315633760646662671.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([2, 3, 4, 9] : List ℤ).length by decide)
    simpa [A047339.P14315633760646662671.a] using h
  have hb2 : A047339.P14315633760646662671.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([2, 3, 4, 9] : List ℤ).length by decide)
    simpa [A047339.P14315633760646662671.a] using h
  have hb3 : A047339.P14315633760646662671.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([2, 3, 4, 9] : List ℤ).length by decide)
    simpa [A047339.P14315633760646662671.a] using h
  have hb_rec : ∀ m, 4 ≤ m → A047339.P14315633760646662671.a m =
      A047339.P14315633760646662671.a (m - 1) +
        A047339.P14315633760646662671.a (m - 3) -
        A047339.P14315633760646662671.a (m - 4) := by
    intro m hm
    have hlen : ([2, 3, 4, 9] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have h1 : m - 1 < m := by omega
    have h2 : m - 3 < m := by omega
    have h3 : m - 4 < m := by omega
    simpa [A047339.P14315633760646662671.a, h1, h2, h3] using h
  have key : ∀ m, P5918856587097223587.a m =
      A047339.P14315633760646662671.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm4 : m < 4
      · interval_cases m <;> simp [ha_eq, Finset.sum_range_succ, hf0, hf_one, hf_two, hf_three, hb0, hb1, hb2, hb3]
      · have hm4' : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have hper := hf_per (m - 3) (by omega)
        have hnn : m - 3 + 3 = m := by omega
        rw [hnn] at hper
        have hstepm := ha_step m (by omega)
        have hstep3 := ha_step (m - 3) (by omega)
        have hsub : m - 3 - 1 = m - 4 := by omega
        rw [hsub] at hstep3
        rw [hb_rec m hm4', ← ih1, ← ih3, ← ih4, hstepm, hstep3, hper]
        ring
  rw [key n]
  simp [A047339]
