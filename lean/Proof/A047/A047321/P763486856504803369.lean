import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047376(n+1)+A011655(n)` -/
theorem A047321.P763486856504803369.correct : A047321.P763486856504803369.Spec := by
  show ∀ n, P763486856504803369.a n = A047321 (n + 1)
  have hB0 : A047321.P4063445747886517755.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 1
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa using h
  have hB1 : A047321.P4063445747886517755.a 1 = 5 := by
    show SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 5
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa using h
  have hB2 : A047321.P4063445747886517755.a 2 = 6 := by
    show SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 6
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa using h
  have hB3 : A047321.P4063445747886517755.a 3 = 8 := by
    show SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8
    have h := SequenceMachineLib.rec_of_lt ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa using h
  have hC0 : A047376.P16363263419380333710.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 1
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa using h
  have hC1 : A047376.P16363263419380333710.a 1 = 4 := by
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa using h
  have hC2 : A047376.P16363263419380333710.a 2 = 5 := by
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa using h
  have hC3 : A047376.P16363263419380333710.a 3 = 8 := by
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa using h
  have hp : ∀ k : ℕ, ((k + 3) ^ 2 % 3 : ℕ) = (k ^ 2 % 3 : ℕ) := by
    intro k
    have e : (k + 3) ^ 2 = k ^ 2 + 3 * (2 * k + 3) := by ring
    rw [e]
    omega
  have hBstep : ∀ m : ℕ, 4 ≤ m → A047321.P4063445747886517755.a m = A047321.P4063445747886517755.a (m - 1) + A047321.P4063445747886517755.a (m - 3) - A047321.P4063445747886517755.a (m - 4) := by
    intro m hm
    show SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m = SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) + SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) - SequenceMachineLib.rec ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4)
    have hlen : ([1, 5, 6, 8] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([1, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    dsimp only at h
    have c1 : m - 1 < m := by omega
    have c3 : m - 3 < m := by omega
    have c4 : m - 4 < m := by omega
    rw [if_pos c1, if_pos c3, if_pos c4] at h
    exact h
  have hCstep : ∀ m : ℕ, 4 ≤ m → A047376.P16363263419380333710.a m = A047376.P16363263419380333710.a (m - 1) + A047376.P16363263419380333710.a (m - 3) - A047376.P16363263419380333710.a (m - 4) := by
    intro m hm
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m = SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) + SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) - SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4)
    have hlen : ([1, 4, 5, 8] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    dsimp only at h
    have c1 : m - 1 < m := by omega
    have c3 : m - 3 < m := by omega
    have c4 : m - 4 < m := by omega
    rw [if_pos c1, if_pos c3, if_pos c4] at h
    exact h
  have key : ∀ n : ℕ, A047321.P4063445747886517755.a n = A047376.P16363263419380333710.a n + ((n ^ 2 % 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hB0, hC0]; norm_num
        · rw [hB1, hC1]; norm_num
        · rw [hB2, hC2]; norm_num
        · rw [hB3, hC3]; norm_num
      · have hn4 : 4 ≤ n := by omega
        have e1 : ((n - 1) ^ 2 % 3 : ℕ) = ((n - 4) ^ 2 % 3 : ℕ) := by
          have h1 := hp (n - 4)
          have ee : n - 4 + 3 = n - 1 := by omega
          rw [ee] at h1
          exact h1
        have e1z : (((n - 1) ^ 2 % 3 : ℕ) : ℤ) = (((n - 4) ^ 2 % 3 : ℕ) : ℤ) := by rw [e1]
        have e2z : (((n - 3) ^ 2 % 3 : ℕ) : ℤ) = ((n ^ 2 % 3 : ℕ) : ℤ) := by
          have h1 := hp (n - 3)
          have ee : n - 3 + 3 = n := by omega
          rw [ee] at h1
          rw [← h1]
        rw [hBstep n hn4, hCstep n hn4, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega), e1z, e2z]
        ring
  intro n
  have ha : P763486856504803369.a n = A047376 (n + 1) + A011655 n := rfl
  have htarget : A047321 (n + 1) = A047321.P4063445747886517755.a n := rfl
  have h376 : A047376 (n + 1) = A047376.P16363263419380333710.a n := rfl
  have h011 : A011655 n = ((n ^ 2 % 3 : ℕ) : ℤ) := rfl
  rw [ha, htarget, h376, h011]
  exact (key n).symm
