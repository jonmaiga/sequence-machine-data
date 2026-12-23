import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=5, a(4)=7` -/
theorem A047379.P736037205653740881.correct : A047379.P736037205653740881.Spec := by
  intro n
  show P736037205653740881.a n = P17549480005259058231.a n
  have hfloor7 : ∀ x : ℚ, ⌊x + 7⌋ = ⌊x⌋ + 7 := by
    intro x
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    push_cast
    constructor <;> linarith
  have hb4 : ∀ k : ℕ, P17549480005259058231.a (k + 4) = P17549480005259058231.a k + 7 := by
    intro k
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    rw [← hfloor7]
    congr 1
    push_cast
    ring
  have hs0 : P736037205653740881.a 0 = 0 := by
    unfold P736037205653740881.a
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa using h
  have hs1 : P736037205653740881.a 1 = 2 := by
    unfold P736037205653740881.a
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa using h
  have hs2 : P736037205653740881.a 2 = 4 := by
    unfold P736037205653740881.a
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa using h
  have hs3 : P736037205653740881.a 3 = 5 := by
    unfold P736037205653740881.a
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa using h
  have hs4 : P736037205653740881.a 4 = 7 := by
    unfold P736037205653740881.a
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa using h
  have ht0 : P17549480005259058231.a 0 = 0 := by
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    norm_num
  have ht1 : P17549480005259058231.a 1 = 2 := by
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    norm_num
  have ht2 : P17549480005259058231.a 2 = 4 := by
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    norm_num
  have ht3 : P17549480005259058231.a 3 = 5 := by
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    norm_num
  have ht4 : P17549480005259058231.a 4 = 7 := by
    unfold P17549480005259058231.a
    simp only [SequenceMachineLib.memo_apply]
    norm_num
  have key : ∀ m, P736037205653740881.a m = P17549480005259058231.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 5
    · interval_cases m <;> simp [hs0, hs1, hs2, hs3, hs4, ht0, ht1, ht2, ht3, ht4]
    · push_neg at hm
      have hrec : P736037205653740881.a m =
          P736037205653740881.a (m - 1) + P736037205653740881.a (m - 4) -
            P736037205653740881.a (m - 5) := by
        unfold P736037205653740881.a
        have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by simpa using hm)
        simpa [show m - 1 < m by omega, show m - 4 < m by omega,
          show m - 5 < m by omega] using h
      rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
      have e1 : P17549480005259058231.a (m - 1) =
          P17549480005259058231.a (m - 5) + 7 := by
        have htmp := hb4 (m - 5)
        rwa [show (m - 5) + 4 = m - 1 by omega] at htmp
      have e2 : P17549480005259058231.a m =
          P17549480005259058231.a (m - 4) + 7 := by
        have htmp := hb4 (m - 4)
        rwa [show (m - 4) + 4 = m by omega] at htmp
      rw [e1, e2]
      ring
  exact key n
