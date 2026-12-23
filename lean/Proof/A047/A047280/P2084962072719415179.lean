import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, n+1)+2]+n` -/
theorem A047280.P2084962072719415179.correct : A047280.P2084962072719415179.Spec := by
  unfold P2084962072719415179.Spec
  intro n
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    first
      | exact Nat.land_one_left x
      | (rw [Nat.land_comm]; exact Nat.land_one_right x)
      | simp [Nat.land_comm]
  have hfpair : ∀ m : ℕ, P2084962072719415179.f1 (m + 1) + P2084962072719415179.f1 (m + 1 + 1) = 5 := by
    intro m
    have hmod : (m + 1 + 1) % 2 + (m + 1 + 1 + 1) % 2 = 1 := by omega
    have hcalc : ((m + 1 + 1) % 2 + 2) + ((m + 1 + 1 + 1) % 2 + 2) = 5 := by omega
    simpa [P2084962072719415179.f1, hland] using hcalc
  have hstep : ∀ t : ℕ, P2084962072719415179.a (t + 1) = P2084962072719415179.a t + P2084962072719415179.f1 (t + 1) + 1 := by
    intro t
    have e1 : P2084962072719415179.a (t + 1) = (∑ j ∈ Finset.range (t + 1 + 1), P2084962072719415179.f1 j) + (t + 1) := by
      simp [P2084962072719415179.a]
    have e2 : P2084962072719415179.a t = (∑ j ∈ Finset.range (t + 1), P2084962072719415179.f1 j) + t := by
      simp [P2084962072719415179.a]
    rw [e1, e2, Finset.sum_range_succ]
    ring
  have ha0 : P2084962072719415179.a 0 = 3 := by
    simp [P2084962072719415179.a, P2084962072719415179.f1, hland]
  have hf1 : P2084962072719415179.f1 1 = 2 := by
    simp [P2084962072719415179.f1, hland]
  have hpair : ∀ m : ℕ, P2084962072719415179.a (m + 1) + P2084962072719415179.a m = 7 * m + 9 := by
    intro m
    induction m with
    | zero =>
      have hs : P2084962072719415179.a 1 = P2084962072719415179.a 0 + P2084962072719415179.f1 1 + 1 := hstep 0
      show P2084962072719415179.a 1 + P2084962072719415179.a 0 = 9
      omega
    | succ m ih =>
      have s1 := hstep (m + 1)
      have s2 := hstep m
      have fp := hfpair m
      omega
  have hB0 : P12146941231578351570.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by decide)
    simpa [P12146941231578351570.a] using h
  have hBsucc : ∀ m : ℕ, P12146941231578351570.a (m + 1) = 7 * ((m : ℤ) + 1 + 1) - P12146941231578351570.a m - 5 := by
    intro m
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [3] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := m + 1) (by show (1 : ℕ) ≤ m + 1; omega)
    have hm : m < m + 1 := Nat.lt_succ_self m
    simpa [P12146941231578351570.a, hm] using h
  have hmain : ∀ k : ℕ, (P2084962072719415179.a k : ℤ) = P12146941231578351570.a k := by
    intro k
    induction k with
    | zero =>
      simp [ha0, hB0]
    | succ m ih =>
      have hb := hBsucc m
      have hp := hpair m
      have hpz : (P2084962072719415179.a (m + 1) : ℤ) + (P2084962072719415179.a m : ℤ) = 7 * ((m : ℤ) + 1 + 1) - 5 := by
        have hcast : ((P2084962072719415179.a (m + 1) + P2084962072719415179.a m : ℕ) : ℤ) = ((7 * m + 9 : ℕ) : ℤ) := by
          exact_mod_cast hp
        push_cast at hcast
        omega
      omega
  have hfin := hmain n
  simpa [A047280] using hfin
