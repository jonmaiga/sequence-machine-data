import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5*n-A168237(n)` -/
theorem A047382.P18191812202576575911.correct : A047382.P18191812202576575911.Spec := by
  intro n
  have hfloor : ∀ N : ℕ, ⌊(N : ℚ) + 1 / 2⌋ = (N : ℤ) := by
    intro N
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hround : ∀ N : ℕ, SequenceMachineLib.roundAway (N : ℚ) = (N : ℤ) := by
    intro N
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    exact hfloor N
  set m : ℕ := n / 2 with hm_def
  have hndecomp : n = 2 * m + n % 2 := by
    have h := Nat.div_add_mod n 2
    omega
  have hrcases : n % 2 = 0 ∨ n % 2 = 1 := by
    have hlt2 : n % 2 < 2 := Nat.mod_lt n (show 0 < 2 by norm_num)
    omega
  have h168 : A168237 n = (((3 * m : ℕ)) : ℤ) := by
    simp only [A168237, A168237.P16144499980385937737.a, SequenceMachineLib.memo_apply]
    convert hround (3 * m) using 1
    rcases hrcases with hr | hr
    · have hn_eq : n = 2 * m := by omega
      have hpow : (-1 : ℚ) ^ n = 1 := by
        rw [hn_eq, pow_mul]
        simp
      have hn_q : (n : ℚ) = 2 * (m : ℚ) := by
        rw [hn_eq]
        push_cast
        ring
      push_cast
      rw [hpow, hn_q]
      ring
    · have hn_eq : n = 2 * m + 1 := by omega
      have hpow : (-1 : ℚ) ^ n = -1 := by
        rw [hn_eq, pow_succ, pow_mul]
        simp
      have hn_q : (n : ℚ) = 2 * (m : ℚ) + 1 := by
        rw [hn_eq]
        push_cast
        ring
      push_cast
      rw [hpow, hn_q]
      ring
  rw [hm_def] at h168
  have hb_rec : ∀ k : ℕ, SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) k =
      (5 * k : ℤ) - (((3 * (k / 2) : ℕ)) : ℤ) := by
    intro k
    induction k with
    | zero =>
      have hlen0 : (0 : ℕ) < ([0] : List ℤ).length := by decide
      rw [SequenceMachineLib.rec_of_lt _ _ hlen0]
      simp
    | succ k ih =>
      have hlen : ([0] : List ℤ).length ≤ k + 1 := by
        show 1 ≤ k + 1
        omega
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      dsimp only
      try rw [show k + 1 - 1 = k by omega]
      rw [if_pos (show k < k + 1 by omega), ih]
      have hdiv_nat : k / 2 + (k + 1) / 2 = k := by omega
      have hdiv : ((k / 2 : ℕ) : ℤ) + (((k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) := by
        exact_mod_cast hdiv_nat
      push_cast
      linarith
  have hb : ∀ k : ℕ, A047382.P7666088455482329540.a k =
      (5 * k : ℤ) - (((3 * (k / 2) : ℕ)) : ℤ) := by
    intro k
    exact hb_rec k
  have hleft : P18191812202576575911.a n =
      (5 * n : ℤ) - (((3 * (n / 2) : ℕ)) : ℤ) := by
    simp only [P18191812202576575911.a, SequenceMachineLib.memo_apply]
    rw [h168]
  have hright : A047382 (n + 1) =
      (5 * n : ℤ) - (((3 * (n / 2) : ℕ)) : ℤ) := by
    simp only [A047382]
    try rw [show n + 1 - 1 = n by omega]
    rw [hb n]
  rw [hleft, hright]
