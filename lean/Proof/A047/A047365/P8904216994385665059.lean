import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-ceil(xor(2, n-3)/4)` -/
theorem A047365.P8904216994385665059.correct : A047365.P8904216994385665059.Spec := by
  intro n
  have H0 : ∀ q : ℕ, (4 * q) ^^^ 2 = 4 * q + 2 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have hm1 : (4 * q) % 2 = 0 := by omega
      have hm2 : (4 * q + 2) % 2 = 0 := by omega
      simp [hm1, hm2]
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q) / 2 = 2 * q := by omega
        have hd2 : (4 * q + 2) / 2 = 2 * q + 1 := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := by omega
        have hm1 : (2 * q) % 2 = 0 := by omega
        have hm2 : (2 * q + 1) % 2 = 1 := by omega
        simp [hd1, hd2, hd3, hm1, hm2]
      | succ j =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q) / 2 / 2 = q := by omega
        have hd2 : (4 * q + 2) / 2 / 2 = q := by omega
        have hd3 : (2 : ℕ) / 2 / 2 = 0 := by omega
        rw [hd1, hd2, hd3]
        simp
  have H1 : ∀ q : ℕ, (4 * q + 1) ^^^ 2 = 4 * q + 3 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have hm1 : (4 * q + 1) % 2 = 1 := by omega
      have hm2 : (4 * q + 3) % 2 = 1 := by omega
      simp [hm1, hm2]
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 1) / 2 = 2 * q := by omega
        have hd2 : (4 * q + 3) / 2 = 2 * q + 1 := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := by omega
        have hm1 : (2 * q) % 2 = 0 := by omega
        have hm2 : (2 * q + 1) % 2 = 1 := by omega
        simp [hd1, hd2, hd3, hm1, hm2]
      | succ j =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 1) / 2 / 2 = q := by omega
        have hd2 : (4 * q + 3) / 2 / 2 = q := by omega
        have hd3 : (2 : ℕ) / 2 / 2 = 0 := by omega
        rw [hd1, hd2, hd3]
        simp
  have H2 : ∀ q : ℕ, (4 * q + 2) ^^^ 2 = 4 * q := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have hm1 : (4 * q + 2) % 2 = 0 := by omega
      have hm2 : (4 * q) % 2 = 0 := by omega
      simp [hm1, hm2]
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 2) / 2 = 2 * q + 1 := by omega
        have hd2 : (4 * q) / 2 = 2 * q := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := by omega
        have hm1 : (2 * q + 1) % 2 = 1 := by omega
        have hm2 : (2 * q) % 2 = 0 := by omega
        simp [hd1, hd2, hd3, hm1, hm2]
      | succ j =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 2) / 2 / 2 = q := by omega
        have hd2 : (4 * q) / 2 / 2 = q := by omega
        have hd3 : (2 : ℕ) / 2 / 2 = 0 := by omega
        rw [hd1, hd2, hd3]
        simp
  have H3 : ∀ q : ℕ, (4 * q + 3) ^^^ 2 = 4 * q + 1 := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have hm1 : (4 * q + 3) % 2 = 1 := by omega
      have hm2 : (4 * q + 1) % 2 = 1 := by omega
      simp [hm1, hm2]
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 3) / 2 = 2 * q + 1 := by omega
        have hd2 : (4 * q + 1) / 2 = 2 * q := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := by omega
        have hm1 : (2 * q + 1) % 2 = 1 := by omega
        have hm2 : (2 * q) % 2 = 0 := by omega
        simp [hd1, hd2, hd3, hm1, hm2]
      | succ j =>
        simp only [Nat.testBit_succ]
        have hd1 : (4 * q + 3) / 2 / 2 = q := by omega
        have hd2 : (4 * q + 1) / 2 / 2 = q := by omega
        have hd3 : (2 : ℕ) / 2 / 2 = 0 := by omega
        rw [hd1, hd2, hd3]
        simp
  have hxIntNat : ∀ t : ℕ, Int.xor 2 ((t : ℤ)) = (((t ^^^ 2 : ℕ)) : ℤ) := by
    intro t
    have e1 : (2 : ℤ) = Int.ofNat 2 := rfl
    have e2 : ((t : ℤ)) = Int.ofNat t := rfl
    rw [e1, e2]
    simp only [Int.xor, Nat.xor_comm 2 t]
  have F0 : ∀ q : ℕ, P8904216994385665059.a (4 * q + 3) = 7 * (q : ℤ) + 5 := by
    intro q
    have hsub : (((4 * q + 3 : ℕ) : ℤ) - 3) = ((4 * q : ℕ) : ℤ) := by
      push_cast
      ring
    have hc : ⌈(((4 * q + 2 : ℕ) : ℤ) : ℚ) / 4⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    rw [hsub, hxIntNat (4 * q), H0 q, hc]
    push_cast
    ring
  have F1 : ∀ q : ℕ, P8904216994385665059.a (4 * q + 1 + 3) = 7 * (q : ℤ) + 7 := by
    intro q
    have hsub : (((4 * q + 1 + 3 : ℕ) : ℤ) - 3) = ((4 * q + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    have hc : ⌈(((4 * q + 3 : ℕ) : ℤ) : ℚ) / 4⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    rw [hsub, hxIntNat (4 * q + 1), H1 q, hc]
    push_cast
    ring
  have F2 : ∀ q : ℕ, P8904216994385665059.a (4 * q + 2 + 3) = 7 * (q : ℤ) + 10 := by
    intro q
    have hsub : (((4 * q + 2 + 3 : ℕ) : ℤ) - 3) = ((4 * q + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have hc : ⌈(((4 * q : ℕ) : ℤ) : ℚ) / 4⌉ = (q : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    rw [hsub, hxIntNat (4 * q + 2), H2 q, hc]
    push_cast
    ring
  have F3 : ∀ q : ℕ, P8904216994385665059.a (4 * q + 3 + 3) = 7 * (q : ℤ) + 11 := by
    intro q
    have hsub : (((4 * q + 3 + 3 : ℕ) : ℤ) - 3) = ((4 * q + 3 : ℕ) : ℤ) := by
      push_cast
      ring
    have hc : ⌈(((4 * q + 1 : ℕ) : ℤ) : ℚ) / 4⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    rw [hsub, hxIntNat (4 * q + 3), H3 q, hc]
    push_cast
    ring
  have hrecB : ∀ n : ℕ, 5 ≤ n → P9698596822571819951.a n = P9698596822571819951.a (n - 1) + P9698596822571819951.a (n - 4) - P9698596822571819951.a (n - 5) := by
    intro n hn
    have hle : ([0, 3, 4, 5, 7] : List ℤ).length ≤ n := by
      simp
      omega
    have hm1 : n - 1 < n := by omega
    have hm4 : n - 4 < n := by omega
    have hm5 : n - 5 < n := by omega
    simp only [P9698596822571819951.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [hm1, hm4, hm5]
  have hb0 : P9698596822571819951.a 0 = 0 := by simp [P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P9698596822571819951.a 1 = 3 := by simp [P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P9698596822571819951.a 2 = 4 := by simp [P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P9698596822571819951.a 3 = 5 := by simp [P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
  have hb4 : P9698596822571819951.a 4 = 7 := by simp [P9698596822571819951.a, SequenceMachineLib.rec_of_lt]
  have hb5 : P9698596822571819951.a 5 = 10 := by
    have h5 := hrecB 5 (by norm_num)
    norm_num [h5, hb4, hb1, hb0]
  have hb6 : P9698596822571819951.a 6 = 11 := by
    have h6 := hrecB 6 (by norm_num)
    norm_num [h6, hb5, hb2, hb1]
  have hb7 : P9698596822571819951.a 7 = 12 := by
    have h7 := hrecB 7 (by norm_num)
    norm_num [h7, hb6, hb3, hb2]
  have hf0 : P8904216994385665059.a 0 = 0 := by
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    have hx : Int.xor 2 (((0 : ℕ) : ℤ) - 3) = -1 := by decide
    rw [hx]
    have hc : ⌈(((-1 : ℤ) : ℚ) / 4)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> norm_num
    rw [hc]
    norm_num
  have hf1 : P8904216994385665059.a 1 = 3 := by
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    have hx : Int.xor 2 (((1 : ℕ) : ℤ) - 3) = -4 := by decide
    rw [hx]
    have hc : ⌈(((-4 : ℤ) : ℚ) / 4)⌉ = -1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> norm_num
    rw [hc]
    norm_num
  have hf2 : P8904216994385665059.a 2 = 4 := by
    simp only [P8904216994385665059.a, SequenceMachineLib.memo_apply]
    have hx : Int.xor 2 (((2 : ℕ) : ℤ) - 3) = -3 := by decide
    rw [hx]
    have hc : ⌈(((-3 : ℤ) : ℚ) / 4)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> norm_num
    rw [hc]
    norm_num
  have hf3 : P8904216994385665059.a 3 = 5 := by simpa using F0 0
  have hf4 : P8904216994385665059.a 4 = 7 := by simpa using F1 0
  have hf5 : P8904216994385665059.a 5 = 10 := by simpa using F2 0
  have hf6 : P8904216994385665059.a 6 = 11 := by simpa using F3 0
  have hf7 : P8904216994385665059.a 7 = 12 := by simpa using F0 1
  have hrecF : ∀ n : ℕ, 8 ≤ n → P8904216994385665059.a n = P8904216994385665059.a (n - 1) + P8904216994385665059.a (n - 4) - P8904216994385665059.a (n - 5) := by
    intro n hn
    have hq2 : 2 ≤ n / 4 := by omega
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq2
    have hn_eq : n = 4 * (n / 4) + n % 4 := by omega
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      omega
    rcases hr with hr | hr | hr | hr
    · have e_n : n = 4 * (q' + 1) + 1 + 3 := by omega
      have e_1 : n - 1 = 4 * (q' + 1) + 3 := by omega
      have e_4 : n - 4 = 4 * q' + 1 + 3 := by omega
      have e_5 : n - 5 = 4 * q' + 3 := by omega
      rw [e_1, e_4, e_5, e_n, F1 (q' + 1), F0 (q' + 1), F1 q', F0 q']
      push_cast
      ring
    · have e_n : n = 4 * (q' + 1) + 2 + 3 := by omega
      have e_1 : n - 1 = 4 * (q' + 1) + 1 + 3 := by omega
      have e_4 : n - 4 = 4 * q' + 2 + 3 := by omega
      have e_5 : n - 5 = 4 * q' + 1 + 3 := by omega
      rw [e_1, e_4, e_5, e_n, F2 (q' + 1), F1 (q' + 1), F2 q', F1 q']
      push_cast
      ring
    · have e_n : n = 4 * (q' + 1) + 3 + 3 := by omega
      have e_1 : n - 1 = 4 * (q' + 1) + 2 + 3 := by omega
      have e_4 : n - 4 = 4 * q' + 3 + 3 := by omega
      have e_5 : n - 5 = 4 * q' + 2 + 3 := by omega
      rw [e_1, e_4, e_5, e_n, F3 (q' + 1), F2 (q' + 1), F3 q', F2 q']
      push_cast
      ring
    · have e_n : n = 4 * (q' + 2) + 3 := by omega
      have e_1 : n - 1 = 4 * (q' + 1) + 3 + 3 := by omega
      have e_4 : n - 4 = 4 * (q' + 1) + 3 := by omega
      have e_5 : n - 5 = 4 * q' + 3 + 3 := by omega
      rw [e_1, e_4, e_5, e_n, F0 (q' + 2), F3 (q' + 1), F0 (q' + 1), F3 q']
      push_cast
      ring
  have hmain : ∀ n : ℕ, P9698596822571819951.a n = P8904216994385665059.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn : n < 8
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
      · have hn8 : 8 ≤ n := by omega
        have hrecF' := hrecF n hn8
        have hrecB' := hrecB n (by omega)
        rw [hrecB', hrecF', IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
  have hfin := hmain n
  simp only [A047365, Nat.add_sub_cancel]
  exact hfin.symm
