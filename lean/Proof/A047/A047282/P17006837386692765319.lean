import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=8` -/
theorem A047282.P17006837386692765319.correct : A047282.P17006837386692765319.Spec := by
  have hfloor : ∀ t : ℕ, ⌊((t : ℚ) / 3)⌋ = ((t / 3 : ℕ) : ℤ) := by
    intro t
    have hdecomp : (t : ℚ) = 3 * (((t / 3 : ℕ) : ℚ)) + (((t % 3 : ℕ) : ℚ)) := by
      have h : t = 3 * (t / 3) + t % 3 := by omega
      exact_mod_cast h
    have hmod : (((t % 3 : ℕ) : ℚ)) < 3 := by
      have h : t % 3 < 3 := by omega
      exact_mod_cast h
    have hnn : (0 : ℚ) ≤ (((t % 3 : ℕ) : ℚ)) := by
      exact_mod_cast Nat.zero_le (t % 3)
    have cast_eq : ((((t / 3 : ℕ) : ℤ) : ℚ)) = (((t / 3 : ℕ) : ℚ)) := by
      simp only [Int.cast_natCast]
    rw [Int.floor_eq_iff, cast_eq]
    constructor <;> linarith
  have hfloor2 : ∀ t : ℕ, ⌊(((t : ℚ) + 1) / 3)⌋ = (((t + 1) / 3 : ℕ) : ℤ) := by
    intro t
    have e : (((t : ℚ) + 1) / 3) = (((t + 1 : ℕ) : ℚ) / 3) := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [e]
    exact hfloor (t + 1)
  have hR : ∀ k : ℕ, A047282 (k + 1) =
      2 * ((k : ℤ) + 1) - 1 + (((k + 1) / 3 : ℕ) : ℤ) := by
    intro k
    show 2 * ((k : ℤ) + 1) - 1 + ⌊(((k : ℚ) + 1) / 3)⌋ =
      2 * ((k : ℤ) + 1) - 1 + (((k + 1) / 3 : ℕ) : ℤ)
    rw [hfloor2 k]
  have ha0 : P17006837386692765319.a 0 = 1 :=
    SequenceMachineLib.rec_of_lt ([1, 3, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha1 : P17006837386692765319.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([1, 3, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha2 : P17006837386692765319.a 2 = 6 :=
    SequenceMachineLib.rec_of_lt ([1, 3, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have ha3 : P17006837386692765319.a 3 = 8 :=
    SequenceMachineLib.rec_of_lt ([1, 3, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  unfold P17006837386692765319.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · rw [hR n]
      interval_cases n
      · rw [ha0]; norm_num
      · rw [ha1]; norm_num
      · rw [ha2]; norm_num
      · rw [ha3]; norm_num
    · have hn4 : 4 ≤ n := by omega
      have hlen : ([1, 3, 6, 8] : List ℤ).length ≤ n := by
        simpa using hn4
      have hrec : P17006837386692765319.a n =
          P17006837386692765319.a (n - 1) + P17006837386692765319.a (n - 3) -
            P17006837386692765319.a (n - 4) := by
        show SequenceMachineLib.rec ([1, 3, 6, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
          P17006837386692765319.a (n - 1) + P17006837386692765319.a (n - 3) -
            P17006837386692765319.a (n - 4)
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        show (if n - 1 < n then P17006837386692765319.a (n - 1) else 0) +
            (if n - 3 < n then P17006837386692765319.a (n - 3) else 0) -
            (if n - 4 < n then P17006837386692765319.a (n - 4) else 0) =
          P17006837386692765319.a (n - 1) + P17006837386692765319.a (n - 3) -
            P17006837386692765319.a (n - 4)
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
          if_pos (show n - 4 < n by omega)]
      rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      simp only [hR]
      omega
