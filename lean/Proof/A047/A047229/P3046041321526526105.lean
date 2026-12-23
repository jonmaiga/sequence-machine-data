import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, 3*n)-2]` -/
theorem A047229.P3046041321526526105.correct : A047229.P3046041321526526105.Spec := by
  classical
  have hlor1 : ∀ X : ℕ, Nat.lor 1 X = X + (1 - X % 2) := by
    intro X
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ||| X).testBit i = (X + (1 - X % 2)).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (X + (1 - X % 2)) := Nat.odd_iff.mpr (by omega)
      simp [hodd]
      omega
    | succ i =>
      have hdiv : (X + (1 - X % 2)) / 2 = X / 2 := by omega
      have e0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, e0]
      simp
  have hf1 : ∀ j, P3046041321526526105.f1 j = (Nat.lor 1 (3 * j) : ℤ) - 2 := by
    intro j
    simp only [P3046041321526526105.f1, SequenceMachineLib.memo_apply]
  have hf_even : ∀ k, P3046041321526526105.f1 (2 * k) = 6 * (k : ℤ) - 1 := by
    intro k
    have he : Nat.lor 1 (3 * (2 * k)) = 3 * (2 * k) + 1 := by
      rw [hlor1]
      omega
    rw [hf1 (2 * k), he]
    push_cast
    ring
  have hf_odd : ∀ k, P3046041321526526105.f1 (2 * k + 1) = 6 * (k : ℤ) + 1 := by
    intro k
    have he : Nat.lor 1 (3 * (2 * k + 1)) = 3 * (2 * k + 1) := by
      rw [hlor1]
      omega
    rw [hf1 (2 * k + 1), he]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx1
        apply h (2 * (x / 6) + 1)
        rw [hf_odd (x / 6)]
        have hd := Nat.div_add_mod x 6
        omega
      · intro hx5
        apply h (2 * (x / 6 + 1))
        rw [hf_even (x / 6 + 1)]
        have hd := Nat.div_add_mod x 6
        omega
    · intro h j hj
      have h1 := h.1
      have h5 := h.2
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hj2 : j = 2 * k := by omega
        rw [hj2, hf_even k] at hj
        omega
      · rw [hk, hf_odd k] at hj
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) m =
      4 * (m / 6) + (if m % 6 = 0 then 0 else if m % 6 ≤ 2 then 1 else m % 6 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P3046041321526526105.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hmmod := (hp m).mp hm
        have hm1 := hmmod.1
        have hm5 := hmmod.2
        split_ifs <;> omega
      · rw [if_neg hm]
        have hmmod : m % 6 = 1 ∨ m % 6 = 5 := by
          by_contra hc
          push_neg at hc
          exact hm ((hp m).mpr hc)
        rcases hmmod with hm6 | hm6 <;> split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro t
    refine ⟨6 * (t + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 1) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n)] at hc
    have hmod := (hp _).mp hmem
    have hmod1 := hmod.1
    have hmod5 := hmod.2
    have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have hxmod : (Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n) % 6 = 0 ∨
        (Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n) % 6 = 2 ∨
        (Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n) % 6 = 3 ∨
        (Nat.nth (fun x => ∀ j, P3046041321526526105.f1 j ≠ (x : ℤ)) n) % 6 = 4 := by omega
    rcases hnmod with hm | hm | hm | hm <;> rcases hxmod with hx | hx | hx | hx <;>
      split_ifs at hc <;> split_ifs <;> omega
  have ha : ∀ n : ℕ, P3046041321526526105.a n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 1) := by
    intro n
    simp only [P3046041321526526105.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hB0 : A047229.P14164567933214653390.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047229.P14164567933214653390.a] using h
  have hB1 : A047229.P14164567933214653390.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047229.P14164567933214653390.a] using h
  have hB2 : A047229.P14164567933214653390.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047229.P14164567933214653390.a] using h
  have hB3 : A047229.P14164567933214653390.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047229.P14164567933214653390.a] using h
  have hB4 : A047229.P14164567933214653390.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047229.P14164567933214653390.a] using h
  have hB : ∀ n : ℕ, A047229.P14164567933214653390.a n =
      ((6 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 1) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn5 : n < 5
      · interval_cases n
        · rw [hB0]; norm_num
        · rw [hB1]; norm_num
        · rw [hB2]; norm_num
        · rw [hB3]; norm_num
        · rw [hB4]; norm_num
      · have hn5ge : 5 ≤ n := by omega
        have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)
        have hPBn : A047229.P14164567933214653390.a n =
            A047229.P14164567933214653390.a (n - 1) +
            A047229.P14164567933214653390.a (n - 4) -
            A047229.P14164567933214653390.a (n - 5) := by
          simpa [A047229.P14164567933214653390.a, show n - 1 < n by omega,
            show n - 4 < n by omega, show n - 5 < n by omega] using hrec
        rw [hPBn, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
        have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hnmod with hm | hm | hm | hm <;> split_ifs <;> omega
  intro n
  have hseq : A047229 (n + 1) = A047229.P14164567933214653390.a n := by
    simp [A047229]
  rw [hseq, ha n, hB n]
