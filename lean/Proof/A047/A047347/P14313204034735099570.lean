import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3%(dr(∑[n])+1)]` -/
theorem A047347.P14313204034735099570.correct : A047347.P14313204034735099570.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, A047347.P14313204034735099570.f2 j = j := by
    intro j
    simp [A047347.P14313204034735099570.f2]
  have hSsucc : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1 + 1), A047347.P14313204034735099570.f2 j) =
      (∑ j ∈ Finset.range (k + 1), A047347.P14313204034735099570.f2 j) + (k + 1) := by
    intro k
    rw [Finset.sum_range_succ, hf2]
  have hSpos : ∀ n : ℕ, 1 ≤ n →
      1 ≤ ∑ j ∈ Finset.range (n + 1), A047347.P14313204034735099570.f2 j := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hSsucc m]
    omega
  have hS9 : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 9 + 1), A047347.P14313204034735099570.f2 j) =
      (∑ j ∈ Finset.range (n + 1), A047347.P14313204034735099570.f2 j) + (9 * n + 45) := by
    intro n
    rw [show n + 9 = (n + 8) + 1 by ring, hSsucc (n + 8),
      show n + 8 = (n + 7) + 1 by ring, hSsucc (n + 7),
      show n + 7 = (n + 6) + 1 by ring, hSsucc (n + 6),
      show n + 6 = (n + 5) + 1 by ring, hSsucc (n + 5),
      show n + 5 = (n + 4) + 1 by ring, hSsucc (n + 4),
      show n + 4 = (n + 3) + 1 by ring, hSsucc (n + 3),
      show n + 3 = (n + 2) + 1 by ring, hSsucc (n + 2),
      show n + 2 = (n + 1) + 1 by ring, hSsucc (n + 1), hSsucc n]
    ring
  have hdr : ∀ N : ℕ, N ≠ 0 →
      SequenceMachineLib.digitalRoot ((N : ℤ)) = 1 + (N - 1) % 9 := by
    intro N hN
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg (by exact_mod_cast hN)]
    simp
  have hf1per9 : ∀ n : ℕ, 1 ≤ n →
      A047347.P14313204034735099570.f1 (n + 9) =
      A047347.P14313204034735099570.f1 n := by
    intro n hn
    have hpos := hSpos n hn
    have hposne : (∑ j ∈ Finset.range (n + 1),
        A047347.P14313204034735099570.f2 j) ≠ 0 := by omega
    have hpos9ne : (∑ j ∈ Finset.range (n + 9 + 1),
        A047347.P14313204034735099570.f2 j) ≠ 0 := by
      rw [hS9 n]
      omega
    simp only [A047347.P14313204034735099570.f1, SequenceMachineLib.memo_apply]
    rw [hdr _ hpos9ne, hdr _ hposne, hS9 n]
    have hmod : ((∑ j ∈ Finset.range (n + 1),
        A047347.P14313204034735099570.f2 j) + (9 * n + 45) - 1) % 9 =
        ((∑ j ∈ Finset.range (n + 1),
        A047347.P14313204034735099570.f2 j) - 1) % 9 := by omega
    rw [hmod]
  have hf1per9k : ∀ k m : ℕ, 1 ≤ m →
      A047347.P14313204034735099570.f1 (m + 9 * k) =
      A047347.P14313204034735099570.f1 m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      simp
    | succ k ih =>
      intro m hm
      rw [show m + 9 * (k + 1) = (m + 9 * k) + 9 by ring,
        hf1per9 (m + 9 * k) (by omega), ih m hm]
  have hf1exp : ∀ n : ℕ, 1 ≤ n →
      A047347.P14313204034735099570.f1 n = if n % 3 = 1 then 1 else 3 := by
    intro n hn
    obtain ⟨k, r, hr1, hr9, rfl⟩ :
        ∃ k r : ℕ, 1 ≤ r ∧ r ≤ 9 ∧ n = r + 9 * k := by
      by_cases h0 : n % 9 = 0
      · exact ⟨n / 9 - 1, 9, by norm_num, by norm_num, by omega⟩
      · exact ⟨n / 9, n % 9, by omega, by omega, by omega⟩
    have hmod3 : (r + 9 * k) % 3 = r % 3 := by omega
    rw [hmod3, hf1per9k k r hr1]
    interval_cases r <;>
      norm_num [A047347.P14313204034735099570.f1,
        A047347.P14313204034735099570.f2, SequenceMachineLib.digitalRoot,
        SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hasucc : ∀ k : ℕ,
      A047347.P14313204034735099570.a (k + 1) =
      A047347.P14313204034735099570.a k +
      A047347.P14313204034735099570.f1 (k + 1) := by
    intro k
    simp only [A047347.P14313204034735099570.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf10 : A047347.P14313204034735099570.f1 0 = 0 := by
    norm_num [A047347.P14313204034735099570.f1,
      A047347.P14313204034735099570.f2, SequenceMachineLib.digitalRoot,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hf11 : A047347.P14313204034735099570.f1 1 = 1 := by
    rw [hf1exp 1 (by norm_num)]
    norm_num
  have hf12 : A047347.P14313204034735099570.f1 2 = 3 := by
    rw [hf1exp 2 (by norm_num)]
    norm_num
  have hf13 : A047347.P14313204034735099570.f1 3 = 3 := by
    rw [hf1exp 3 (by norm_num)]
    norm_num
  have ha0 : A047347.P14313204034735099570.a 0 = 0 := by
    simp [A047347.P14313204034735099570.a, hf10]
  have ha1 : A047347.P14313204034735099570.a 1 = 1 := by
    have h := hasucc 0
    simp [ha0, hf11] at h
    exact h
  have ha2 : A047347.P14313204034735099570.a 2 = 4 := by
    have h := hasucc 1
    simp [ha1, hf12] at h
    exact h
  have ha3 : A047347.P14313204034735099570.a 3 = 7 := by
    have h := hasucc 2
    simp [ha2, hf13] at h
    exact h
  have hb0 : A047347.P7840429224213069562.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hb1 : A047347.P7840429224213069562.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hb2 : A047347.P7840429224213069562.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hb3 : A047347.P7840429224213069562.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have key : ∀ x : ℕ,
      (A047347.P14313204034735099570.a x : ℤ) =
      A047347.P7840429224213069562.a x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases hn4 : 4 ≤ x
      · have hbn : A047347.P7840429224213069562.a x =
            A047347.P7840429224213069562.a (x - 1) +
            A047347.P7840429224213069562.a (x - 3) -
            A047347.P7840429224213069562.a (x - 4) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := x)
            (by simp; omega)
          simpa [A047347.P7840429224213069562.a,
            show x - 1 < x by omega, show x - 3 < x by omega,
            show x - 4 < x by omega] using h
        have hstep := hasucc (x - 1)
        rw [show x - 1 + 1 = x by omega] at hstep
        have hstep3 := hasucc (x - 4)
        rw [show x - 4 + 1 = x - 3 by omega] at hstep3
        have hf1eq : A047347.P14313204034735099570.f1 x =
            A047347.P14313204034735099570.f1 (x - 3) := by
          rw [hf1exp x (by omega), hf1exp (x - 3) (by omega),
            show x % 3 = (x - 3) % 3 by omega]
        have hstepZ : (A047347.P14313204034735099570.a x : ℤ) =
            (A047347.P14313204034735099570.a (x - 1) : ℤ) +
            (A047347.P14313204034735099570.f1 x : ℤ) := by
          exact_mod_cast hstep
        have hstep3Z : (A047347.P14313204034735099570.a (x - 3) : ℤ) =
            (A047347.P14313204034735099570.a (x - 4) : ℤ) +
            (A047347.P14313204034735099570.f1 (x - 3) : ℤ) := by
          exact_mod_cast hstep3
        have e1 := ih (x - 1) (by omega)
        have e3 := ih (x - 3) (by omega)
        have e4 := ih (x - 4) (by omega)
        rw [hbn, ← e1, ← e3, ← e4, hstepZ, hstep3Z, hf1eq]
        ring
      · have hxlt : x < 4 := by omega
        interval_cases x <;>
          simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  rw [show A047347 (n + 1) = A047347.P7840429224213069562.a n by
    simp [A047347], key n]
