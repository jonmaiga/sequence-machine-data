import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[9%dr(2*n+n-1)]` -/
theorem A047266.P8443292691721543928.correct : A047266.P8443292691721543928.Spec := by
  intro n
  have hf0 : P8443292691721543928.f1 0 = 0 := by
    simp only [P8443292691721543928.f1, SequenceMachineLib.memo_apply]
    norm_num [SequenceMachineLib.digitalRoot]
  have hf : ∀ k : ℕ, k ≠ 0 →
      P8443292691721543928.f1 k = if k % 3 = 2 then 4 else 1 := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hdig : SequenceMachineLib.digitalRoot (2 * (k : ℤ) + ((k : ℤ) - 1)) =
        1 + (3 * k - 2) % 9 := by
      unfold SequenceMachineLib.digitalRoot
      have hne : (2 * (k : ℤ) + ((k : ℤ) - 1)) ≠ 0 := by
        have hk1z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
        omega
      rw [if_neg hne]
      have he : (2 * (k : ℤ) + ((k : ℤ) - 1)) = ((3 * k - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]
        push_cast
        ring
      rw [he, Int.natAbs_natCast]
      have hsub : 3 * k - 1 - 1 = 3 * k - 2 := by omega
      rw [hsub]
    simp only [P8443292691721543928.f1, SequenceMachineLib.memo_apply]
    rw [hdig]
    by_cases h2 : k % 3 = 2
    · have hm : (3 * k - 2) % 9 = 4 := by omega
      simp [hm, h2]
    · rw [if_neg h2]
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1) with h | h
      · have hm : (3 * k - 2) % 9 = 7 := by omega
        simp [hm, h2]
      · have hm : (3 * k - 2) % 9 = 1 := by omega
        simp [hm, h2]
  have hper : ∀ k : ℕ, 4 ≤ k →
      P8443292691721543928.f1 k = P8443292691721543928.f1 (k - 3) := by
    intro k hk
    rw [hf k (by omega), hf (k - 3) (by omega)]
    have hm : (k - 3) % 3 = k % 3 := by omega
    rw [hm]
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      P8443292691721543928.a k = P8443292691721543928.a (k - 1) +
        P8443292691721543928.f1 k := by
    intro k hk
    simp only [P8443292691721543928.a, SequenceMachineLib.memo_apply]
    have hkk : k - 1 + 1 = k := by omega
    rw [hkk, Finset.sum_range_succ]
  have hf1v : P8443292691721543928.f1 1 = 1 := by
    simp [hf 1 (by norm_num)]
  have hf2v : P8443292691721543928.f1 2 = 4 := by
    simp [hf 2 (by norm_num)]
  have hf3v : P8443292691721543928.f1 3 = 1 := by
    simp [hf 3 (by norm_num)]
  have ha0 : P8443292691721543928.a 0 = 0 := by
    simp [P8443292691721543928.a, hf0]
  have ha1 : P8443292691721543928.a 1 = 1 := by
    have h := hdiff 1 (by omega)
    simpa [ha0, hf1v] using h
  have ha2 : P8443292691721543928.a 2 = 5 := by
    have h := hdiff 2 (by omega)
    simpa [ha1, hf2v] using h
  have ha3 : P8443292691721543928.a 3 = 6 := by
    have h := hdiff 3 (by omega)
    simpa [ha2, hf3v] using h
  have hB0 : A047266.P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047266.P2940400626504877787.a] using h
  have hB1 : A047266.P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047266.P2940400626504877787.a] using h
  have hB2 : A047266.P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047266.P2940400626504877787.a] using h
  have hB3 : A047266.P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047266.P2940400626504877787.a] using h
  have hBrec : ∀ m : ℕ, 4 ≤ m →
      A047266.P2940400626504877787.a m =
        A047266.P2940400626504877787.a (m - 1) +
        A047266.P2940400626504877787.a (m - 3) -
        A047266.P2940400626504877787.a (m - 4) := by
    intro m hm
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simp; omega)
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simpa [A047266.P2940400626504877787.a, h1, h3, h4] using hrec
  have hmain : ∀ m : ℕ, (P8443292691721543928.a m : ℤ) =
      A047266.P2940400626504877787.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m
      · simp [ha0, hB0]
      · simp [ha1, hB1]
      · simp [ha2, hB2]
      · simp [ha3, hB3]
    · have hm4 : 4 ≤ m := by omega
      rw [hBrec m hm4, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
        ← ih (m - 4) (by omega)]
      have hd1 : (P8443292691721543928.a m : ℤ) =
          (P8443292691721543928.a (m - 1) : ℤ) +
          (P8443292691721543928.f1 m : ℤ) := by
        have h := hdiff m (by omega)
        exact_mod_cast h
      have hd3 : (P8443292691721543928.a (m - 3) : ℤ) =
          (P8443292691721543928.a (m - 4) : ℤ) +
          (P8443292691721543928.f1 (m - 3) : ℤ) := by
        have h := hdiff (m - 3) (by omega)
        have e : m - 3 - 1 = m - 4 := by omega
        rw [e] at h
        exact_mod_cast h
      have hperz : (P8443292691721543928.f1 m : ℤ) =
          (P8443292691721543928.f1 (m - 3) : ℤ) := by
        exact_mod_cast hper m hm4
      rw [hd1, hd3, hperz]
      ring
  rw [hmain n]
  simp [A047266]
