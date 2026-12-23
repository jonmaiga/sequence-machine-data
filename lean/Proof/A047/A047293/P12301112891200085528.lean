import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6` -/
theorem A047293.P12301112891200085528.correct : A047293.P12301112891200085528.Spec := by
  have hf : ∀ m : ℕ, A047293 (m + 1) =
      ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ := by
    intro m
    simp [A047293, A047293.P14738419033984554259.a]
  have hshift : ∀ m : ℕ, A047293 (m + 4 + 1) = A047293 (m + 1) + 7 := by
    intro m
    rw [hf (m + 4), hf m]
    have harg : (7 * ((m + 4 : ℕ) : ℚ) + 2) / 2 =
        (7 * (m : ℚ) + 2) / 2 + 14 := by
      push_cast
      ring
    rw [harg]
    have hceil : ⌈(7 * (m : ℚ) + 2) / 2 + 14⌉ =
        ⌈(7 * (m : ℚ) + 2) / 2⌉ + 14 := by
      apply le_antisymm
      · apply Int.ceil_le.mpr
        push_cast
        have hle := Int.le_ceil ((7 * (m : ℚ) + 2) / 2)
        linarith
      · have hle2 : ⌈(7 * (m : ℚ) + 2) / 2⌉ ≤
            ⌈(7 * (m : ℚ) + 2) / 2 + 14⌉ - 14 := by
          apply Int.ceil_le.mpr
          push_cast
          have hle := Int.le_ceil ((7 * (m : ℚ) + 2) / 2 + 14)
          linarith
        omega
    rw [hceil]
    have hfloor : ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2 + 7⌋ =
        ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ + 7 := by
      apply le_antisymm
      · have hle : ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2 + 7⌋ - 7 ≤
            ⌊(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ := by
          apply Int.le_floor.mpr
          push_cast
          have hfl := Int.floor_le ((⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2 + 7)
          linarith
        omega
      · apply Int.le_floor.mpr
        push_cast
        have hfl := Int.floor_le ((⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2)
        linarith
    rw [← hfloor]
    congr 1
    push_cast
    ring
  have ha0 : P12301112891200085528.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 4, 6] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (show (0 : ℕ) < ([0, 2, 4, 6] : List ℕ).length by decide)
  have ha1 : P12301112891200085528.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 4, 6] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (show (1 : ℕ) < ([0, 2, 4, 6] : List ℕ).length by decide)
  have ha2 : P12301112891200085528.a 2 = 4 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 4, 6] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (show (2 : ℕ) < ([0, 2, 4, 6] : List ℕ).length by decide)
  have ha3 : P12301112891200085528.a 3 = 6 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 4, 6] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (show (3 : ℕ) < ([0, 2, 4, 6] : List ℕ).length by decide)
  have hf0 : A047293 (0 + 1) = 0 := by
    rw [hf]
    norm_num
  have hf1 : A047293 (1 + 1) = 2 := by
    rw [hf]
    norm_num
  have hf2 : A047293 (2 + 1) = 4 := by
    rw [hf]
    norm_num
  have hf3 : A047293 (3 + 1) = 6 := by
    rw [hf]
    norm_num
  have hastep : ∀ m : ℕ, 4 ≤ m →
      P12301112891200085528.a m = P12301112891200085528.a (m - 4) + 7 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 6] : List ℕ) (fun (n : ℕ) (a : ℕ → ℕ) => a (n - 4) + 7) (show ([0, 2, 4, 6] : List ℕ).length ≤ m by simpa using hm)
    have hlt : m - 4 < m := by omega
    simpa [P12301112891200085528.a, hlt] using h
  have key : ∀ n : ℕ, (P12301112891200085528.a n : ℤ) = A047293 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hf0, hf1, hf2, hf3]
      · have hlt : n - 4 < n := by omega
        have ih' := ih (n - 4) hlt
        have hsn : A047293 (n + 1) = A047293 (n - 4 + 1) + 7 := by
          have h := hshift (n - 4)
          rwa [show n - 4 + 4 = n by omega] at h
        rw [hastep n (by omega : 4 ≤ n)]
        push_cast
        rw [ih', hsn]
  exact key
