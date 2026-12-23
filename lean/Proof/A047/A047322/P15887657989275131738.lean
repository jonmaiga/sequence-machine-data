import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4^a(∑[n]²%n)]` with `a(0)=0` -/
theorem A047322.P15887657989275131738.correct : A047322.P15887657989275131738.Spec := by
  have hf0 : A047322.P15887657989275131738.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0] (fun n g => 4 ^ g ((∑ j ∈ Finset.range (n + 1), A047322.P15887657989275131738.f2 j) ^ 2 % n)) (n := 0) (by decide)
    simpa [A047322.P15887657989275131738.f1] using h
  have hrec : ∀ n, 1 ≤ n → A047322.P15887657989275131738.f1 n = 4 ^ A047322.P15887657989275131738.f1 ((∑ j ∈ Finset.range (n + 1), j) ^ 2 % n) := by
    intro n hn
    have hm : ((∑ j ∈ Finset.range (n + 1), j) ^ 2 % n) < n := Nat.mod_lt _ (by omega)
    have h := SequenceMachineLib.rec_of_le [0] (fun n g => 4 ^ g ((∑ j ∈ Finset.range (n + 1), A047322.P15887657989275131738.f2 j) ^ 2 % n)) (n := n) (by simpa using hn)
    simpa [A047322.P15887657989275131738.f1, A047322.P15887657989275131738.f2, hm] using h
  have hsum2 : ∀ n, 2 * (∑ j ∈ Finset.range (n + 1), j) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hf1 : ∀ n, A047322.P15887657989275131738.f1 n = if n = 0 then 0 else if n % 4 = 2 then 4 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [hf0]
      · have hn1 : 1 ≤ n := by omega
        rw [hrec n hn1]
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
          have hS_eq : (∑ j ∈ Finset.range (n + 1), j) = 2 * k * (4 * k + 1) := by
            have h2 : 2 * (∑ j ∈ Finset.range (n + 1), j) = 2 * (2 * k * (4 * k + 1)) := by
              rw [hsum2 n, hk]
              ring
            omega
          have hsq : (∑ j ∈ Finset.range (n + 1), j) ^ 2 = 0 + n * (k * (4 * k + 1) ^ 2) := by
            rw [hS_eq, hk]
            ring
          have hmod : (∑ j ∈ Finset.range (n + 1), j) ^ 2 % n = 0 := by simp [hsq]
          rw [hmod]
          simp [hf0, hn0, hr]
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
          have hS_eq : (∑ j ∈ Finset.range (n + 1), j) = (4 * k + 1) * (2 * k + 1) := by
            have h2 : 2 * (∑ j ∈ Finset.range (n + 1), j) = 2 * ((4 * k + 1) * (2 * k + 1)) := by
              rw [hsum2 n, hk]
              ring
            omega
          have hsq : (∑ j ∈ Finset.range (n + 1), j) ^ 2 = 0 + n * ((4 * k + 1) * (2 * k + 1) ^ 2) := by
            rw [hS_eq, hk]
            ring
          have hmod : (∑ j ∈ Finset.range (n + 1), j) ^ 2 % n = 0 := by simp [hsq]
          rw [hmod]
          simp [hf0, hn0, hr]
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
          have hn2 : n / 2 = 2 * k + 1 := by omega
          have hlt : n / 2 < n := by omega
          have hS_eq : (∑ j ∈ Finset.range (n + 1), j) = (2 * k + 1) * (4 * k + 3) := by
            have h2 : 2 * (∑ j ∈ Finset.range (n + 1), j) = 2 * ((2 * k + 1) * (4 * k + 3)) := by
              rw [hsum2 n, hk]
              ring
            omega
          have hsq : (∑ j ∈ Finset.range (n + 1), j) ^ 2 = n / 2 + n * (16 * k ^ 3 + 32 * k ^ 2 + 21 * k + 4) := by
            rw [hS_eq, hn2, hk]
            ring
          have hmod : (∑ j ∈ Finset.range (n + 1), j) ^ 2 % n = n / 2 := by simp [hsq, Nat.mod_eq_of_lt hlt]
          rw [hmod]
          have ih2 := ih (n / 2) hlt
          have hne0 : n / 2 ≠ 0 := by omega
          have hne2 : (n / 2) % 4 ≠ 2 := by omega
          simp [ih2, hn0, hr, hne0, hne2]
        · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
          have hS_eq : (∑ j ∈ Finset.range (n + 1), j) = (4 * k + 3) * (2 * k + 2) := by
            have h2 : 2 * (∑ j ∈ Finset.range (n + 1), j) = 2 * ((4 * k + 3) * (2 * k + 2)) := by
              rw [hsum2 n, hk]
              ring
            omega
          have hsq : (∑ j ∈ Finset.range (n + 1), j) ^ 2 = 0 + n * ((4 * k + 3) * (2 * k + 2) ^ 2) := by
            rw [hS_eq, hk]
            ring
          have hmod : (∑ j ∈ Finset.range (n + 1), j) ^ 2 % n = 0 := by simp [hsq]
          rw [hmod]
          simp [hf0, hn0, hr]
  have ha_step_nat : ∀ m, 1 ≤ m → A047322.P15887657989275131738.a m = A047322.P15887657989275131738.a (m - 1) + A047322.P15887657989275131738.f1 m := by
    intro m hm
    have e : m - 1 + 1 = m := Nat.sub_add_cancel hm
    simp only [A047322.P15887657989275131738.a, SequenceMachineLib.memo_apply]
    rw [e, Finset.sum_range_succ]
  have hmain : ∀ n, (A047322.P15887657989275131738.a n : ℤ) = A047322.P466462821680906753.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : 5 ≤ n
      · have hArec : A047322.P466462821680906753.a n = A047322.P466462821680906753.a (n - 1) + A047322.P466462821680906753.a (n - 4) - A047322.P466462821680906753.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn5)
          have h1 : n - 1 < n := by omega
          have h4 : n - 4 < n := by omega
          have h5 : n - 5 < n := by omega
          simpa [A047322.P466462821680906753.a, h1, h4, h5] using h
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hstepn : (A047322.P15887657989275131738.a n : ℤ) = (A047322.P15887657989275131738.a (n - 1) : ℤ) + (A047322.P15887657989275131738.f1 n : ℤ) := by
          exact_mod_cast ha_step_nat n (by omega)
        have hstep4 : (A047322.P15887657989275131738.a (n - 4) : ℤ) = (A047322.P15887657989275131738.a (n - 5) : ℤ) + (A047322.P15887657989275131738.f1 (n - 4) : ℤ) := by
          have h := ha_step_nat (n - 4) (by omega)
          have e : n - 4 - 1 = n - 5 := by omega
          rw [e] at h
          exact_mod_cast h
        have hfperiod : A047322.P15887657989275131738.f1 n = A047322.P15887657989275131738.f1 (n - 4) := by
          rw [hf1 n, hf1 (n - 4)]
          have e1 : n ≠ 0 := by omega
          have e2 : n - 4 ≠ 0 := by omega
          have e3 : (n - 4) % 4 = n % 4 := by omega
          simp [e1, e2, e3]
        rw [hArec, ← ih1, ← ih4, ← ih5, hstepn, hstep4, hfperiod]
        ring
      · have hn4 : n ≤ 4 := by omega
        have hA0 : A047322.P466462821680906753.a 0 = 0 := by
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
          simpa [A047322.P466462821680906753.a] using h
        have hA1 : A047322.P466462821680906753.a 1 = 1 := by
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
          simpa [A047322.P466462821680906753.a] using h
        have hA2 : A047322.P466462821680906753.a 2 = 5 := by
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
          simpa [A047322.P466462821680906753.a] using h
        have hA3 : A047322.P466462821680906753.a 3 = 6 := by
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
          simpa [A047322.P466462821680906753.a] using h
        have hA4 : A047322.P466462821680906753.a 4 = 7 := by
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
          simpa [A047322.P466462821680906753.a] using h
        interval_cases n <;>
          simp [A047322.P15887657989275131738.a, hf1, hA0, hA1, hA2, hA3, hA4, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  unfold A047322.P15887657989275131738.Spec
  intro n
  rw [hmain n]
  simp [A047322]
