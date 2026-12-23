import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(and(1, n)+1)²]+n` -/
theorem A047336.P14133271934556688723.correct : A047336.P14133271934556688723.Spec := by
  have hland : ∀ t : ℕ, Nat.land 1 t = t % 2 := by
    intro t
    simp
  have hpair : ∀ m : ℕ, P14133271934556688723.f1 m + P14133271934556688723.f1 (m + 1) = 5 := by
    intro m
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hf : ∀ t : ℕ, P14133271934556688723.f1 t = (t % 2 + 1) ^ 2 := by
      intro t
      simp [P14133271934556688723.f1, hland]
    rw [hf m, hf (m + 1)]
    rcases hm with h | h
    · have h2 : (m + 1) % 2 = 1 := by omega
      simp [h, h2]
    · have h2 : (m + 1) % 2 = 0 := by omega
      simp [h, h2]
  have hb0 : A047336.P15188184093084542706.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 6] (fun n a => a (n - 2) + 7) (show 0 < [1, 6].length by decide)
    simpa [A047336.P15188184093084542706.a] using h
  have hb1 : A047336.P15188184093084542706.a 1 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [1, 6] (fun n a => a (n - 2) + 7) (show 1 < [1, 6].length by decide)
    simpa [A047336.P15188184093084542706.a] using h
  have hb2 : ∀ k : ℕ, A047336.P15188184093084542706.a (k + 2) =
      A047336.P15188184093084542706.a k + 7 := by
    intro k
    have hlen : [1, 6].length ≤ k + 2 := by
      show 2 ≤ k + 2
      omega
    have hk : k < k + 2 := by omega
    have hk2 : k + 2 - 2 = k := by omega
    have h := SequenceMachineLib.rec_of_le [1, 6] (fun n a => a (n - 2) + 7) hlen
    simpa [A047336.P15188184093084542706.a, hk, hk2] using h
  have hLsucc : ∀ k : ℕ, P14133271934556688723.a (k + 1) =
      P14133271934556688723.a k + P14133271934556688723.f1 (k + 1) + 1 := by
    intro k
    simp only [P14133271934556688723.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hL2 : ∀ k : ℕ, P14133271934556688723.a (k + 2) =
      P14133271934556688723.a k + 7 := by
    intro k
    have hp : P14133271934556688723.f1 (k + 1) + P14133271934556688723.f1 (k + 2) = 5 :=
      hpair (k + 1)
    have h1 := hLsucc k
    have h2 : P14133271934556688723.a (k + 2) =
        P14133271934556688723.a (k + 1) + P14133271934556688723.f1 (k + 2) + 1 :=
      hLsucc (k + 1)
    omega
  have hL0 : P14133271934556688723.a 0 = 1 := by
    simp [P14133271934556688723.a, P14133271934556688723.f1]
  have hL1 : P14133271934556688723.a 1 = 6 := by
    simp [P14133271934556688723.a, P14133271934556688723.f1, Finset.sum_range_succ]
  have hkey : ∀ k : ℕ, P14133271934556688723.a k = A047336.P15188184093084542706.a k ∧
      P14133271934556688723.a (k + 1) = A047336.P15188184093084542706.a (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp [hL0, hb0, hL1, hb1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : P14133271934556688723.a (k + 2) =
          A047336.P15188184093084542706.a (k + 2) := by
        rw [hL2 k, hb2 k, ih.1]
      exact hstep
  intro n
  have hn := (hkey n).1
  simp only [A047336, Nat.add_sub_cancel]
  rw [hn]
