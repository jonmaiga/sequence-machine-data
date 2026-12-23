import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, C(n, 2))]-2` -/
theorem A047376.P3040607009445712690.correct : A047376.P3040607009445712690.Spec := by
  intro n
  have hconv : ∀ k : ℕ, A047376 (k + 1) = A047376.P16363263419380333710.a k := by
    intro k
    simp [A047376]
  have hfper : ∀ k : ℕ, P3040607009445712690.f1 (k + 3) = P3040607009445712690.f1 k := by
    intro k
    have hchoose : Nat.choose (k + 3) 2 = Nat.choose k 2 + 3 * (k + 1) := by
      have e1 : Nat.choose (k + 3) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 :=
        Nat.choose_succ_succ _ _
      have e2 : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 1 + Nat.choose (k + 1) 2 :=
        Nat.choose_succ_succ _ _
      have e3 : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 :=
        Nat.choose_succ_succ _ _
      simp only [Nat.choose_one_right] at e1 e2 e3
      omega
    have hgcd : ∀ m t : ℕ, Nat.gcd 3 (m + 3 * t) = Nat.gcd 3 m := by
      intro m t
      have hiff : (3 ∣ m + 3 * t) ↔ 3 ∣ m := by omega
      have hprime : Nat.Prime 3 := by norm_num
      by_cases hm : 3 ∣ m
      · have h1 : 3 ∣ m + 3 * t := hiff.mpr hm
        have e1 : Nat.gcd 3 (m + 3 * t) = 3 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
            (Nat.dvd_gcd dvd_rfl h1)
        have e2 : Nat.gcd 3 m = 3 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
            (Nat.dvd_gcd dvd_rfl hm)
        rw [e1, e2]
      · have h1 : ¬ 3 ∣ m + 3 * t := fun h => hm (hiff.mp h)
        have e1 : Nat.gcd 3 (m + 3 * t) = 1 := by
          have hd := Nat.gcd_dvd_left 3 (m + 3 * t)
          rcases (Nat.dvd_prime hprime).mp hd with h | h
          · exact h
          · exfalso
            apply h1
            have hdvd := Nat.gcd_dvd_right 3 (m + 3 * t)
            rw [h] at hdvd
            exact hdvd
        have e2 : Nat.gcd 3 m = 1 := by
          have hd := Nat.gcd_dvd_left 3 m
          rcases (Nat.dvd_prime hprime).mp hd with h | h
          · exact h
          · exfalso
            apply hm
            have hdvd := Nat.gcd_dvd_right 3 m
            rw [h] at hdvd
            exact hdvd
        rw [e1, e2]
    simp only [P3040607009445712690.f1, SequenceMachineLib.memo_apply, hchoose, hgcd]
  have hrec : ∀ k : ℕ,
      A047376.P16363263419380333710.a (k + 4) =
        A047376.P16363263419380333710.a (k + 3) +
          A047376.P16363263419380333710.a (k + 1) -
            A047376.P16363263419380333710.a k := by
    intro k
    have h1 : k + 4 - 1 < k + 4 := by omega
    have h2 : k + 4 - 3 < k + 4 := by omega
    have h3 : k + 4 - 4 < k + 4 := by omega
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 3 = k + 1 := by omega
    have e3 : k + 4 - 4 = k := by omega
    show SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 4) =
      SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 3) +
        SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k + 1) -
        SequenceMachineLib.rec ([1, 4, 5, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k
    rw [SequenceMachineLib.rec_of_le _ _
      (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [h1, h2, h3, if_true]
    simp only [e1, e2, e3]
  have hLrec : ∀ k : ℕ,
      P3040607009445712690.a (k + 4) =
        P3040607009445712690.a (k + 3) + P3040607009445712690.a (k + 1) -
          P3040607009445712690.a k := by
    intro k
    have hf : P3040607009445712690.f1 (k + 4) = P3040607009445712690.f1 (k + 1) :=
      hfper (k + 1)
    simp only [P3040607009445712690.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Nat.cast_add]
    rw [hf]
    ring
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn4 : 4 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have IH3 : P3040607009445712690.a (m + 3) =
          A047376.P16363263419380333710.a (m + 3) := by
        have h := IH (m + 3) (by omega)
        rwa [hconv (m + 3)] at h
      have IH1 : P3040607009445712690.a (m + 1) =
          A047376.P16363263419380333710.a (m + 1) := by
        have h := IH (m + 1) (by omega)
        rwa [hconv (m + 1)] at h
      have IH0 : P3040607009445712690.a m =
          A047376.P16363263419380333710.a m := by
        have h := IH m (by omega)
        rwa [hconv m] at h
      rw [hconv (m + 4), hrec m, ← IH3, ← IH1, ← IH0, hLrec m]
    · have hnlt : n < 4 := by omega
      interval_cases n <;>
        norm_num [hconv, P3040607009445712690.a, P3040607009445712690.f1,
          A047376.P16363263419380333710.a, SequenceMachineLib.rec_of_lt,
          Finset.sum_range_succ]
