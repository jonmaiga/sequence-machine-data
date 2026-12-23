import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(2*gcd(3, n)-(1-a(n-1)))` with `a(0)=1` -/
theorem A047360.P9626895648379158897.correct : A047360.P9626895648379158897.Spec := by
  unfold P9626895648379158897.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [P9626895648379158897.a, A047360, A047360.P1163644791764173806.a, SequenceMachineLib.rec_of_lt]
    · have hn1 : 1 ≤ n := by omega
      have hlt : n - 1 < n := by omega
      have hle : ([1] : List ℤ).length ≤ n := by simpa using hn1
      have hstep : P9626895648379158897.a n =
          (2 * Nat.gcd 3 n : ℤ) - (1 - P9626895648379158897.a (n - 1)) := by
        simp only [P9626895648379158897.a]
        rw [SequenceMachineLib.rec_of_le ([1] : List ℤ) _ hle]
        simp [hlt]
      have ih1 := ih (n - 1) hlt
      have hR : ∀ m : ℕ, A047360 (m + 1) = 4 * ⌊(m : ℚ) / 3⌋ + (m : ℤ) + 1 := by
        intro m
        simp [A047360, A047360.P1163644791764173806.a]
        ring
      have hf0 : ∀ k : ℕ, ⌊((3 * k : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
        intro k
        have h : ((3 * k : ℕ) : ℚ) / 3 = (k : ℚ) := by push_cast; ring
        rw [h]
        simp
      have hf1 : ∀ k : ℕ, ⌊(((3 * k + 1 : ℕ)) : ℚ) / 3⌋ = (k : ℤ) := by
        intro k
        have h : (((3 * k + 1 : ℕ)) : ℚ) / 3 = (k : ℚ) + 1 / 3 := by push_cast; ring
        rw [h, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hf2 : ∀ k : ℕ, ⌊(((3 * k + 2 : ℕ)) : ℚ) / 3⌋ = (k : ℤ) := by
        intro k
        have h : (((3 * k + 2 : ℕ)) : ℚ) / 3 = (k : ℚ) + 2 / 3 := by push_cast; ring
        rw [h, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hcastprev : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 3 := ⟨n / 3 - 1, by omega⟩
        have hkprev : n - 1 = 3 * k + 2 := by omega
        have hfn : ⌊(n : ℚ) / 3⌋ = ((k + 1 : ℕ) : ℤ) := by
          rw [hk]
          have he : 3 * k + 3 = 3 * (k + 1) := by ring
          rw [he]
          exact hf0 (k + 1)
        have hfprev : ⌊(((n - 1 : ℕ)) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hkprev]
          exact hf2 k
        have hgcd : Nat.gcd 3 n = 3 := by
          apply Nat.dvd_antisymm
          · exact Nat.gcd_dvd_left 3 n
          · apply Nat.dvd_gcd
            · exact dvd_refl 3
            · rw [hk]
              exact ⟨k + 1, by ring⟩
        have hkn : (n : ℤ) = 3 * (k : ℤ) + 3 := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hk
          push_cast at h
          linarith
        rw [hstep, ih1, hgcd, hR n, hR (n - 1), hfn, hfprev, hcastprev, hkn]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
        have hkprev : n - 1 = 3 * k := by omega
        have hfn : ⌊(n : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hk]
          exact hf1 k
        have hfprev : ⌊(((n - 1 : ℕ)) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hkprev]
          exact hf0 k
        have hkn : (n : ℤ) = 3 * (k : ℤ) + 1 := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hk
          push_cast at h
          linarith
        have hgcd : Nat.gcd 3 n = 1 := by
          apply Nat.dvd_antisymm
          · have hd3 : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ (3 : ℤ) := by
              exact_mod_cast Nat.gcd_dvd_left 3 n
            have hdn : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) := by
              exact_mod_cast Nat.gcd_dvd_right 3 n
            have hdmultiple : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ ((k * 3 : ℕ) : ℤ) := by
              apply dvd_trans hd3
              exact ⟨(k : ℤ), by push_cast; ring⟩
            have hsub := dvd_sub hdn hdmultiple
            have heq : ((n : ℕ) : ℤ) - ((k * 3 : ℕ) : ℤ) = (1 : ℤ) := by
              push_cast
              rw [hkn]
              ring
            rw [heq] at hsub
            exact_mod_cast hsub
          · exact one_dvd _
        rw [hstep, ih1, hgcd, hR n, hR (n - 1), hfn, hfprev, hcastprev, hkn]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
        have hkprev : n - 1 = 3 * k + 1 := by omega
        have hfn : ⌊(n : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hk]
          exact hf2 k
        have hfprev : ⌊(((n - 1 : ℕ)) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hkprev]
          exact hf1 k
        have hkn : (n : ℤ) = 3 * (k : ℤ) + 2 := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hk
          push_cast at h
          linarith
        have hgcd : Nat.gcd 3 n = 1 := by
          apply Nat.dvd_antisymm
          · have hd3 : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ (3 : ℤ) := by
              exact_mod_cast Nat.gcd_dvd_left 3 n
            have hdn : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) := by
              exact_mod_cast Nat.gcd_dvd_right 3 n
            have hdmultiple : ((Nat.gcd 3 n : ℕ) : ℤ) ∣ (((k + 1) * 3 : ℕ) : ℤ) := by
              apply dvd_trans hd3
              exact ⟨((k : ℤ) + 1), by push_cast; ring⟩
            have hsub := dvd_sub hdmultiple hdn
            have heq : (((k + 1) * 3 : ℕ) : ℤ) - ((n : ℕ) : ℤ) = (1 : ℤ) := by
              push_cast
              rw [hkn]
              ring
            rw [heq] at hsub
            exact_mod_cast hsub
          · exact one_dvd _
        rw [hstep, ih1, hgcd, hR n, hR (n - 1), hfn, hfprev, hcastprev, hkn]
        push_cast
        ring
