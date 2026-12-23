import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(1-∑[gcd(1-n, ∑[n])²])` -/
theorem A047279.P2425652405238710096.correct : A047279.P2425652405238710096.Spec := by
  intro n
  have hS2 : ∀ n : ℕ, 2 * (∑ j ∈ Finset.range (n + 1), P2425652405238710096.f2 j) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp [P2425652405238710096.f2]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hf : P2425652405238710096.f2 (n + 1) = n + 1 := by
        simp [P2425652405238710096.f2]
      rw [hf]
      ring_nf at ih ⊢
      omega
  have hf1 : ∀ n : ℕ, P2425652405238710096.f1 n = if n % 4 = 3 then 4 else 1 := by
    intro n
    have hg : ∀ n : ℕ, Int.gcd (1 - (n : ℤ)) (((∑ j ∈ Finset.range (n + 1), P2425652405238710096.f2 j : ℕ)) : ℤ) =
        if n % 4 = 3 then 2 else 1 := by
      intro n
      rcases n with _ | d
      · have hsum0 : (∑ j ∈ Finset.range (0 + 1), P2425652405238710096.f2 j) = 0 := by
          simp [P2425652405238710096.f2]
        rw [hsum0]
        decide
      · show Int.gcd (1 - (((d + 1 : ℕ)) : ℤ)) (((∑ j ∈ Finset.range (d + 1 + 1), P2425652405238710096.f2 j : ℕ)) : ℤ) =
          if (d + 1) % 4 = 3 then 2 else 1
        generalize hSdef : (∑ j ∈ Finset.range (d + 1 + 1), P2425652405238710096.f2 j) = S
        have hnat : Int.gcd (1 - (((d + 1 : ℕ)) : ℤ)) (((S : ℕ)) : ℤ) = Nat.gcd d S := by
          have h1 : (1 - (((d + 1 : ℕ)) : ℤ)) = -(d : ℤ) := by
            push_cast
            ring
          show Nat.gcd (Int.natAbs (1 - (((d + 1 : ℕ)) : ℤ))) (Int.natAbs (((S : ℕ)) : ℤ)) = Nat.gcd d S
          rw [h1]
          simp
        rw [hnat]
        have h2S : 2 * S = (d + 1) * (d + 2) := by
          have h := hS2 (d + 1)
          rw [hSdef] at h
          rw [h]
        have h2eq : 2 * S = d * (d + 3) + 2 := by
          rw [h2S]
          ring
        have hgdvd2 : Nat.gcd d S ∣ 2 := by
          have hdvdS : Nat.gcd d S ∣ S := by apply Nat.gcd_dvd_right
          have hdvdD : Nat.gcd d S ∣ d := by apply Nat.gcd_dvd_left
          have h1 : Nat.gcd d S ∣ 2 * S := dvd_mul_of_dvd_right hdvdS 2
          have h2 : Nat.gcd d S ∣ d * (d + 3) + 2 := by
            rw [← h2eq]
            exact h1
          have h3 : Nat.gcd d S ∣ d * (d + 3) := dvd_mul_of_dvd_left hdvdD _
          have h2i : ((Nat.gcd d S : ℕ) : ℤ) ∣ (((d * (d + 3) + 2 : ℕ)) : ℤ) := by
            exact_mod_cast h2
          have h3i : ((Nat.gcd d S : ℕ) : ℤ) ∣ (((d * (d + 3) : ℕ)) : ℤ) := by
            exact_mod_cast h3
          have hsub := dvd_sub h2i h3i
          have hsub2 : ((Nat.gcd d S : ℕ) : ℤ) ∣ (2 : ℤ) := by
            convert hsub using 1
            push_cast
            ring
          exact_mod_cast hsub2
        have hpar : (2 ∣ d ∧ 2 ∣ S) ↔ d % 4 = 2 := by
          obtain ⟨k, r, hr, hd⟩ : ∃ k r, r < 4 ∧ d = 4 * k + r := ⟨d / 4, d % 4, by omega, by omega⟩
          interval_cases r
          · have hSval : S = 2 * (4 * k * k + 3 * k) + 1 := by
              have h2 := h2S
              rw [hd] at h2
              ring_nf at h2 ⊢
              omega
            have hnot : ¬ 2 ∣ S := by
              rw [hSval]
              omega
            constructor
            · intro h
              exact absurd h.2 hnot
            · intro h
              exfalso
              omega
          · have hnotd : ¬ 2 ∣ d := by omega
            constructor
            · intro h
              exact absurd h.1 hnotd
            · intro h
              exfalso
              omega
          · have hSval : S = 2 * (4 * k * k + 7 * k + 3) := by
              have h2 := h2S
              rw [hd] at h2
              ring_nf at h2 ⊢
              omega
            constructor
            · intro _
              omega
            · intro _
              refine ⟨?_, ?_⟩
              · exact ⟨2 * k + 1, by rw [hd]; ring⟩
              · rw [hSval]
                exact ⟨4 * k * k + 7 * k + 3, rfl⟩
          · have hnotd : ¬ 2 ∣ d := by omega
            constructor
            · intro h
              exact absurd h.1 hnotd
            · intro h
              exfalso
              omega
        have hgcase : Nat.gcd d S = 1 ∨ Nat.gcd d S = 2 :=
          (Nat.dvd_prime Nat.prime_two).mp hgdvd2
        by_cases hmod : (d + 1) % 4 = 3
        · rw [if_pos hmod]
          rcases hgcase with hgc | hgc
          · exfalso
            have hdmod : d % 4 = 2 := by omega
            have hpar' : 2 ∣ d ∧ 2 ∣ S := hpar.mpr hdmod
            have h2g : 2 ∣ Nat.gcd d S := Nat.dvd_gcd_iff.mpr hpar'
            rw [hgc] at h2g
            omega
          · exact hgc
        · rw [if_neg hmod]
          rcases hgcase with hgc | hgc
          · exact hgc
          · exfalso
            have h2g : 2 ∣ Nat.gcd d S := by simp [hgc]
            have hpar' : 2 ∣ d ∧ 2 ∣ S := Nat.dvd_gcd_iff.mp h2g
            have hdmod : d % 4 = 2 := hpar.mp hpar'
            omega
    simp only [P2425652405238710096.f1, SequenceMachineLib.memo_apply]
    rw [hg n]
    split_ifs <;> norm_num
  have hsumf : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P2425652405238710096.f1 j) =
      (n + 1) + 3 * ((n + 1) / 4) := by
    intro n
    induction n with
    | zero => simp [hf1]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf1 (n + 1)]
      split_ifs <;> omega
  have hB : ∀ n : ℕ, P18291416891113894150.a n = (((n + 3 * ((n + 1) / 4) : ℕ)) : ℤ) := by
    have hb0 : P18291416891113894150.a 0 = 0 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 0 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hb1 : P18291416891113894150.a 1 = 1 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 1 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hb2 : P18291416891113894150.a 2 = 2 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 2 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hb3 : P18291416891113894150.a 3 = 6 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 3 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hb4 : P18291416891113894150.a 4 = 7 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 4 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4]
    · have hge : 5 ≤ n := by omega
      have hrec : P18291416891113894150.a n =
          P18291416891113894150.a (n - 1) + P18291416891113894150.a (n - 4) -
            P18291416891113894150.a (n - 5) := by
        have hlen : ([0, 1, 2, 6, 7] : List ℤ).length ≤ n := by simpa using hge
        have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        simpa [P18291416891113894150.a, show n - 1 < n by omega, show n - 4 < n by omega,
          show n - 5 < n by omega] using h
      rw [hrec, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
      omega
  have ha : P2425652405238710096.a n = (((n + 3 * ((n + 1) / 4) : ℕ)) : ℤ) := by
    simp only [P2425652405238710096.a, SequenceMachineLib.memo_apply]
    rw [hsumf n]
    have hCcast : (((n + 1) + 3 * ((n + 1) / 4) : ℕ) : ℤ) =
        (((n + 3 * ((n + 1) / 4) : ℕ)) : ℤ) + 1 := by
      push_cast
      ring
    have hleNat : 1 ≤ (n + 1) + 3 * ((n + 1) / 4) := by omega
    have hle : (1 : ℤ) ≤ (((n + 1) + 3 * ((n + 1) / 4) : ℕ) : ℤ) := by
      exact_mod_cast hleNat
    have hnonpos : (1 : ℤ) - (((n + 1) + 3 * ((n + 1) / 4) : ℕ) : ℤ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos, hCcast]
    ring
  simp only [A047279]
  rw [Nat.add_sub_cancel, ha, hB n]
