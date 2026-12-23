import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3*char[4*(n+1)]+1]+gcd(1-n, ∑[n])` -/
theorem A047300.P1017340470293687370.correct : A047300.P1017340470293687370.Spec := by
  intro n
  have hf2 : ∀ j, P1017340470293687370.f2 j = 4 * (j + 1) := by
    intro j
    simp [P1017340470293687370.f2]
  have hex : ∀ j, (∃ k, P1017340470293687370.f2 k = j) ↔ (j ≠ 0 ∧ 4 ∣ j) := by
    intro j
    constructor
    · rintro ⟨k, hk⟩
      rw [hf2] at hk
      constructor
      · omega
      · exact ⟨k + 1, hk.symm⟩
    · rintro ⟨hj0, ⟨d, hd⟩⟩
      refine ⟨d - 1, ?_⟩
      rw [hf2]
      have hdpos : 0 < d := by omega
      omega
  have hf1 : ∀ j, P1017340470293687370.f1 j =
      if j ≠ 0 ∧ 4 ∣ j then 4 else 1 := by
    intro j
    simp only [P1017340470293687370.f1, SequenceMachineLib.memo_apply, hex j]
    split_ifs <;> norm_num
  have hsum1 : ∀ n, ∑ j ∈ Finset.range (n + 1), P1017340470293687370.f1 j =
      n + 1 + 3 * (n / 4) := by
    intro n
    induction n with
    | zero => simp [hf1]
    | succ n IH =>
      have hf1s : P1017340470293687370.f1 (n + 1) =
          if 4 ∣ (n + 1) then 4 else 1 := by
        rw [hf1 (n + 1)]
        simp
      rw [Finset.sum_range_succ, IH, hf1s]
      by_cases h : 4 ∣ (n + 1)
      · have hd : (n + 1) / 4 = n / 4 + 1 := by omega
        rw [if_pos h, hd]
        omega
      · have hd : (n + 1) / 4 = n / 4 := by omega
        rw [if_neg h, hd]
        omega
  have hf3 : ∀ j, P1017340470293687370.f3 j = j := by
    intro j
    simp [P1017340470293687370.f3]
  have hsum3two : ∀ n, 2 * (∑ j ∈ Finset.range (n + 1), P1017340470293687370.f3 j) =
      n * (n + 1) := by
    intro n
    induction n with
    | zero => simp [hf3]
    | succ n IH =>
      rw [Finset.sum_range_succ, hf3 (n + 1)]
      calc
        2 * ((∑ j ∈ Finset.range (n + 1), P1017340470293687370.f3 j) + (n + 1)) =
            2 * (∑ j ∈ Finset.range (n + 1), P1017340470293687370.f3 j) +
              2 * (n + 1) := by ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [IH]
        _ = (n + 1) * (n + 1 + 1) := by ring
  have hgcd_aux : ∀ k T : ℕ, 2 * T = (k + 1) * (k + 2) →
      Int.gcd (1 - (((k + 1 : ℕ)) : ℤ)) (T : ℤ) =
        if (k + 1) % 4 = 3 then 2 else 1 := by
    intro k T hT2
    have hTpos : 0 < T := by
      have hpos : 0 < (k + 1) * (k + 2) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have hInt : Int.gcd (1 - (((k + 1 : ℕ)) : ℤ)) (T : ℤ) = Nat.gcd k T := by
      have hcast : (1 - (((k + 1 : ℕ)) : ℤ)) = -(k : ℤ) := by
        push_cast
        ring
      rw [hcast]
      simp [Int.gcd]
    rw [hInt]
    have hgpos : 0 < Nat.gcd k T :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right k T) hTpos
    have hg_dvd2 : Nat.gcd k T ∣ 2 := by
      obtain ⟨u, hu⟩ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right k T) 2
      obtain ⟨v, hv⟩ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left k T) (k + 3)
      have hexpand : (k + 1) * (k + 2) = k * (k + 3) + 2 := by ring
      have heq2 : Nat.gcd k T * u = Nat.gcd k T * v + 2 := by omega
      have hle : Nat.gcd k T * v ≤ Nat.gcd k T * u := by omega
      have hvu : v ≤ u := Nat.le_of_mul_le_mul_left hle hgpos
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hvu
      have hgw : Nat.gcd k T * w = 2 := by
        have hmul : Nat.gcd k T * u = Nat.gcd k T * v + Nat.gcd k T * w := by
          rw [hw]; ring
        omega
      exact ⟨w, hgw.symm⟩
    have hg_le : Nat.gcd k T ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
    have hg12 : Nat.gcd k T = 1 ∨ Nat.gcd k T = 2 := by omega
    have hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hkmod with hk | hk | hk | hk
    · obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t := ⟨k / 4, by omega⟩
      have hne2 : Nat.gcd (4 * t) T ≠ 2 := by
        intro hg2
        have h2T : 2 ∣ T := by
          have h := Nat.gcd_dvd_right (4 * t) T
          rwa [hg2] at h
        have hTeq : T = (4 * t + 1) * (2 * t + 1) := by
          apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by norm_num)
          rw [hT2]
          ring
        obtain ⟨c, hc⟩ := h2T
        rw [hTeq] at hc
        ring_nf at hc
        omega
      have hcond : ¬ ((4 * t + 1) % 4 = 3) := by omega
      rw [if_neg hcond]
      rcases hg12 with h | h
      · exact h
      · exact absurd h hne2
    · have hcond : ¬ ((k + 1) % 4 = 3) := by omega
      rw [if_neg hcond]
      have hne2 : Nat.gcd k T ≠ 2 := by
        intro hg2
        have h2k : 2 ∣ k := by
          have h := Nat.gcd_dvd_left k T
          rwa [hg2] at h
        omega
      rcases hg12 with h | h
      · exact h
      · exact absurd h hne2
    · obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
      rw [if_pos (by omega : (4 * t + 2 + 1) % 4 = 3)]
      have h2k : 2 ∣ 4 * t + 2 := ⟨2 * t + 1, by ring⟩
      have hTeq : T = (4 * t + 3) * (2 * t + 2) := by
        apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by norm_num)
        rw [hT2]
        ring
      have h2T : 2 ∣ T := ⟨(4 * t + 3) * (t + 1), by rw [hTeq]; ring⟩
      have h2g : 2 ∣ Nat.gcd (4 * t + 2) T := Nat.dvd_gcd h2k h2T
      omega
    · have hcond : ¬ ((k + 1) % 4 = 3) := by omega
      rw [if_neg hcond]
      have hne2 : Nat.gcd k T ≠ 2 := by
        intro hg2
        have h2k : 2 ∣ k := by
          have h := Nat.gcd_dvd_left k T
          rwa [hg2] at h
        omega
      rcases hg12 with h | h
      · exact h
      · exact absurd h hne2
  have hgcd : ∀ n : ℕ, Int.gcd (1 - (n : ℤ))
      ((∑ j ∈ Finset.range (n + 1), P1017340470293687370.f3 j : ℕ) : ℤ) =
      if n % 4 = 3 then 2 else 1 := by
    intro n
    cases n with
    | zero => simp [hf3, Int.gcd]
    | succ k =>
      have hT2' : 2 * (∑ j ∈ Finset.range (k + 1 + 1), P1017340470293687370.f3 j) =
          (k + 1) * (k + 2) := hsum3two (k + 1)
      exact hgcd_aux k _ hT2'
  have ha_closed : ∀ n, P1017340470293687370.a n =
      n + 1 + 3 * (n / 4) + (if n % 4 = 3 then 2 else 1) := by
    intro n
    simp only [P1017340470293687370.a, SequenceMachineLib.memo_apply, hsum1, hgcd]
  have hseed0 : P18184211925873026198.a 0 = 2 := by
    simpa [P18184211925873026198.a] using
      SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 0 < ([2, 3, 4, 6, 9] : List ℤ).length by norm_num)
  have hseed1 : P18184211925873026198.a 1 = 3 := by
    simpa [P18184211925873026198.a] using
      SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 1 < ([2, 3, 4, 6, 9] : List ℤ).length by norm_num)
  have hseed2 : P18184211925873026198.a 2 = 4 := by
    simpa [P18184211925873026198.a] using
      SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 2 < ([2, 3, 4, 6, 9] : List ℤ).length by norm_num)
  have hseed3 : P18184211925873026198.a 3 = 6 := by
    simpa [P18184211925873026198.a] using
      SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 3 < ([2, 3, 4, 6, 9] : List ℤ).length by norm_num)
  have hseed4 : P18184211925873026198.a 4 = 9 := by
    simpa [P18184211925873026198.a] using
      SequenceMachineLib.rec_of_lt ([2, 3, 4, 6, 9] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 4 < ([2, 3, 4, 6, 9] : List ℤ).length by norm_num)
  have hBrec : ∀ n, 5 ≤ n → P18184211925873026198.a n =
      P18184211925873026198.a (n - 1) + P18184211925873026198.a (n - 4) -
        P18184211925873026198.a (n - 5) := by
    intro n hn
    have hrec := SequenceMachineLib.rec_of_le ([2, 3, 4, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show ([2, 3, 4, 6, 9] : List ℤ).length ≤ n by simpa using hn)
    unfold P18184211925873026198.a
    rw [hrec]
    dsimp only
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have hB : ∀ n, P18184211925873026198.a n =
      (n : ℤ) + 1 + 3 * (((n / 4 : ℕ)) : ℤ) +
        (if n % 4 = 3 then 2 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hseed0, hseed1, hseed2, hseed3, hseed4]
      · have hn5 : 5 ≤ n := by omega
        rw [hBrec n hn5, IH (n - 1) (by omega), IH (n - 4) (by omega),
          IH (n - 5) (by omega)]
        have hd1 : (((n / 4 : ℕ)) : ℤ) = (((n - 4) / 4 : ℕ) : ℤ) + 1 := by
          exact_mod_cast (show n / 4 = (n - 4) / 4 + 1 by omega)
        have hd2 : ((((n - 1) / 4 : ℕ)) : ℤ) = (((n - 5) / 4 : ℕ) : ℤ) + 1 := by
          exact_mod_cast (show (n - 1) / 4 = (n - 5) / 4 + 1 by omega)
        have hc1 : (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        have hc4 : (((n - 4 : ℕ)) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub (by omega : 4 ≤ n)]
          simp
        have hc5 : (((n - 5 : ℕ)) : ℤ) = (n : ℤ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ n)]
          simp
        by_cases h1 : n % 4 = 3 <;> by_cases h2 : (n - 1) % 4 = 3 <;>
          simp [h1, h2,
            show ((n - 4) % 4 = 3) ↔ (n % 4 = 3) by omega,
            show ((n - 5) % 4 = 3) ↔ ((n - 1) % 4 = 3) by omega,
            hd1, hd2, hc1, hc4, hc5] <;> ring
  by_cases h : n % 4 = 3 <;>
    simp [h, ha_closed n, hB n, A047300] <;> push_cast <;> ring
