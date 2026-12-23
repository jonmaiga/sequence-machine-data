import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(∑[gcd(n+2, n-1)²]+n-1)/2` -/
theorem A047320.P9224232428643846266.correct : A047320.P9224232428643846266.Spec := by
  intro n
  have hf : ∀ k : ℕ, P9224232428643846266.f1 k = if k % 3 = 1 then 9 else 1 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [P9224232428643846266.f1, SequenceMachineLib.memo_apply]
      decide
    · have hk1 : 1 ≤ k := by omega
      have hA : ((k : ℤ) + 2).natAbs = k + 2 := by
        have hcast : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hcast]
        simp only [Int.natAbs_natCast]
      have hB : ((k : ℤ) - 1).natAbs = k - 1 := by
        have hcast : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hk1]
          simp
        rw [hcast]
        simp only [Int.natAbs_natCast]
      have hgcd : P9224232428643846266.f1 k = (Nat.gcd (k + 2) (k - 1)) ^ 2 := by
        simp only [P9224232428643846266.f1, SequenceMachineLib.memo_apply]
        unfold Int.gcd
        rw [hA, hB]
      have hdvd3 : Nat.gcd (k + 2) (k - 1) ∣ 3 := by
        have hleft_int : ((Nat.gcd (k + 2) (k - 1) : ℕ) : ℤ) ∣ ((k + 2 : ℕ) : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_left (k + 2) (k - 1)
        have hright_int : ((Nat.gcd (k + 2) (k - 1) : ℕ) : ℤ) ∣ ((k - 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right (k + 2) (k - 1)
        have hsub_int := dvd_sub hleft_int hright_int
        have heq_int : (((k + 2 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)) = 3 := by
          have hk1' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
            rw [Nat.cast_sub hk1]
            simp
          rw [hk1']
          push_cast
          ring
        rw [heq_int] at hsub_int
        exact_mod_cast hsub_int
      by_cases hk3 : k % 3 = 1
      · rw [if_pos hk3, hgcd]
        have h3a : 3 ∣ k + 2 := by omega
        have h3b : 3 ∣ k - 1 := by omega
        have h3g : 3 ∣ Nat.gcd (k + 2) (k - 1) := Nat.dvd_gcd h3a h3b
        have hg3 : Nat.gcd (k + 2) (k - 1) = 3 := dvd_antisymm hdvd3 h3g
        rw [hg3]
        norm_num
      · rw [if_neg hk3, hgcd]
        have hg_le : Nat.gcd (k + 2) (k - 1) ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
        have hcases : Nat.gcd (k + 2) (k - 1) = 0 ∨ Nat.gcd (k + 2) (k - 1) = 1 ∨ Nat.gcd (k + 2) (k - 1) = 2 ∨ Nat.gcd (k + 2) (k - 1) = 3 := by omega
        rcases hcases with h | h | h | h
        · exfalso
          have hd := Nat.gcd_dvd_left (k + 2) (k - 1)
          rw [h] at hd
          simp at hd
        · rw [h]
          norm_num
        · exfalso
          rw [h] at hdvd3
          norm_num at hdvd3
        · exfalso
          have hd := Nat.gcd_dvd_right (k + 2) (k - 1)
          rw [h] at hd
          have hmod : k % 3 = 1 := by omega
          exact hk3 hmod
  have hf0 : P9224232428643846266.f1 0 = 1 := by
    rw [hf 0]
    decide
  have hf1v : P9224232428643846266.f1 1 = 9 := by
    rw [hf 1]
    decide
  have hf2 : P9224232428643846266.f1 2 = 1 := by
    rw [hf 2]
    decide
  have hf3 : P9224232428643846266.f1 3 = 1 := by
    rw [hf 3]
    decide
  have ha_eq : ∀ k : ℕ, P9224232428643846266.a k = (((∑ j ∈ Finset.range (k + 1), P9224232428643846266.f1 j : ℕ) : ℚ) + (k : ℚ) - 1) / 2 := by
    intro k
    simp only [P9224232428643846266.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hb0 : A047320.P2280778315708017815.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([0, 5, 6, 7] : List ℤ)) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047320.P2280778315708017815.a] using h
  have hb1 : A047320.P2280778315708017815.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([0, 5, 6, 7] : List ℤ)) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047320.P2280778315708017815.a] using h
  have hb2 : A047320.P2280778315708017815.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([0, 5, 6, 7] : List ℤ)) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047320.P2280778315708017815.a] using h
  have hb3 : A047320.P2280778315708017815.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([0, 5, 6, 7] : List ℤ)) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047320.P2280778315708017815.a] using h
  have ha0 : P9224232428643846266.a 0 = 0 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hf0]
  have ha1 : P9224232428643846266.a 1 = 5 := by
    rw [ha_eq 1]
    norm_num [Finset.sum_range_succ, hf0, hf1v]
  have ha2 : P9224232428643846266.a 2 = 6 := by
    rw [ha_eq 2]
    norm_num [Finset.sum_range_succ, hf0, hf1v, hf2]
  have ha3 : P9224232428643846266.a 3 = 7 := by
    rw [ha_eq 3]
    norm_num [Finset.sum_range_succ, hf0, hf1v, hf2, hf3]
  have hb_rec : ∀ m : ℕ, 4 ≤ m → A047320.P2280778315708017815.a m = A047320.P2280778315708017815.a (m - 1) + A047320.P2280778315708017815.a (m - 3) - A047320.P2280778315708017815.a (m - 4) := by
    intro m hm
    have hlen : ([0, 5, 6, 7] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le (seeds := ([0, 5, 6, 7] : List ℤ)) (step := fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) hlen
    have h1 : m - 1 < m := by omega
    have h2 : m - 3 < m := by omega
    have h3 : m - 4 < m := by omega
    simpa [A047320.P2280778315708017815.a, h1, h2, h3] using h
  have key : ∀ N : ℕ, ∀ k : ℕ, k ≤ N → P9224232428643846266.a k = (A047320.P2280778315708017815.a k : ℚ) := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [ha0, hb0]
      norm_num
    | succ N ih =>
      intro k hk
      by_cases hkN : k ≤ N
      · exact ih k hkN
      · have hkeq : k = N + 1 := by omega
        subst hkeq
        by_cases hlt : N + 1 < 4
        · have hcasesN : N = 0 ∨ N = 1 ∨ N = 2 := by omega
          rcases hcasesN with rfl | rfl | rfl
          · norm_num [ha1, hb1]
          · norm_num [ha2, hb2]
          · norm_num [ha3, hb3]
        · have hm : 4 ≤ N + 1 := by omega
          have hb := hb_rec (N + 1) hm
          have ih1 := ih N (by omega)
          have ih3 := ih (N - 2) (by omega)
          have ih4 := ih (N - 3) (by omega)
          have hfper : P9224232428643846266.f1 (N + 1) = P9224232428643846266.f1 (N + 1 - 3) := by
            rw [hf (N + 1), hf (N + 1 - 3)]
            have hmod : (N + 1) % 3 = (N + 1 - 3) % 3 := by omega
            rw [hmod]
          have hS1 : (((∑ j ∈ Finset.range (N + 1 + 1), P9224232428643846266.f1 j : ℕ) : ℚ)) = (((∑ j ∈ Finset.range (N + 1), P9224232428643846266.f1 j : ℕ) : ℚ)) + (P9224232428643846266.f1 (N + 1) : ℚ) := by
            have hnat := Finset.sum_range_succ (fun j => P9224232428643846266.f1 j) (N + 1)
            exact_mod_cast hnat
          have hS3 : (((∑ j ∈ Finset.range ((N + 1 - 3) + 1), P9224232428643846266.f1 j : ℕ) : ℚ)) = (((∑ j ∈ Finset.range ((N + 1 - 4) + 1), P9224232428643846266.f1 j : ℕ) : ℚ)) + (P9224232428643846266.f1 (N + 1 - 3) : ℚ) := by
            have hnat := Finset.sum_range_succ (fun j => P9224232428643846266.f1 j) (N + 1 - 3)
            have he : (N + 1 - 4) + 1 = N + 1 - 3 := by omega
            rw [he]
            exact_mod_cast hnat
          have hc1 : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by
            push_cast
            ring
          have hc3 : ((N + 1 - 3 : ℕ) : ℚ) = (N : ℚ) - 2 := by
            rw [Nat.cast_sub (by omega : 3 ≤ N + 1)]
            push_cast
            ring
          have hc4 : ((N + 1 - 4 : ℕ) : ℚ) = (N : ℚ) - 3 := by
            rw [Nat.cast_sub (by omega : 4 ≤ N + 1)]
            push_cast
            ring
          have hL : P9224232428643846266.a (N + 1) = P9224232428643846266.a N + P9224232428643846266.a (N + 1 - 3) - P9224232428643846266.a (N + 1 - 4) := by
            simp only [ha_eq]
            rw [hS1, hS3, hfper, hc1, hc3, hc4]
            ring
          rw [hL, hb]
          have e1 : N + 1 - 1 = N := by omega
          have e3 : N + 1 - 3 = N - 2 := by omega
          have e4 : N + 1 - 4 = N - 3 := by omega
          rw [e1, e3, e4]
          push_cast
          rw [ih1, ih3, ih4]
  have hkey := key n n le_rfl
  simp only [A047320, Nat.add_sub_cancel]
  exact hkey
