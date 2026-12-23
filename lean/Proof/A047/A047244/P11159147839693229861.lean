import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3` -/
theorem A047244.P11159147839693229861.correct : A047244.P11159147839693229861.Spec := by
  show ∀ n, (P11159147839693229861.a n : ℤ) = A047244 (n + 1)
  have hf0 : P11159147839693229861.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P11159147839693229861.f1] using h
  have hf1 : P11159147839693229861.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P11159147839693229861.f1] using h
  have hf2 : P11159147839693229861.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P11159147839693229861.f1] using h
  have hf3 : P11159147839693229861.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P11159147839693229861.f1] using h
  have hfstep : ∀ n, 4 ≤ n →
      P11159147839693229861.f1 n =
        SequenceMachineLib.digitalRoot (P11159147839693229861.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([0, 2, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 2, 1, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P11159147839693229861.f1, hlt] using h
  have hf : ∀ n, P11159147839693229861.f1 n =
      if n = 0 then 0 else if n % 3 = 0 then 3 else if n % 3 = 1 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hfstep n hn, ih (n - 3) (by omega)]
          have hne1 : n - 3 ≠ 0 := by omega
          have hne2 : n ≠ 0 := by omega
          have hmod : (n - 3) % 3 = n % 3 := by omega
          rw [if_neg hne1, if_neg hne2, hmod]
          split_ifs <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
  have hblock : ∀ m, P11159147839693229861.f1 (m + 1) + P11159147839693229861.f1 (m + 2) +
      P11159147839693229861.f1 (m + 3) = 6 := by
    intro m
    have ne1 : m + 1 ≠ 0 := by omega
    have ne2 : m + 2 ≠ 0 := by omega
    have ne3 : m + 3 ≠ 0 := by omega
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with h | h | h
    · have e1 : (m + 1) % 3 = 1 := by omega
      have e2 : (m + 2) % 3 = 2 := by omega
      have e3 : (m + 3) % 3 = 0 := by omega
      have v1 : P11159147839693229861.f1 (m + 1) = 2 := by
        rw [hf (m + 1)]; simp [ne1, e1]
      have v2 : P11159147839693229861.f1 (m + 2) = 1 := by
        rw [hf (m + 2)]; simp [ne2, e2]
      have v3 : P11159147839693229861.f1 (m + 3) = 3 := by
        rw [hf (m + 3)]; simp [ne3, e3]
      omega
    · have e1 : (m + 1) % 3 = 2 := by omega
      have e2 : (m + 2) % 3 = 0 := by omega
      have e3 : (m + 3) % 3 = 1 := by omega
      have v1 : P11159147839693229861.f1 (m + 1) = 1 := by
        rw [hf (m + 1)]; simp [ne1, e1]
      have v2 : P11159147839693229861.f1 (m + 2) = 3 := by
        rw [hf (m + 2)]; simp [ne2, e2]
      have v3 : P11159147839693229861.f1 (m + 3) = 2 := by
        rw [hf (m + 3)]; simp [ne3, e3]
      omega
    · have e1 : (m + 1) % 3 = 0 := by omega
      have e2 : (m + 2) % 3 = 1 := by omega
      have e3 : (m + 3) % 3 = 2 := by omega
      have v1 : P11159147839693229861.f1 (m + 1) = 3 := by
        rw [hf (m + 1)]; simp [ne1, e1]
      have v2 : P11159147839693229861.f1 (m + 2) = 2 := by
        rw [hf (m + 2)]; simp [ne2, e2]
      have v3 : P11159147839693229861.f1 (m + 3) = 1 := by
        rw [hf (m + 3)]; simp [ne3, e3]
      omega
  have ha : ∀ n, P11159147839693229861.a n =
      ∑ j ∈ Finset.range (n + 1), P11159147839693229861.f1 j := by
    intro n
    simp [P11159147839693229861.a]
  have hsumstep : ∀ m, P11159147839693229861.a (m + 3) = P11159147839693229861.a m + 6 := by
    intro m
    have hb := hblock m
    simp only [ha, Finset.sum_range_succ]
    omega
  have ha0 : P11159147839693229861.a 0 = 0 := by
    norm_num [ha, Finset.sum_range_succ, hf0]
  have ha1 : P11159147839693229861.a 1 = 2 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P11159147839693229861.a 2 = 3 := by
    norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2]
  have hbs0 : P6841592920032044211.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P6841592920032044211.a] using h
  have hbs1 : P6841592920032044211.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P6841592920032044211.a] using h
  have hbs2 : P6841592920032044211.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P6841592920032044211.a] using h
  have hbs3 : P6841592920032044211.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P6841592920032044211.a] using h
  have hbrec : ∀ n, 4 ≤ n → P6841592920032044211.a n =
      P6841592920032044211.a (n - 1) + P6841592920032044211.a (n - 3) -
        P6841592920032044211.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 3, 6] : List ℤ).length ≤ n := by simpa using hn
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simpa [P6841592920032044211.a, hlt1, hlt3, hlt4] using h
  have hb3step : ∀ m, P6841592920032044211.a (m + 3) = P6841592920032044211.a m + 6 := by
    intro m
    induction m with
    | zero => norm_num [hbs0, hbs3]
    | succ m ih =>
        have hrec := hbrec (m + 4) (by omega)
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        rw [e1, e2, e3] at hrec
        show P6841592920032044211.a (m + 4) = P6841592920032044211.a (m + 1) + 6
        omega
  have hmain : ∀ n, (P11159147839693229861.a n : ℤ) = P6841592920032044211.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 3 ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          have ih_m := ih m (by omega)
          have ha3 := hsumstep m
          have hb3m := hb3step m
          have hcast : (P11159147839693229861.a (m + 3) : ℤ) =
              (P11159147839693229861.a m : ℤ) + 6 := by
            exact_mod_cast ha3
          rw [hb3m, hcast, ih_m]
        · have hn3 : n < 3 := by omega
          interval_cases n
          · norm_num [ha0, hbs0]
          · norm_num [ha1, hbs1]
          · norm_num [ha2, hbs2]
  intro n
  have hR : A047244 (n + 1) = P6841592920032044211.a n := by
    simp [A047244]
  rw [hR]
  exact hmain n
