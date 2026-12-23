import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=1, a(4)=3` -/
theorem A047366.P9815242596985715766.correct : A047366.P9815242596985715766.Spec := by
  intro n
  have hlen_f : ([1, 2, 1, 1, 3] : List ℕ).length = 5 := rfl
  have hlen_b : ([1, 3, 4, 5, 8] : List ℤ).length = 5 := rfl
  have hf_base0 : P9815242596985715766.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by omega)
    simpa [P9815242596985715766.f1] using h
  have hf_base1 : P9815242596985715766.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by omega)
    simpa [P9815242596985715766.f1] using h
  have hf_base2 : P9815242596985715766.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by omega)
    simpa [P9815242596985715766.f1] using h
  have hf_base3 : P9815242596985715766.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by omega)
    simpa [P9815242596985715766.f1] using h
  have hf_base4 : P9815242596985715766.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by omega)
    simpa [P9815242596985715766.f1] using h
  have hb_base0 : A047366.P18253139428526097178.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by omega)
    simpa [A047366.P18253139428526097178.a] using h
  have hb_base1 : A047366.P18253139428526097178.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by omega)
    simpa [A047366.P18253139428526097178.a] using h
  have hb_base2 : A047366.P18253139428526097178.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by omega)
    simpa [A047366.P18253139428526097178.a] using h
  have hb_base3 : A047366.P18253139428526097178.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by omega)
    simpa [A047366.P18253139428526097178.a] using h
  have hb_base4 : A047366.P18253139428526097178.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by omega)
    simpa [A047366.P18253139428526097178.a] using h
  have hf_step : ∀ n, 5 ≤ n → P9815242596985715766.f1 n =
      P9815242596985715766.f1 (n - 4) ^ P9815242596985715766.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := n) (by omega)
    simpa [P9815242596985715766.f1, show n - 4 < n by omega,
      show n - 2 < n by omega] using h
  have hb_step : ∀ n, 5 ≤ n → A047366.P18253139428526097178.a n =
      A047366.P18253139428526097178.a (n - 1) +
      A047366.P18253139428526097178.a (n - 4) -
      A047366.P18253139428526097178.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by omega)
    simpa [A047366.P18253139428526097178.a, show n - 1 < n by omega,
      show n - 4 < n by omega, show n - 5 < n by omega] using h
  have hf_formula_aux : ∀ N n, n < N → P9815242596985715766.f1 n =
      if n = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 0 then 3 else 1 := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ihN =>
      intro n hn
      by_cases hlt : n < 5
      · interval_cases n <;> norm_num [hf_base0, hf_base1, hf_base2, hf_base3, hf_base4]
      · have hn5 : 5 ≤ n := by omega
        have ih4 := ihN (n - 4) (by omega)
        have ih2 := ihN (n - 2) (by omega)
        rw [hf_step n hn5, ih4, ih2]
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
          have hlt4 : n % 4 < 4 := Nat.mod_lt n (by norm_num)
          omega
        rcases hmod with hm | hm | hm | hm
        · have h4mod : (n - 4) % 4 = 0 := by omega
          have h2mod : (n - 2) % 4 = 2 := by omega
          simp [show n ≠ 0 by omega, show n - 4 ≠ 0 by omega,
            show n - 2 ≠ 0 by omega, hm, h4mod, h2mod]
        · have h4mod : (n - 4) % 4 = 1 := by omega
          have h2mod : (n - 2) % 4 = 3 := by omega
          simp [show n ≠ 0 by omega, show n - 4 ≠ 0 by omega,
            show n - 2 ≠ 0 by omega, hm, h4mod, h2mod]
        · have h4mod : (n - 4) % 4 = 2 := by omega
          have h2mod : (n - 2) % 4 = 0 := by omega
          simp [show n ≠ 0 by omega, show n - 4 ≠ 0 by omega,
            show n - 2 ≠ 0 by omega, hm, h4mod, h2mod]
        · have h4mod : (n - 4) % 4 = 3 := by omega
          have h2mod : (n - 2) % 4 = 1 := by omega
          simp [show n ≠ 0 by omega, show n - 4 ≠ 0 by omega,
            show n - 2 ≠ 0 by omega, hm, h4mod, h2mod]
  have hf_formula : ∀ n, P9815242596985715766.f1 n =
      if n = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 0 then 3 else 1 := by
    intro n
    exact hf_formula_aux (n + 1) n (by omega)
  have hf_period : ∀ n, 5 ≤ n → P9815242596985715766.f1 n =
      P9815242596985715766.f1 (n - 4) := by
    intro n hn
    rw [hf_formula n, hf_formula (n - 4)]
    have hm : (n - 4) % 4 = n % 4 := by omega
    simp [show n ≠ 0 by omega, show n - 4 ≠ 0 by omega, hm]
  have ha_succ : ∀ k, P9815242596985715766.a (k + 1) =
      P9815242596985715766.a k + P9815242596985715766.f1 (k + 1) := by
    intro k
    simp only [P9815242596985715766.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_eq : ∀ k, 1 ≤ k → P9815242596985715766.a k =
      P9815242596985715766.a (k - 1) + P9815242596985715766.f1 k := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show k' + 1 - 1 = k' by omega]
    exact ha_succ k'
  have ha_eq_int : ∀ k, 1 ≤ k → (P9815242596985715766.a k : ℤ) =
      (P9815242596985715766.a (k - 1) : ℤ) + (P9815242596985715766.f1 k : ℤ) := by
    intro k hk
    exact_mod_cast ha_eq k hk
  have hmain_aux : ∀ N n, n < N → (P9815242596985715766.a n : ℤ) =
      A047366.P18253139428526097178.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ihN =>
      intro n hn
      by_cases hlt : n < 5
      · interval_cases n <;> norm_num [P9815242596985715766.a,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          hf_base0, hf_base1, hf_base2, hf_base3, hf_base4,
          hb_base0, hb_base1, hb_base2, hb_base3, hb_base4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ihN (n - 1) (by omega)
        have ih4 := ihN (n - 4) (by omega)
        have ih5 := ihN (n - 5) (by omega)
        rw [hb_step n hn5, ← ih1, ← ih4, ← ih5, ha_eq_int n (by omega),
          ha_eq_int (n - 4) (by omega), show n - 4 - 1 = n - 5 by omega,
          hf_period n hn5]
        ring
  simpa [A047366] using hmain_aux (n + 1) n (by omega)
