import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(2, or(1, n))]+n` -/
theorem A047386.P2631913479167493417.correct : A047386.P2631913479167493417.Spec := by
  classical
  have hf1def : ∀ j, P2631913479167493417.f1 j = Nat.lcm 2 (Nat.lor 1 j) := by
    intro j
    simp [P2631913479167493417.f1]
  have hlor_mod : ∀ j, (Nat.lor 1 j) % 2 = 1 := by
    intro j
    have hbit : Nat.testBit (Nat.lor 1 j) 0 = true := by
      show Nat.testBit (1 ||| j) 0 = true
      rw [Nat.testBit_lor]
      have h10 : Nat.testBit 1 0 = true := by decide
      simp [h10]
    have hmod : Nat.testBit (Nat.lor 1 j) 0 =
        Nat.testBit ((Nat.lor 1 j) % 2) 0 := by
      have h := Nat.testBit_mod_two_pow (Nat.lor 1 j) 1 0
      simpa using h.symm
    rcases (show (Nat.lor 1 j) % 2 = 0 ∨ (Nat.lor 1 j) % 2 = 1 by omega) with h | h
    · exfalso
      rw [h] at hmod
      rw [hbit] at hmod
      have h0 : Nat.testBit 0 0 = false := by decide
      rw [h0] at hmod
      simp at hmod
    · exact h
  have hf_eq : ∀ j, P2631913479167493417.f1 j = 2 * Nat.lor 1 j := by
    intro j
    rw [hf1def]
    set y := Nat.lor 1 j with hydef
    have hy2 : y % 2 = 1 := hlor_mod j
    have hypos : 0 < y := by omega
    obtain ⟨t, ht⟩ := Nat.dvd_lcm_right 2 y
    obtain ⟨s, hs⟩ := Nat.lcm_dvd (dvd_mul_right 2 y) (dvd_mul_left y 2)
    have hts_eq : y * (t * s) = y * 2 := by
      calc y * (t * s) = (y * t) * s := by ring
        _ = Nat.lcm 2 y * s := by rw [← ht]
        _ = 2 * y := hs.symm
        _ = y * 2 := by ring
    have hts : t * s = 2 := mul_left_cancel₀ (ne_of_gt hypos) hts_eq
    have htpos : t ≠ 0 := by
      rintro rfl
      simp at hts
    have ht_le : t ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨s, hts.symm⟩
    have ht1 : 1 ≤ t := by omega
    rcases (show t = 1 ∨ t = 2 by omega) with htcase | htcase
    · exfalso
      have hldvd : 2 ∣ y := by
        have h := Nat.dvd_lcm_left 2 y
        rw [ht, htcase] at h
        simpa using h
      obtain ⟨u, hu⟩ := hldvd
      omega
    · rw [ht, htcase]
      ring
  have hf_mod : ∀ j, P2631913479167493417.f1 j % 4 = 2 := by
    intro j
    rw [hf_eq]
    have hy2 := hlor_mod j
    obtain ⟨k, hk⟩ : ∃ k, Nat.lor 1 j = 2 * k + 1 :=
      ⟨(Nat.lor 1 j) / 2, by omega⟩
    rw [hk]
    omega
  have hlor_of_odd : ∀ {j : ℕ}, j % 2 = 1 → Nat.lor 1 j = j := by
    intro j hj
    have hjbit : Nat.testBit j 0 = true := by
      have hmod : Nat.testBit j 0 = Nat.testBit (j % 2) 0 := by
        have h := Nat.testBit_mod_two_pow j 1 0
        simpa using h.symm
      rw [hmod, hj]
      decide
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ||| j) i = Nat.testBit j i
    rw [Nat.testBit_lor]
    by_cases hi : i = 0
    · subst hi
      have h10 : Nat.testBit 1 0 = true := by decide
      simp [h10, hjbit]
    · have h1i : Nat.testBit 1 i = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (by omega)
        simpa using hh
      simp [h1i]
  have hp : ∀ x : ℕ, (∀ j, P2631913479167493417.f1 j ≠ x) ↔
      x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 3 := by
    intro x
    constructor
    · intro h
      have hxne : x % 4 ≠ 2 := by
        intro hx2
        obtain ⟨k, hk⟩ : ∃ k, x = 4 * k + 2 := ⟨x / 4, by omega⟩
        have hjmod : (2 * k + 1) % 2 = 1 := by omega
        have hfj : P2631913479167493417.f1 (2 * k + 1) = x := by
          rw [hf_eq (2 * k + 1), hlor_of_odd hjmod, hk]
          ring
        exact h (2 * k + 1) hfj
      omega
    · intro hx j hj
      have h2 := hf_mod j
      rw [hj] at h2
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) m =
      3 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P2631913479167493417.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 2 := by
          have hnot : ¬ (m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 3) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        omega
  have hinf : {x : ℕ | ∀ j, P2631913479167493417.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    refine Or.inl ?_
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n =
      4 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 3) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n)] at hc
    have hmem4 := (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) 4
    have h2 := Nat.div_add_mod n 3
    have hnr3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hnr3 with hnr | hnr | hnr
    · have hif : (if n % 3 = 0 then (0 : ℕ) else if n % 3 = 1 then 1 else 3) = 0 := by
        simp [hnr]
      rw [hif]
      rcases hmem4 with hm | hm | hm
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 0 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 1 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 2 := by
          simp [hm]
        omega
    · have hif : (if n % 3 = 0 then (0 : ℕ) else if n % 3 = 1 then 1 else 3) = 1 := by
        simp [hnr]
      rw [hif]
      rcases hmem4 with hm | hm | hm
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 0 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 1 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 2 := by
          simp [hm]
        omega
    · have hif : (if n % 3 = 0 then (0 : ℕ) else if n % 3 = 1 then 1 else 3) = 3 := by
        simp [hnr]
      rw [hif]
      rcases hmem4 with hm | hm | hm
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 0 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 1 := by
          simp [hm]
        omega
      · have hmin : min ((Nat.nth (fun x => ∀ j, P2631913479167493417.f1 j ≠ x) n) % 4) 2 = 2 := by
          simp [hm]
        omega
  have ha_expr : ∀ n : ℕ, P2631913479167493417.a n =
      4 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 3) + n := by
    intro n
    simp only [P2631913479167493417.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hc0n : ∀ k : ℕ, P2631913479167493417.a (3 * k) = 7 * k := by
    intro k
    have e1 : (3 * k) / 3 = k := by omega
    have ei : (if (3 * k) % 3 = 0 then 0 else if (3 * k) % 3 = 1 then 1 else 3) = (0 : ℕ) := by
      simp [show (3 * k) % 3 = 0 by omega]
    rw [ha_expr (3 * k), e1, ei]
    ring
  have hc1n : ∀ k : ℕ, P2631913479167493417.a (3 * k + 1) = 7 * k + 2 := by
    intro k
    have e1 : (3 * k + 1) / 3 = k := by omega
    have ei : (if (3 * k + 1) % 3 = 0 then 0 else if (3 * k + 1) % 3 = 1 then 1 else 3) = (1 : ℕ) := by
      simp [show (3 * k + 1) % 3 = 1 by omega]
    rw [ha_expr (3 * k + 1), e1, ei]
    ring
  have hc2n : ∀ k : ℕ, P2631913479167493417.a (3 * k + 2) = 7 * k + 5 := by
    intro k
    have e1 : (3 * k + 2) / 3 = k := by omega
    have ei : (if (3 * k + 2) % 3 = 0 then 0 else if (3 * k + 2) % 3 = 1 then 1 else 3) = (3 : ℕ) := by
      simp [show (3 * k + 2) % 3 = 2 by omega]
    rw [ha_expr (3 * k + 2), e1, ei]
    ring
  have hc0 : ∀ k : ℕ, (P2631913479167493417.a (3 * k) : ℤ) = 7 * (k : ℤ) := by
    intro k
    exact_mod_cast hc0n k
  have hc1 : ∀ k : ℕ, (P2631913479167493417.a (3 * k + 1) : ℤ) = 7 * (k : ℤ) + 2 := by
    intro k
    exact_mod_cast hc1n k
  have hc2 : ∀ k : ℕ, (P2631913479167493417.a (3 * k + 2) : ℤ) = 7 * (k : ℤ) + 5 := by
    intro k
    exact_mod_cast hc2n k
  have hB0 : P2577178386288031813.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [P2577178386288031813.a] using h
  have hB1 : P2577178386288031813.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [P2577178386288031813.a] using h
  have hB2 : P2577178386288031813.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [P2577178386288031813.a] using h
  have hB3 : P2577178386288031813.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [P2577178386288031813.a] using h
  have hBstep : ∀ n : ℕ, 4 ≤ n →
      P2577178386288031813.a n =
        P2577178386288031813.a (n - 1) + P2577178386288031813.a (n - 3) -
          P2577178386288031813.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 5, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    show SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
      SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
      SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have key : ∀ n : ℕ, (P2631913479167493417.a n : ℤ) = P2577178386288031813.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simpa [hB0] using hc0 0
      · simpa [hB1] using hc1 0
      · simpa [hB2] using hc2 0
      · simpa [hB3] using hc0 1
    · have hn4' : 4 ≤ n := by omega
      have hex : ∃ k : ℕ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by
        refine ⟨n / 3, ?_⟩
        omega
      rcases hex with ⟨k, rfl | rfl | rfl⟩
      · have hstep := hBstep (3 * k) (by omega)
        rw [hstep, ← ih (3 * k - 1) (by omega), ← ih (3 * k - 3) (by omega),
          ← ih (3 * k - 4) (by omega)]
        have e1 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
        have e2 : 3 * k - 3 = 3 * (k - 1) := by omega
        have e3 : 3 * k - 4 = 3 * (k - 2) + 2 := by omega
        rw [e1, e2, e3, hc0 k, hc2 (k - 1), hc0 (k - 1), hc2 (k - 2)]
        omega
      · have hstep := hBstep (3 * k + 1) (by omega)
        rw [hstep, ← ih (3 * k + 1 - 1) (by omega), ← ih (3 * k + 1 - 3) (by omega),
          ← ih (3 * k + 1 - 4) (by omega)]
        have e1 : 3 * k + 1 - 1 = 3 * k := by omega
        have e2 : 3 * k + 1 - 3 = 3 * (k - 1) + 1 := by omega
        have e3 : 3 * k + 1 - 4 = 3 * (k - 1) := by omega
        rw [e1, e2, e3, hc1 k, hc0 k, hc1 (k - 1), hc0 (k - 1)]
        omega
      · have hstep := hBstep (3 * k + 2) (by omega)
        rw [hstep, ← ih (3 * k + 2 - 1) (by omega), ← ih (3 * k + 2 - 3) (by omega),
          ← ih (3 * k + 2 - 4) (by omega)]
        have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        have e2 : 3 * k + 2 - 3 = 3 * (k - 1) + 2 := by omega
        have e3 : 3 * k + 2 - 4 = 3 * (k - 1) + 1 := by omega
        rw [e1, e2, e3, hc2 k, hc1 k, hc2 (k - 1), hc1 (k - 1)]
        omega
  intro n
  have hA : A047386 (n + 1) = P2577178386288031813.a n := by
    simp [A047386]
  rw [hA]
  exact key n
