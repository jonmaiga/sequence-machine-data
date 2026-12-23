import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047375(n+1)-2]` -/
theorem A047291.P11923954499478757373.correct : A047291.P11923954499478757373.Spec := by
  classical
  set B : ℕ → ℤ := P10386418737795824372.a with hBdef
  set C : ℕ → ℤ := A047375.P15012479228159849092.a with hCdef
  set g : ℕ → ℕ := fun n => (B n).toNat with hgdef
  have hB0 : B 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [hBdef, P10386418737795824372.a] using h
  have hB1 : B 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [hBdef, P10386418737795824372.a] using h
  have hB2 : B 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [hBdef, P10386418737795824372.a] using h
  have hB3 : B 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [hBdef, P10386418737795824372.a] using h
  have hB4 : B 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [hBdef, P10386418737795824372.a] using h
  have hC0 : C 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [hCdef, A047375.P15012479228159849092.a] using h
  have hC1 : C 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [hCdef, A047375.P15012479228159849092.a] using h
  have hC2 : C 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [hCdef, A047375.P15012479228159849092.a] using h
  have hC3 : C 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [hCdef, A047375.P15012479228159849092.a] using h
  have hBstep : ∀ n, 5 ≤ n → B n = B (n - 1) + B (n - 4) - B (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [hBdef, P10386418737795824372.a, h1, h4, h5] using h
  have hCstep : ∀ n, 4 ≤ n → C n = C (n - 1) + C (n - 3) - C (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [hCdef, A047375.P15012479228159849092.a, h1, h3, h4] using h
  have hBper : ∀ n, B (n + 4) = B n + 7 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · subst hn
        simp [hB4, hB0]
      · have hr := hBstep (n + 4) (by omega)
        have e1 : n + 4 - 1 = n + 3 := by omega
        have e4 : n + 4 - 4 = n := by omega
        have e5 : n + 4 - 5 = n - 1 := by omega
        rw [e1, e4, e5] at hr
        have hih := ih (n - 1) (by omega)
        have e6 : n - 1 + 4 = n + 3 := by omega
        rw [e6] at hih
        omega
  have hCper : ∀ n, C (n + 3) = C n + 7 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · subst hn
        simp [hC3, hC0]
      · have hr := hCstep (n + 3) (by omega)
        have e1 : n + 3 - 1 = n + 2 := by omega
        have e3 : n + 3 - 3 = n := by omega
        have e4 : n + 3 - 4 = n - 1 := by omega
        rw [e1, e3, e4] at hr
        have hih := ih (n - 1) (by omega)
        have e6 : n - 1 + 3 = n + 2 := by omega
        rw [e6] at hih
        omega
  have hBform : ∀ q r, r < 4 → B (4 * q + r) = B r + 7 * (q : ℤ) := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q ih =>
      rw [(show 4 * (q + 1) + r = (4 * q + r) + 4 from by ring), hBper (4 * q + r), ih]
      push_cast
      ring
  have hCform : ∀ q r, r < 3 → C (3 * q + r) = C r + 7 * (q : ℤ) := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q ih =>
      rw [(show 3 * (q + 1) + r = (3 * q + r) + 3 from by ring), hCper (3 * q + r), ih]
      push_cast
      ring
  have hBnn : ∀ n, 0 ≤ B n := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hb := hBform q r hr
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with rfl | rfl | rfl | rfl <;> rw [hb] <;> simp only [hB0, hB1, hB2, hB3] <;> omega
  have hBlt : ∀ n, B n < B (n + 1) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with rfl | rfl | rfl | rfl
    · have he : 4 * q + 0 + 1 = 4 * q + 1 := by ring
      rw [he, hBform q 0 (by norm_num), hBform q 1 (by norm_num), hB0, hB1]
      omega
    · have he : 4 * q + 1 + 1 = 4 * q + 2 := by ring
      rw [he, hBform q 1 (by norm_num), hBform q 2 (by norm_num), hB1, hB2]
      omega
    · have he : 4 * q + 2 + 1 = 4 * q + 3 := by ring
      rw [he, hBform q 2 (by norm_num), hBform q 3 (by norm_num), hB2, hB3]
      omega
    · have he : 4 * q + 3 + 1 = 4 * (q + 1) + 0 := by ring
      rw [he, hBform q 3 (by norm_num), hBform (q + 1) 0 (by norm_num), hB3, hB0]
      omega
  have hf1 : ∀ j, P11923954499478757373.f1 j = C j - 2 := by
    intro j
    have h : j + 1 - 1 = j := by omega
    simp [P11923954499478757373.f1, A047375, hCdef, h]
  have hchar : ∀ x : ℕ, (∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) ↔ (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 4 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hp
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        apply hp (3 * (x / 7) + 1)
        have hx : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 2 := by omega
        have hc := hCform (x / 7) 1 (by norm_num)
        rw [hf1, hc, hC1]
        omega
      · exfalso
        apply hp (3 * (x / 7) + 2)
        have hx : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 3 := by omega
        have hc := hCform (x / 7) 2 (by norm_num)
        rw [hf1, hc, hC2]
        omega
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso
        apply hp (3 * (x / 7 + 1) + 0)
        have hx : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 5 := by omega
        have hc := hCform (x / 7 + 1) 0 (by norm_num)
        rw [hf1, hc, hC0]
        omega
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hres j hj
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ j = 3 * q + r := ⟨j / 3, j % 3, by omega, by omega⟩
      have hc := hCform q r hr
      have hxint : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + ((x % 7 : ℕ) : ℤ) := by omega
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rw [hf1] at hj
      rcases hres with hres | hres | hres | hres <;> rcases hr3 with rfl | rfl | rfl <;> rw [hc] at hj <;> simp only [hC0, hC1, hC2] at hj <;> omega
  have hBchar : ∀ x : ℕ, (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 4 ∨ x % 7 = 6) ↔ ∃ n, B n = (x : ℤ) := by
    intro x
    constructor
    · intro hres
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 7 ∧ x = 7 * q + r := ⟨x / 7, x % 7, by omega, by omega⟩
      have hrA : r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 6 := by omega
      rcases hrA with rfl | rfl | rfl | rfl
      · refine ⟨4 * q + 0, ?_⟩
        rw [hBform q 0 (by norm_num), hB0]
        push_cast
        ring
      · refine ⟨4 * q + 1, ?_⟩
        rw [hBform q 1 (by norm_num), hB1]
        push_cast
        ring
      · refine ⟨4 * q + 2, ?_⟩
        rw [hBform q 2 (by norm_num), hB2]
        push_cast
        ring
      · refine ⟨4 * q + 3, ?_⟩
        rw [hBform q 3 (by norm_num), hB3]
        push_cast
        ring
    · rintro ⟨n, hn⟩
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hb := hBform q r hr
      rw [hb] at hn
      have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [hB0, hB1, hB2, hB3] at hn <;> omega
  have hgcast : ∀ n, ((g n : ℕ) : ℤ) = B n := by
    intro n
    have hnn := hBnn n
    simp only [hgdef]
    omega
  have hgmono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hlt := hBlt n
    have hc1 := hgcast n
    have hc2 := hgcast (n + 1)
    omega
  have hp_ex : ∀ x : ℕ, (∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) ↔ ∃ n, g n = x := by
    intro x
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := (hBchar x).mp ((hchar x).mp hp)
      refine ⟨n, ?_⟩
      have hnn := hBnn n
      simp only [hgdef]
      omega
    · rintro ⟨n, rfl⟩
      apply (hchar (g n)).mpr
      apply (hBchar (g n)).mpr
      exact ⟨n, (hgcast n).symm⟩
  have hpg : ∀ n j, P11923954499478757373.f1 j ≠ ((g n : ℕ) : ℤ) := by
    intro n
    exact (hp_ex (g n)).mpr ⟨n, rfl⟩
  have hcount : ∀ n, Nat.count (fun x : ℕ => ∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) (g n) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hset : Finset.filter (fun x : ℕ => ∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) (Finset.range (g n)) = Finset.image g (Finset.range n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hp⟩
        obtain ⟨k, hk⟩ := (hp_ex x).mp hp
        refine ⟨k, ?_, hk⟩
        have hlt : g k < g n := by
          rw [hk]
          exact hxlt
        exact (hgmono.lt_iff_lt).mp hlt
      · rintro ⟨k, hklt, hk⟩
        constructor
        · rw [← hk]
          exact hgmono hklt
        · rw [← hk]
          exact hpg k
    rw [hset, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hnth : ∀ n, Nat.nth (fun x : ℕ => ∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) n = g n := by
    intro n
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11923954499478757373.f1 j ≠ (x : ℤ)) (hpg n)
    rw [hcount n] at h
    exact h
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  have hna : P11923954499478757373.a n = g n := by
    simp only [P11923954499478757373.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  rw [hna]
  have hc := hgcast n
  simp only [A047291, hn1]
  exact hc
