import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[C(n, n%7)]` -/
theorem A047306.P6538872901881300762.correct : A047306.P6538872901881300762.Spec := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hstep : ∀ n k : ℕ, n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp
    | succ n ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        by_cases hk : k < n
        · have ih1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := ih k
          have ih2 : n.choose (k + 2) * (k + 2) = n.choose (k + 1) * (n - (k + 1)) := ih (k + 1)
          have hsub : n - k = (n - (k + 1)) + 1 := by omega
          calc (n + 1).choose (k + 2) * (k + 2)
              = (n.choose (k + 1) + n.choose (k + 2)) * (k + 2) := by rw [Nat.choose_succ_succ]
            _ = n.choose (k + 1) * (k + 2) + n.choose (k + 2) * (k + 2) := by ring
            _ = n.choose (k + 1) * (k + 2) + n.choose (k + 1) * (n - (k + 1)) := by rw [ih2]
            _ = n.choose (k + 1) * (k + 1) + n.choose (k + 1) * (n - k) := by rw [hsub]; ring
            _ = n.choose k * (n - k) + n.choose (k + 1) * (n - k) := by rw [ih1]
            _ = (n.choose k + n.choose (k + 1)) * (n - k) := by ring
            _ = (n + 1).choose (k + 1) * ((n + 1) - (k + 1)) := by
                  rw [Nat.choose_succ_succ]
                  have hsub2 : (n + 1) - (k + 1) = n - k := by omega
                  rw [hsub2]
        · have e1 : (n + 1).choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have e2 : (n + 1) - (k + 1) = 0 := by omega
          rw [e1, e2]; simp
  have hprod : ∀ n k : ℕ, k.factorial * n.choose k = ∏ i ∈ Finset.range k, (n - i) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      calc (k + 1).factorial * n.choose (k + 1)
          = n.choose (k + 1) * (k + 1) * k.factorial := by rw [Nat.factorial_succ]; ring
        _ = n.choose k * (n - k) * k.factorial := by rw [hstep n k]
        _ = k.factorial * n.choose k * (n - k) := by ring
  have hprod_id : ∀ r : ℕ, ∏ i ∈ Finset.range r, (r - i) = r.factorial := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [ih, Nat.factorial_succ]
      ring
  have hne_of_lt : ∀ a : ℕ, a < 7 → a ≠ 0 → (a : ZMod 7) ≠ 0 := by
    intro a ha ha0 hcast
    have hcast' : ((a : ℕ) : ZMod 7) = ((0 : ℕ) : ZMod 7) := by exact_mod_cast hcast
    have hmod : a ≡ 0 [MOD 7] := (ZMod.natCast_eq_natCast_iff a 0 7).mp hcast'
    have hmod' : a % 7 = 0 := hmod
    rw [Nat.mod_eq_of_lt ha] at hmod'
    exact ha0 hmod'
  have key : ∀ r j : ℕ, r < 7 → j % 7 = r → j.choose r % 7 = 1 := by
    intro r j hr7 hrmod
    have hjr : r ≤ j := by omega
    have hjcast : (j : ZMod 7) = (r : ZMod 7) := by
      have hjmod : j ≡ r [MOD 7] := by
        show j % 7 = r % 7
        rw [hrmod, Nat.mod_eq_of_lt hr7]
      exact (ZMod.natCast_eq_natCast_iff j r 7).mpr hjmod
    have hprodZ : ((∏ i ∈ Finset.range r, (j - i) : ℕ) : ZMod 7) = (r.factorial : ZMod 7) := by
      calc ((∏ i ∈ Finset.range r, (j - i) : ℕ) : ZMod 7)
          = ∏ i ∈ Finset.range r, (((j - i) : ℕ) : ZMod 7) := by rw [Nat.cast_prod]
        _ = ∏ i ∈ Finset.range r, (((r - i) : ℕ) : ZMod 7) := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [Finset.mem_range] at hi
              rw [Nat.cast_sub (by omega : i ≤ j), Nat.cast_sub (by omega : i ≤ r), hjcast]
        _ = ((∏ i ∈ Finset.range r, (r - i) : ℕ) : ZMod 7) := by rw [Nat.cast_prod]
        _ = (r.factorial : ZMod 7) := by rw [hprod_id]
    have hZ : (r.factorial : ZMod 7) * (j.choose r : ZMod 7) = (r.factorial : ZMod 7) := by
      calc (r.factorial : ZMod 7) * (j.choose r : ZMod 7)
          = ((∏ i ∈ Finset.range r, (j - i) : ℕ) : ZMod 7) := by rw [← Nat.cast_mul, hprod j r]
        _ = (r.factorial : ZMod 7) := hprodZ
    have hfactne : (r.factorial : ZMod 7) ≠ 0 := by
      rw [← hprod_id r, Nat.cast_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      have hi' : i < r := Finset.mem_range.mp hi
      exact hne_of_lt (r - i) (by omega) (by omega)
    have hchooseZ : (j.choose r : ZMod 7) = 1 := by
      apply mul_left_cancel₀ hfactne
      rw [mul_one]
      exact hZ
    have hchooseZ' : ((j.choose r : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) := by exact_mod_cast hchooseZ
    have hmodEq : j.choose r ≡ 1 [MOD 7] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hchooseZ'
    exact hmodEq
  have hfmod : ∀ j, P6538872901881300762.f1 j % 7 = 1 := by
    intro j
    have hf : P6538872901881300762.f1 j = j.choose (j % 7) := by
      simp [P6538872901881300762.f1]
    rw [hf]
    exact key (j % 7) j (Nat.mod_lt j (by norm_num)) rfl
  have hp : ∀ x : ℕ, (∀ j, P6538872901881300762.f1 j ≠ x) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx1
      apply h x
      have hf : P6538872901881300762.f1 x = x.choose (x % 7) := by
        simp [P6538872901881300762.f1]
      rw [hf, hx1]
      simp
    · intro hx j hj
      have hfm := hfmod j
      rw [hj] at hfm
      exact hx hfm
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P6538872901881300762.f1 j ≠ x) m = 6 * (m / 7) + (m % 7) - (if 2 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P6538872901881300762.f1 j ≠ m
      · rw [if_pos hm]
        have hm7 := (hp m).mp hm
        split_ifs <;> omega
      · rw [if_neg hm]
        have hm7 : m % 7 = 1 := by
          have hne : ¬ (m % 7 ≠ 1) := fun hh => hm ((hp m).mpr hh)
          omega
        split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P6538872901881300762.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P6538872901881300762.f1 j ≠ x) n = 7 * (n / 6) + (n % 6) + (if n % 6 = 0 then 0 else 1) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P6538872901881300762.f1 j ≠ x) n)] at hc
    have hmem7 := (hp _).mp hmem
    have hyeq := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P6538872901881300762.f1 j ≠ x) n) 7
    have hneq := Nat.div_add_mod n 6
    have hylt : Nat.nth (fun x => ∀ j, P6538872901881300762.f1 j ≠ x) n % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hnlt : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    split_ifs at hc ⊢ <;> omega
  intro n
  have ha : P6538872901881300762.a n = 7 * (n / 6) + (n % 6) + (if n % 6 = 0 then 0 else 1) := by
    simp only [P6538872901881300762.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hn_th n
  have hA : A047306 (n + 1) = ((n : ℤ) + 1) + ⌊(((n : ℤ) - 1 : ℚ) / 6)⌋ := by
    simp only [A047306, A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [ha, hA]
  obtain ⟨q, r, hr6, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have hdiv : (6 * q + r) / 6 = q := by omega
  have hmod : (6 * q + r) % 6 = r := by omega
  rw [hdiv, hmod]
  by_cases hr0 : r = 0
  · subst hr0
    have hfloor : ⌊((((6 * q + 0 : ℕ) : ℤ) - 1 : ℚ) / 6)⌋ = (q : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hfloor, if_pos rfl]
    push_cast
    ring
  · have hr1 : 1 ≤ r := by omega
    have hfloor : ⌊((((6 * q + r : ℕ) : ℤ) - 1 : ℚ) / 6)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hr1q : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
      have hr6q : (r : ℚ) < 6 := by exact_mod_cast hr6
      constructor <;> push_cast <;> linarith
    rw [hfloor, if_neg hr0]
    push_cast
    ring
