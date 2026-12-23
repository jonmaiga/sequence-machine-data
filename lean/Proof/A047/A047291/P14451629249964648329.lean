import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047296(n+1)-1]` -/
theorem A047291.P14451629249964648329.correct : A047291.P14451629249964648329.Spec := by
  intro n
  classical
  set B : ℕ → ℤ := A047296.P14236419836244817206.a with hBdef
  set C : ℕ → ℤ := A047291.P10386418737795824372.a with hCdef
  set P : ℕ → Prop := fun x : ℕ => ∀ j : ℕ, P14451629249964648329.f1 j ≠ (x : ℤ) with hPdef
  have hBstep : ∀ k : ℕ, 4 ≤ k → B k = B (k - 1) + B (k - 3) - B (k - 4) := by
    intro k hk
    have hlen : ([3, 4, 6, 10] : List ℤ).length ≤ k := hk
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    rw [hBdef]
    simp only [A047296.P14236419836244817206.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h3, h4]
  have hCstep : ∀ k : ℕ, 5 ≤ k → C k = C (k - 1) + C (k - 4) - C (k - 5) := by
    intro k hk
    have hlen : ([0, 1, 4, 6, 7] : List ℤ).length ≤ k := hk
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    rw [hCdef]
    simp only [A047291.P10386418737795824372.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [h1, h4, h5]
  have hB0 : B 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [hBdef, A047296.P14236419836244817206.a] using h
  have hB1 : B 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [hBdef, A047296.P14236419836244817206.a] using h
  have hB2 : B 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [hBdef, A047296.P14236419836244817206.a] using h
  have hB3 : B 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [hBdef, A047296.P14236419836244817206.a] using h
  have hC0 : C 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [hCdef, A047291.P10386418737795824372.a] using h
  have hC1 : C 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [hCdef, A047291.P10386418737795824372.a] using h
  have hC2 : C 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [hCdef, A047291.P10386418737795824372.a] using h
  have hC3 : C 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [hCdef, A047291.P10386418737795824372.a] using h
  have hC4 : C 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [hCdef, A047291.P10386418737795824372.a] using h
  have hB4 : B 4 = 11 := by
    rw [hBstep 4 (by omega)]
    norm_num [hB0, hB1, hB3]
  have hB5 : B 5 = 13 := by
    rw [hBstep 5 (by omega)]
    norm_num [hB1, hB2, hB4]
  have hC5 : C 5 = 8 := by
    rw [hCstep 5 (by omega)]
    norm_num [hC0, hC1, hC4]
  have hC6 : C 6 = 11 := by
    rw [hCstep 6 (by omega)]
    norm_num [hC1, hC2, hC5]
  have hC7 : C 7 = 13 := by
    rw [hCstep 7 (by omega)]
    norm_num [hC2, hC3, hC6]
  have hB3add : ∀ k : ℕ, B (k + 3) = B k + 7 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · norm_num [hB0, hB3]
        · norm_num [hB1, hB4]
        · norm_num [hB2, hB5]
      · have ih1 : B (k + 2) = B (k - 1) + 7 := by
          have h := ih (k - 1) (by omega)
          have e : k - 1 + 3 = k + 2 := by omega
          rwa [e] at h
        have hstep := hBstep (k + 3) (by omega)
        have e1 : k + 3 - 1 = k + 2 := by omega
        have e2 : k + 3 - 3 = k := by omega
        have e3 : k + 3 - 4 = k - 1 := by omega
        rw [e1, e2, e3] at hstep
        omega
  have hC4add : ∀ k : ℕ, C (k + 4) = C k + 7 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · norm_num [hC0, hC4]
        · norm_num [hC1, hC5]
        · norm_num [hC2, hC6]
        · norm_num [hC3, hC7]
      · have ih1 : C (k + 3) = C (k - 1) + 7 := by
          have h := ih (k - 1) (by omega)
          have e : k - 1 + 4 = k + 3 := by omega
          rwa [e] at h
        have hstep := hCstep (k + 4) (by omega)
        have e1 : k + 4 - 1 = k + 3 := by omega
        have e2 : k + 4 - 4 = k := by omega
        have e3 : k + 4 - 5 = k - 1 := by omega
        rw [e1, e2, e3] at hstep
        omega
  have hBformula : ∀ t r : ℕ, B (r + 3 * t) = B r + 7 * (t : ℤ) := by
    intro t
    induction t with
    | zero =>
      intro r
      simp
    | succ t ih =>
      intro r
      have e : r + 3 * (t + 1) = (r + 3 * t) + 3 := by ring
      rw [e, hB3add (r + 3 * t), ih r]
      push_cast
      ring
  have hCformula : ∀ t r : ℕ, C (r + 4 * t) = C r + 7 * (t : ℤ) := by
    intro t
    induction t with
    | zero =>
      intro r
      simp
    | succ t ih =>
      intro r
      have e : r + 4 * (t + 1) = (r + 4 * t) + 4 := by ring
      rw [e, hC4add (r + 4 * t), ih r]
      push_cast
      ring
  have hBgen : ∀ j : ℕ, B j = B (j % 3) + 7 * ((j / 3 : ℕ) : ℤ) := by
    intro j
    have h := hBformula (j / 3) (j % 3)
    have e : j % 3 + 3 * (j / 3) = j := by omega
    rwa [e] at h
  have hCgen : ∀ j : ℕ, C j = C (j % 4) + 7 * ((j / 4 : ℕ) : ℤ) := by
    intro j
    have h := hCformula (j / 4) (j % 4)
    have e : j % 4 + 4 * (j / 4) = j := by omega
    rwa [e] at h
  have hBcases : ∀ j : ℕ, B j = 3 + 7 * ((j / 3 : ℕ) : ℤ) ∨ B j = 4 + 7 * ((j / 3 : ℕ) : ℤ) ∨ B j = 6 + 7 * ((j / 3 : ℕ) : ℤ) := by
    intro j
    have hgen := hBgen j
    have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hr with h | h | h
    · left
      rw [h, hB0] at hgen
      exact hgen
    · right
      left
      rw [h, hB1] at hgen
      exact hgen
    · right
      right
      rw [h, hB2] at hgen
      exact hgen
  have hCcases : ∀ j : ℕ, C j = 0 + 7 * ((j / 4 : ℕ) : ℤ) ∨ C j = 1 + 7 * ((j / 4 : ℕ) : ℤ) ∨ C j = 4 + 7 * ((j / 4 : ℕ) : ℤ) ∨ C j = 6 + 7 * ((j / 4 : ℕ) : ℤ) := by
    intro j
    have hgen := hCgen j
    have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · left
      rw [h, hC0] at hgen
      exact hgen
    · right
      left
      rw [h, hC1] at hgen
      exact hgen
    · right
      right
      left
      rw [h, hC2] at hgen
      exact hgen
    · right
      right
      right
      rw [h, hC3] at hgen
      exact hgen
  have hCnn : ∀ n : ℕ, 0 ≤ C n := by
    intro n
    rcases hCcases n with h | h | h | h <;> rw [h] <;> omega
  have hf1 : ∀ j : ℕ, P14451629249964648329.f1 j = B j - 1 := by
    intro j
    have e : j + 1 - 1 = j := by omega
    simp only [P14451629249964648329.f1, SequenceMachineLib.memo_apply, A047296, e, ← hBdef]
  have hPc : ∀ n : ℕ, P ((C n).toNat) := by
    intro n
    show ∀ j : ℕ, P14451629249964648329.f1 j ≠ ((C n).toNat : ℤ)
    intro j hEq
    have hcast : (((C n).toNat : ℕ) : ℤ) = C n := by
      have hnn := hCnn n
      omega
    rw [hf1 j, hcast] at hEq
    rcases hBcases j with hb | hb | hb <;> rcases hCcases n with hc | hc | hc | hc <;> omega
  have hc_succ : ∀ n : ℕ, (C n).toNat < (C (n + 1)).toNat := by
    intro n
    have hlt : C n < C (n + 1) := by
      have h1 := hCgen n
      have h2 := hCgen (n + 1)
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · have e1 : (n + 1) % 4 = 1 := by omega
        have e2 : (n + 1) / 4 = n / 4 := by omega
        rw [h, hC0] at h1
        rw [e1, e2, hC1] at h2
        omega
      · have e1 : (n + 1) % 4 = 2 := by omega
        have e2 : (n + 1) / 4 = n / 4 := by omega
        rw [h, hC1] at h1
        rw [e1, e2, hC2] at h2
        omega
      · have e1 : (n + 1) % 4 = 3 := by omega
        have e2 : (n + 1) / 4 = n / 4 := by omega
        rw [h, hC2] at h1
        rw [e1, e2, hC3] at h2
        omega
      · have e1 : (n + 1) % 4 = 0 := by omega
        have e2 : (n + 1) / 4 = n / 4 + 1 := by omega
        rw [h, hC3] at h1
        rw [e1, e2, hC0] at h2
        omega
    have hcast : (((C n).toNat : ℕ) : ℤ) < (((C (n + 1)).toNat : ℕ) : ℤ) := by
      have hnn1 := hCnn n
      have hnn2 := hCnn (n + 1)
      omega
    exact_mod_cast hcast
  have hcMono : StrictMono (fun n : ℕ => (C n).toNat) := strictMono_nat_of_lt_succ hc_succ
  have hCover : ∀ x : ℕ, P x → ∃ n : ℕ, (C n).toNat = x := by
    intro x hx
    have hx' : ∀ j : ℕ, P14451629249964648329.f1 j ≠ (x : ℤ) := hx
    have hx7 : x % 7 + 7 * (x / 7) = x := by omega
    have hx7i : (x : ℤ) = ((x % 7 : ℕ) : ℤ) + 7 * ((x / 7 : ℕ) : ℤ) := by
      exact_mod_cast hx7.symm
    have htoNat : ∀ m : ℕ, C m = (x : ℤ) → (C m).toNat = x := by
      intro m hm
      have h2 := congrArg Int.toNat hm
      simpa using h2
    have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
    rcases hr with h | h | h | h | h | h | h
    · rw [h] at hx7i
      refine ⟨0 + 4 * (x / 7), htoNat _ ?_⟩
      rw [hCformula (x / 7) 0, hC0]
      omega
    · rw [h] at hx7i
      refine ⟨1 + 4 * (x / 7), htoNat _ ?_⟩
      rw [hCformula (x / 7) 1, hC1]
      omega
    · rw [h] at hx7i
      have hf : P14451629249964648329.f1 (0 + 3 * (x / 7)) = (x : ℤ) := by
        rw [hf1, hBformula (x / 7) 0, hB0]
        omega
      exact (hx' _ hf).elim
    · rw [h] at hx7i
      have hf : P14451629249964648329.f1 (1 + 3 * (x / 7)) = (x : ℤ) := by
        rw [hf1, hBformula (x / 7) 1, hB1]
        omega
      exact (hx' _ hf).elim
    · rw [h] at hx7i
      refine ⟨2 + 4 * (x / 7), htoNat _ ?_⟩
      rw [hCformula (x / 7) 2, hC2]
      omega
    · rw [h] at hx7i
      have hf : P14451629249964648329.f1 (2 + 3 * (x / 7)) = (x : ℤ) := by
        rw [hf1, hBformula (x / 7) 2, hB2]
        omega
      exact (hx' _ hf).elim
    · rw [h] at hx7i
      refine ⟨3 + 4 * (x / 7), htoNat _ ?_⟩
      rw [hCformula (x / 7) 3, hC3]
      omega
  have hPinf : (setOf P).Infinite := by
    have hrange_inf : (Set.range (fun n : ℕ => (C n).toNat)).Infinite := by
      first
        | exact Set.infinite_range_of_injective hcMono.injective
        | exact hcMono.infinite_range
        | exact StrictMono.infinite_range hcMono
    have hsubset : Set.range (fun n : ℕ => (C n).toNat) ⊆ setOf P := by
      rintro x ⟨n, rfl⟩
      exact hPc n
    first
      | exact Set.infinite_of_injective_forall_mem hcMono.injective (fun n => hPc n)
      | exact hrange_inf.mono hsubset
      | exact Set.Infinite.mono hrange_inf hsubset
  have hnth_mem : ∀ k : ℕ, P (Nat.nth P k) := by
    intro k
    classical
    first
      | exact Nat.nth_mem_of_infinite hPinf k
      | exact Nat.nth_mem hPinf k
      | exact Nat.nth_mem_of_infinite (p := P) hPinf k
  have hnth_mono : StrictMono (Nat.nth P) := by
    classical
    first
      | exact Nat.nth_strictMono_of_infinite hPinf
      | exact Nat.strictMono_nth_of_infinite hPinf
      | exact Nat.nth_strictMono hPinf
      | exact Nat.strictMono_nth hPinf
  have hsurj : ∀ x : ℕ, P x → ∃ k : ℕ, Nat.nth P k = x := by
    intro x hx
    classical
    refine ⟨Nat.count P x, ?_⟩
    first
      | exact Nat.nth_count_of_infinite hPinf hx
      | exact Nat.nth_count hPinf hx
      | exact Nat.nth_count_of_infinite hPinf (m := x) hx
      | exact Nat.nth_count_of_infinite hx hPinf
      | exact Nat.nth_count hx hPinf
      | exact Nat.nth_count_of_infinite (p := P) hPinf hx
      | exact Nat.nth_count hx
  have hnth_eq_c : ∀ n : ℕ, Nat.nth P n = (C n).toNat := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨m1, hm1⟩ := hCover (Nat.nth P n) (hnth_mem n)
      obtain ⟨m2, hm2⟩ := hsurj ((C n).toNat) (hPc n)
      have hge1 : n ≤ m1 := by
        by_contra hlt
        push_neg at hlt
        have heq := ih m1 hlt
        have hlt2 : Nat.nth P m1 < Nat.nth P n := hnth_mono hlt
        omega
      have hle1 : (C n).toNat ≤ (C m1).toNat := hcMono.monotone hge1
      have hge2 : n ≤ m2 := by
        by_contra hlt
        push_neg at hlt
        have heq := ih m2 hlt
        have hlt2 : (C m2).toNat < (C n).toNat := hcMono hlt
        omega
      have hle2 : Nat.nth P n ≤ Nat.nth P m2 := hnth_mono.monotone hge2
      omega
  have ha_eq : P14451629249964648329.a n = (C n).toNat := by
    have h := hnth_eq_c n
    simp only [P14451629249964648329.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact h
  have hn1 : n + 1 - 1 = n := by omega
  have hRHS : A047291 (n + 1) = C n := by
    simp [A047291, hn1, hCdef]
  have hcast : (((C n).toNat : ℕ) : ℤ) = C n := by
    have hnn := hCnn n
    omega
  rw [ha_eq, hRHS, hcast]
