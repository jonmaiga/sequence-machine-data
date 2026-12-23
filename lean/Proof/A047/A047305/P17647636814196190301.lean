import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[C(6, a(n-1))]]` with `a(0)=0` -/
theorem A047305.P17647636814196190301.correct : A047305.P17647636814196190301.Spec := by
  intro n
  classical
  have hf2_0 : P17647636814196190301.f2 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0] (fun n f2 => Nat.choose 6 (f2 (n - 1))) (n := 0) (by norm_num)
    simpa [P17647636814196190301.f2] using h
  have hf2_succ : ∀ n, P17647636814196190301.f2 (n + 1) = Nat.choose 6 (P17647636814196190301.f2 n) := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0] (fun n f2 => Nat.choose 6 (f2 (n - 1))) (n := n + 1) (by show 1 ≤ n + 1; omega)
    simp only [P17647636814196190301.f2]
    rw [h]
    simp
  have hf2_1 : P17647636814196190301.f2 1 = 1 := by
    have h := hf2_succ 0
    norm_num [hf2_0] at h
    exact h
  have hf2_2 : P17647636814196190301.f2 2 = 6 := by
    have h := hf2_succ 1
    norm_num [hf2_1] at h
    exact h
  have hf2_pair : ∀ k, P17647636814196190301.f2 (2 * k + 1) = 1 ∧ P17647636814196190301.f2 (2 * k + 2) = 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hf2_1
      · simpa using hf2_2
    | succ k ih =>
      have h1 : P17647636814196190301.f2 (2 * (k + 1) + 1) = 1 := by
        have e : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
        rw [e, hf2_succ, ih.2]
        decide
      have h2 : P17647636814196190301.f2 (2 * (k + 1) + 2) = 6 := by
        have e : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by ring
        rw [e, hf2_succ, h1]
        decide
      exact ⟨h1, h2⟩
  have hf2_odd : ∀ k, P17647636814196190301.f2 (2 * k + 1) = 1 := fun k => (hf2_pair k).1
  have hf2_even2 : ∀ k, P17647636814196190301.f2 (2 * k + 2) = 6 := fun k => (hf2_pair k).2
  have hf1_eq : ∀ n, P17647636814196190301.f1 n = ∑ j ∈ Finset.range (n + 1), P17647636814196190301.f2 j := by
    intro n
    simp only [P17647636814196190301.f1, SequenceMachineLib.memo_apply]
  have hf1_succ : ∀ n, P17647636814196190301.f1 (n + 1) = P17647636814196190301.f1 n + P17647636814196190301.f2 (n + 1) := by
    intro n
    rw [hf1_eq (n + 1), hf1_eq n, Finset.sum_range_succ]
  have hf1_even : ∀ k, P17647636814196190301.f1 (2 * k) = 7 * k := by
    intro k
    induction k with
    | zero =>
      simp [hf1_eq, hf2_0]
    | succ k ih =>
      have hodd : P17647636814196190301.f1 (2 * k + 1) = 7 * k + 1 := by
        rw [hf1_succ (2 * k), ih, hf2_odd k]
      have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [e1, hf1_succ (2 * k + 1), hodd, hf2_even2 k]
      ring
  have hf1_odd : ∀ k, P17647636814196190301.f1 (2 * k + 1) = 7 * k + 1 := by
    intro k
    rw [hf1_succ (2 * k), hf1_even k, hf2_odd k]
  have hf1_mod : ∀ j, P17647636814196190301.f1 j % 7 = 0 ∨ P17647636814196190301.f1 j % 7 = 1 := by
    intro j
    have hcases : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    rcases hcases with h | h
    · left
      rw [h, hf1_even]
      omega
    · right
      rw [h, hf1_odd]
      omega
  have hp_iff : ∀ x, (∀ j, P17647636814196190301.f1 j ≠ x) ↔ 2 ≤ x % 7 := by
    intro x
    constructor
    · intro h
      have h0 : x % 7 ≠ 0 := by
        intro hm
        apply h (2 * (x / 7))
        rw [hf1_even]
        omega
      have h1 : x % 7 ≠ 1 := by
        intro hm
        apply h (2 * (x / 7) + 1)
        rw [hf1_odd]
        omega
      have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
      omega
    · intro h j hj
      have hm := hf1_mod j
      rw [hj] at hm
      omega
  have hg_pred : ∀ n, 2 ≤ (7 * (n / 5) + (n % 5) + 2) % 7 := by
    intro n
    omega
  have hg_range : ∀ x, (∃ n, 7 * (n / 5) + (n % 5) + 2 = x) ↔ 2 ≤ x % 7 := by
    intro x
    constructor
    · rintro ⟨n, hn⟩
      rw [← hn]
      exact hg_pred n
    · intro hx
      refine ⟨5 * (x / 7) + (x % 7 - 2), ?_⟩
      have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
      omega
  have hg_mono : StrictMono (fun n => 7 * (n / 5) + (n % 5) + 2) := by
    intro a b hab
    show 7 * (a / 5) + (a % 5) + 2 < 7 * (b / 5) + (b % 5) + 2
    omega
  have hinf : {x | ∀ j, P17647636814196190301.f1 j ≠ x}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k + 2) ?_ ?_
    · intro a b hab
      have hab' : 7 * a + 2 = 7 * b + 2 := hab
      omega
    · intro k
      show ∀ j, P17647636814196190301.f1 j ≠ 7 * k + 2
      rw [hp_iff]
      omega
  have hrange : Set.range (Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x)) = {x | ∀ j, P17647636814196190301.f1 j ≠ x} :=
    Nat.range_nth_of_infinite hinf
  have ha_eq_nth : ∀ n, P17647636814196190301.a n = Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n := by
    intro n
    simp only [P17647636814196190301.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hnth_pred : ∀ n, ∀ j, P17647636814196190301.f1 j ≠ Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n := by
    intro n
    have hmem : Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n ∈ Set.range (Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x)) := ⟨n, rfl⟩
    rw [hrange] at hmem
    exact hmem
  have hnth_mono : StrictMono (Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x)) := by
    intro a b hab
    first | exact Nat.nth_lt_nth_of_infinite hinf hab | exact Nat.nth_lt_nth hinf hab | exact Nat.strictMono_nth_of_infinite hinf hab | exact Nat.nth_strictMono hinf hab | exact?
  have h_eq_g : ∀ n, Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n = 7 * (n / 5) + (n % 5) + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        have hgmem : (7 * (n / 5) + (n % 5) + 2) ∈ Set.range (Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x)) := by
          rw [hrange]
          exact (hp_iff _).mpr (hg_pred n)
        obtain ⟨m, hm⟩ := hgmem
        rcases lt_trichotomy m n with hmn | hmn | hmn
        · have h1 := ih m hmn
          have h2 : 7 * (m / 5) + (m % 5) + 2 < 7 * (n / 5) + (n % 5) + 2 := hg_mono hmn
          omega
        · subst hmn
          omega
        · have h2 : Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n < Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) m := hnth_mono hmn
          omega
      · by_contra hlt
        push_neg at hlt
        have hex : ∃ m, 7 * (m / 5) + (m % 5) + 2 = Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n :=
          (hg_range _).mpr ((hp_iff _).mp (hnth_pred n))
        obtain ⟨m, hm⟩ := hex
        rcases lt_trichotomy m n with hmn | hmn | hmn
        · have h1 := ih m hmn
          have h2 : Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) m < Nat.nth (fun x => ∀ j, P17647636814196190301.f1 j ≠ x) n := hnth_mono hmn
          omega
        · subst hmn
          omega
        · have h2 : 7 * (n / 5) + (n % 5) + 2 < 7 * (m / 5) + (m % 5) + 2 := hg_mono hmn
          omega
  have hb0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]; decide
  have hb1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hogf_lag : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; omega) (by show 7 ≤ n + 1; omega)
    rw [h]
    simp [Finset.sum_range_succ]; ring
  have hogf_formula : ∀ n, SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = ((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : 6 ≤ n
      · rw [hogf_lag n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        have hident : (7 * (n / 5) + (n % 5) + 2) + (7 * ((n - 6) / 5) + ((n - 6) % 5) + 2) = (7 * ((n - 1) / 5) + ((n - 1) % 5) + 2) + (7 * ((n - 5) / 5) + ((n - 5) % 5) + 2) := by omega
        have hidentZ : ((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ) + ((7 * ((n - 6) / 5) + ((n - 6) % 5) + 2 : ℕ) : ℤ) = ((7 * ((n - 1) / 5) + ((n - 1) % 5) + 2 : ℕ) : ℤ) + ((7 * ((n - 5) / 5) + ((n - 5) % 5) + 2 : ℕ) : ℤ) := by exact_mod_cast hident
        linarith
      · have hnlt : n < 6 := by omega
        interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
  have ha_n : P17647636814196190301.a n = 7 * (n / 5) + (n % 5) + 2 := by
    rw [ha_eq_nth n, h_eq_g n]
  have hb_n : P12762120673703858608.a n = ((7 * (n / 5) + (n % 5) + 2 : ℕ) : ℤ) := by
    have h := hogf_formula n
    simpa [P12762120673703858608.a] using h
  rw [ha_n]
  have htarget : A047305 (n + 1) = P12762120673703858608.a n := by
    simp [A047305]
  rw [htarget, hb_n]
