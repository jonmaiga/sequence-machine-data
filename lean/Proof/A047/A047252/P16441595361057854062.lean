import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+6]` with `a(0)=2` -/
theorem A047252.P16441595361057854062.correct : A047252.P16441595361057854062.Spec := by
  classical
  have hf1_zero : A047252.P16441595361057854062.f1 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt ([2] : List ℕ) (fun n f => f (n - 1) + 6) (n := 0) (by simp)
    unfold A047252.P16441595361057854062.f1
    rw [h0]
    simp
  have hf1_step : ∀ n, A047252.P16441595361057854062.f1 (n + 1) = A047252.P16441595361057854062.f1 n + 6 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([2] : List ℕ) (fun n f => f (n - 1) + 6) (n := n + 1) (by simp)
    unfold A047252.P16441595361057854062.f1
    rw [hrec]
    simp only [show n + 1 - 1 = n by omega, if_pos (show n < n + 1 by omega)]
  have hf1_form : ∀ n, A047252.P16441595361057854062.f1 n = 6 * n + 2 := by
    intro n
    induction n with
    | zero => rw [hf1_zero]
    | succ n ih =>
      have hstep : A047252.P16441595361057854062.f1 (n + 1) = 6 * (n + 1) + 2 := by
        rw [hf1_step n, ih]
        ring
      exact hstep
  have hb0 : A047252.P1494296195459283499.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h0]
    simp
  have hb1 : A047252.P1494296195459283499.a 1 = 1 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h1]
    simp
  have hb2 : A047252.P1494296195459283499.a 2 = 3 := by
    have h2 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h2]
    simp
  have hb3 : A047252.P1494296195459283499.a 3 = 4 := by
    have h3 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h3]
    simp
  have hb4 : A047252.P1494296195459283499.a 4 = 5 := by
    have h4 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h4]
    simp
  have hb5 : A047252.P1494296195459283499.a 5 = 6 := by
    have h5 := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [h5]
    simp
  have hb_step : ∀ n, A047252.P1494296195459283499.a (n + 6) = A047252.P1494296195459283499.a (n + 5) + A047252.P1494296195459283499.a (n + 1) - A047252.P1494296195459283499.a n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n + 6) (by simp)
    unfold A047252.P1494296195459283499.a
    rw [hrec]
    simp only [show n + 6 - 1 = n + 5 by omega, show n + 6 - 5 = n + 1 by omega, show n + 6 - 6 = n by omega, if_pos (show n + 5 < n + 6 by omega), if_pos (show n + 1 < n + 6 by omega), if_pos (show n < n + 6 by omega)]
  have hb_eq : ∀ n, A047252.P1494296195459283499.a n = ((n + (n + 3) / 5 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hb4, hb5]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        rw [hb_step m, ih (m + 5) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        push_cast
        omega
  have hc_mem : ∀ n, ∀ j, A047252.P16441595361057854062.f1 j ≠ n + (n + 3) / 5 := by
    intro n j hj
    rw [hf1_form j] at hj
    omega
  have hc_strict : StrictMono (fun n => n + (n + 3) / 5) := by
    intro a b hab
    show a + (a + 3) / 5 < b + (b + 3) / 5
    omega
  have hc_surj : ∀ x, (∀ j, A047252.P16441595361057854062.f1 j ≠ x) → ∃ n, n + (n + 3) / 5 = x := by
    intro x hx
    have hxmod : x % 6 ≠ 2 := by
      intro hmod
      apply hx (x / 6)
      rw [hf1_form]
      omega
    refine ⟨x - (x + 4) / 6, ?_⟩
    show (x - (x + 4) / 6) + ((x - (x + 4) / 6) + 3) / 5 = x
    omega
  have hset : ({x | ∀ j, A047252.P16441595361057854062.f1 j ≠ x} : Set ℕ) = Set.range (fun n => n + (n + 3) / 5) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro hx
      exact hc_surj x hx
    · rintro ⟨n, rfl⟩
      exact hc_mem n
  have hinf : ({x | ∀ j, A047252.P16441595361057854062.f1 j ≠ x} : Set ℕ).Infinite := by
    rw [hset]
    exact Set.infinite_range_of_injective hc_strict.injective
  haveI : Infinite {x // ∀ j, A047252.P16441595361057854062.f1 j ≠ x} := by
    first
      | exact Set.infinite_coe_iff.mpr hinf
      | exact?
  have hf_strict : StrictMono (Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x)) := by
    first
      | exact Nat.nth_strictMono_of_infinite hinf
      | exact Nat.nth_strictMono hinf
      | exact Nat.nth_strictMono
      | exact Nat.strictMono_nth_of_infinite hinf
      | exact Nat.strictMono_nth hinf
      | exact Nat.strictMono_nth
      | exact Nat.nth_strictMono_ofInfinite hinf
      | exact fun a b hab => Nat.nth_lt_nth_of_infinite hinf hab
      | exact fun a b hab => Nat.nth_lt_nth hinf hab
      | exact fun a b hab => Nat.nth_lt_nth_of_infinite hab
      | exact fun a b hab => Nat.nth_lt_nth hab
      | exact?
  have hrange_nth : Set.range (Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x)) = ({x | ∀ j, A047252.P16441595361057854062.f1 j ≠ x} : Set ℕ) := by
    first
      | exact Nat.range_nth_of_infinite hinf
      | exact Nat.range_nth hinf
      | exact Nat.range_nth
      | exact Nat.nth_range_of_infinite hinf
      | exact Nat.range_nth_ofInfinite hinf
      | exact (Nat.range_nth_of_infinite hinf).symm
      | exact (Nat.range_nth hinf).symm
      | exact (Nat.range_nth).symm
      | exact?
  have hrange_eq : Set.range (Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x)) = Set.range (fun n => n + (n + 3) / 5) := by
    rw [hrange_nth, hset]
  have hnth_eq : ∀ n, Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n = n + (n + 3) / 5 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨m, hm⟩ : ∃ m, (m + (m + 3) / 5) = Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n := by
        have hmem : Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n ∈ Set.range (fun n => n + (n + 3) / 5) := by
          rw [← hrange_eq]
          exact ⟨n, rfl⟩
        exact hmem
      obtain ⟨t, ht⟩ : ∃ t, Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) t = n + (n + 3) / 5 := by
        have hmem : (n + (n + 3) / 5) ∈ Set.range (Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x)) := by
          rw [hrange_eq]
          exact ⟨n, rfl⟩
        exact hmem
      have hmn : m = n := by
        rcases lt_trichotomy m n with h | h | h
        · have h1 : Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) m < Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n := hf_strict h
          have h2 := ih m h
          omega
        · exact h
        · have h1 : n + (n + 3) / 5 < m + (m + 3) / 5 := hc_strict h
          have htlt : t < n := by
            have hlt : Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) t < Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n := by omega
            exact (hf_strict.lt_iff_lt).mp hlt
          have h2 := ih t htlt
          have h3 : t + (t + 3) / 5 < n + (n + 3) / 5 := hc_strict htlt
          omega
      rw [← hm, hmn]
  have ha_eq_nth : ∀ n, A047252.P16441595361057854062.a n = Nat.nth (fun x => ∀ j, A047252.P16441595361057854062.f1 j ≠ x) n := by
    intro n
    unfold A047252.P16441595361057854062.a
    rw [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  intro n
  unfold A047252
  rw [show n + 1 - 1 = n by omega, ha_eq_nth n, hnth_eq n, hb_eq n]
