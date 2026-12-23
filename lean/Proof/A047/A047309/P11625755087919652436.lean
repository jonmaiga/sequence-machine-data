import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A008851(n+1)+n]` -/
theorem A047309.P11625755087919652436.correct : A047309.P11625755087919652436.Spec := by
  classical
  have hb : ∀ n, A008851.P13943248388909222760.a n = 5 * (n / 2) + n % 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · interval_cases n <;> simp [A008851.P13943248388909222760.a, SequenceMachineLib.rec_of_lt]
      · have hlen : ([0, 1] : List ℕ).length ≤ n := by
          simp
          omega
        have hrec : A008851.P13943248388909222760.a n =
            A008851.P13943248388909222760.a (n - 2) + 5 := by
          simp only [A008851.P13943248388909222760.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show n - 2 < n by omega]
        rw [hrec, ih (n - 2) (by omega)]
        omega
  have hf : ∀ j, P11625755087919652436.f1 j = ((7 * (j / 2) + 2 * (j % 2) : ℕ) : ℤ) := by
    intro j
    have hj : j + 1 - 1 = j := by omega
    simp only [P11625755087919652436.f1, SequenceMachineLib.memo_apply, A008851, hj]
    rw [hb j]
    have hnat : (5 * (j / 2) + j % 2) + j = 7 * (j / 2) + 2 * (j % 2) := by omega
    exact_mod_cast hnat
  let p : ℕ → Prop := fun x => ∀ j, P11625755087919652436.f1 j ≠ (x : ℤ)
  have hp_iff : ∀ x, p x ↔ x % 7 ≠ 0 ∧ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro hx
      refine ⟨fun h0 => ?_, fun h2 => ?_⟩
      · exact hx (2 * (x / 7)) (by
          rw [hf]
          have e1 : (2 * (x / 7)) / 2 = x / 7 := by omega
          have e2 : (2 * (x / 7)) % 2 = 0 := by omega
          rw [e1, e2]
          exact_mod_cast (show 7 * (x / 7) + 2 * 0 = x by omega))
      · exact hx (2 * (x / 7) + 1) (by
          rw [hf]
          have e1 : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
          have e2 : (2 * (x / 7) + 1) % 2 = 1 := by omega
          rw [e1, e2]
          exact_mod_cast (show 7 * (x / 7) + 2 * 1 = x by omega))
    · intro hx j hj
      rw [hf j] at hj
      have hnat : 7 * (j / 2) + 2 * (j % 2) = x := by exact_mod_cast hj
      have hr : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hr with hr | hr
      · have hx0 : x % 7 = 0 := by
          rw [← hnat, hr]
          simp
        exact hx.1 hx0
      · have hx2 : x % 7 = 2 := by
          rw [← hnat, hr]
          omega
        exact hx.2 hx2
  let g : ℕ → ℕ := fun n => 7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)
  have hg : ∀ n, g n = 7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) := fun n => rfl
  have hg_p : ∀ n, p (g n) := by
    intro n
    rw [hp_iff]
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with h | h | h | h | h <;> simp [hg, h] <;> omega
  have hcount : ∀ n, Nat.count p (g n) = n := by
    intro n
    induction n with
    | zero =>
      have hnot : ¬ p 0 := by
        rw [hp_iff]
        simp
      have hg0 : g 0 = 1 := by simp [hg]
      rw [hg0, show (1 : ℕ) = 0 + 1 from rfl, Nat.count_succ]
      simp [hnot]
    | succ n ih =>
      have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · have egn : g n = 7 * (n / 5) + 1 := by simp [hg, h]
        have egs : g (n + 1) = 7 * ((n + 1) / 5) + 3 := by simp [hg, show (n + 1) % 5 = 1 by omega]
        have hgs : g (n + 1) = g n + 2 := by
          rw [egs, egn]
          omega
        have hnot : ¬ p (g n + 1) := by
          rw [hp_iff]
          intro hcon
          have emod : (g n + 1) % 7 = 2 := by
            rw [egn]
            omega
          exact hcon.2 emod
        have step1 : Nat.count p (g n + 1) = Nat.count p (g n) + 1 := by
          rw [Nat.count_succ]
          simp [hg_p n]
        have step0 : Nat.count p (g n + 1 + 1) = Nat.count p (g n + 1) := by
          rw [Nat.count_succ]
          simp [hnot]
        have hgs2 : g (n + 1) = g n + 1 + 1 := by omega
        rw [hgs2, step0, step1, ih]
      · have egn : g n = 7 * (n / 5) + 3 := by simp [hg, h]
        have egs : g (n + 1) = 7 * ((n + 1) / 5) + 4 := by simp [hg, show (n + 1) % 5 = 2 by omega]
        have hgs : g (n + 1) = g n + 1 := by
          rw [egs, egn]
          omega
        have step1 : Nat.count p (g n + 1) = Nat.count p (g n) + 1 := by
          rw [Nat.count_succ]
          simp [hg_p n]
        rw [hgs, step1, ih]
      · have egn : g n = 7 * (n / 5) + 4 := by simp [hg, h]
        have egs : g (n + 1) = 7 * ((n + 1) / 5) + 5 := by simp [hg, show (n + 1) % 5 = 3 by omega]
        have hgs : g (n + 1) = g n + 1 := by
          rw [egs, egn]
          omega
        have step1 : Nat.count p (g n + 1) = Nat.count p (g n) + 1 := by
          rw [Nat.count_succ]
          simp [hg_p n]
        rw [hgs, step1, ih]
      · have egn : g n = 7 * (n / 5) + 5 := by simp [hg, h]
        have egs : g (n + 1) = 7 * ((n + 1) / 5) + 6 := by simp [hg, show (n + 1) % 5 = 4 by omega]
        have hgs : g (n + 1) = g n + 1 := by
          rw [egs, egn]
          omega
        have step1 : Nat.count p (g n + 1) = Nat.count p (g n) + 1 := by
          rw [Nat.count_succ]
          simp [hg_p n]
        rw [hgs, step1, ih]
      · have egn : g n = 7 * (n / 5) + 6 := by simp [hg, h]
        have egs : g (n + 1) = 7 * ((n + 1) / 5) + 1 := by simp [hg, show (n + 1) % 5 = 0 by omega]
        have hgs : g (n + 1) = g n + 2 := by
          rw [egs, egn]
          omega
        have hnot : ¬ p (g n + 1) := by
          rw [hp_iff]
          intro hcon
          have emod : (g n + 1) % 7 = 0 := by
            rw [egn]
            omega
          exact hcon.1 emod
        have step1 : Nat.count p (g n + 1) = Nat.count p (g n) + 1 := by
          rw [Nat.count_succ]
          simp [hg_p n]
        have step0 : Nat.count p (g n + 1 + 1) = Nat.count p (g n + 1) := by
          rw [Nat.count_succ]
          simp [hnot]
        have hgs2 : g (n + 1) = g n + 1 + 1 := by omega
        rw [hgs2, step0, step1, ih]
  have hp_inf : (setOf p).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 1, ?_, by omega⟩
    show p (7 * (a + 1) + 1)
    rw [hp_iff]
    omega
  have hnth : ∀ n, Nat.nth p n = g n := by
    intro n
    first
    | have h := Nat.nth_count_of_infinite hp_inf (hg_p n)
      rw [hcount n] at h
      exact h
    | have h := Nat.nth_count hp_inf (hg_p n)
      rw [hcount n] at h
      exact h
    | have h := Nat.nth_count_of_infinite (hg_p n) hp_inf
      rw [hcount n] at h
      exact h
    | have h := Nat.nth_count (hg_p n) hp_inf
      rw [hcount n] at h
      exact h
    | have h := Nat.nth_count_of_infinite (hg_p n)
      rw [hcount n] at h
      exact h
    | have h := Nat.nth_count (hg_p n)
      rw [hcount n] at h
      exact h
    | exact (Nat.nth_eq_iff_of_infinite hp_inf).mpr ⟨hg_p n, hcount n⟩
    | exact (Nat.nth_eq_iff_of_infinite hp_inf).mpr ⟨hcount n, hg_p n⟩
    | exact (Nat.nth_eq_iff hp_inf).mpr ⟨hg_p n, hcount n⟩
    | exact (Nat.nth_eq_iff hp_inf).mpr ⟨hcount n, hg_p n⟩
    | exact (Nat.eq_nth_iff_of_infinite hp_inf).mpr ⟨hg_p n, hcount n⟩
    | exact (Nat.eq_nth_iff_of_infinite hp_inf).mpr ⟨hcount n, hg_p n⟩
    | exact (Nat.eq_nth_iff hp_inf).mpr ⟨hg_p n, hcount n⟩
    | exact (Nat.eq_nth_iff hp_inf).mpr ⟨hcount n, hg_p n⟩
    | simp [Nat.nth_eq_iff_of_infinite hp_inf, hg_p n, hcount n]
    | simp [Nat.nth_count_of_infinite hp_inf, hg_p n, hcount n]
  have hc : ∀ n, A047309.P17026201279636722837.a n = (g n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt, hg]
      · have hlen : ([1, 3, 4, 5, 6, 8] : List ℤ).length ≤ n := by
          simp
          omega
        have hrec : A047309.P17026201279636722837.a n =
            A047309.P17026201279636722837.a (n - 1) +
            A047309.P17026201279636722837.a (n - 5) -
            A047309.P17026201279636722837.a (n - 6) := by
          simp only [A047309.P17026201279636722837.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show n - 1 < n by omega, show n - 5 < n by omega, show n - 6 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        have hnat : g (n - 1) + g (n - 5) = g n + g (n - 6) := by
          have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases hr with h | h | h | h | h
          · have e0 : g n = 7 * (n / 5) + 1 := by simp [hg, h]
            have e1 : g (n - 1) = 7 * ((n - 1) / 5) + 6 := by simp [hg, show (n - 1) % 5 = 4 by omega]
            have e5 : g (n - 5) = 7 * ((n - 5) / 5) + 1 := by simp [hg, show (n - 5) % 5 = 0 by omega]
            have e6 : g (n - 6) = 7 * ((n - 6) / 5) + 6 := by simp [hg, show (n - 6) % 5 = 4 by omega]
            rw [e0, e1, e5, e6]
            omega
          · have e0 : g n = 7 * (n / 5) + 3 := by simp [hg, h]
            have e1 : g (n - 1) = 7 * ((n - 1) / 5) + 1 := by simp [hg, show (n - 1) % 5 = 0 by omega]
            have e5 : g (n - 5) = 7 * ((n - 5) / 5) + 3 := by simp [hg, show (n - 5) % 5 = 1 by omega]
            have e6 : g (n - 6) = 7 * ((n - 6) / 5) + 1 := by simp [hg, show (n - 6) % 5 = 0 by omega]
            rw [e0, e1, e5, e6]
            omega
          · have e0 : g n = 7 * (n / 5) + 4 := by simp [hg, h]
            have e1 : g (n - 1) = 7 * ((n - 1) / 5) + 3 := by simp [hg, show (n - 1) % 5 = 1 by omega]
            have e5 : g (n - 5) = 7 * ((n - 5) / 5) + 4 := by simp [hg, show (n - 5) % 5 = 2 by omega]
            have e6 : g (n - 6) = 7 * ((n - 6) / 5) + 3 := by simp [hg, show (n - 6) % 5 = 1 by omega]
            rw [e0, e1, e5, e6]
            omega
          · have e0 : g n = 7 * (n / 5) + 5 := by simp [hg, h]
            have e1 : g (n - 1) = 7 * ((n - 1) / 5) + 4 := by simp [hg, show (n - 1) % 5 = 2 by omega]
            have e5 : g (n - 5) = 7 * ((n - 5) / 5) + 5 := by simp [hg, show (n - 5) % 5 = 3 by omega]
            have e6 : g (n - 6) = 7 * ((n - 6) / 5) + 4 := by simp [hg, show (n - 6) % 5 = 2 by omega]
            rw [e0, e1, e5, e6]
            omega
          · have e0 : g n = 7 * (n / 5) + 6 := by simp [hg, h]
            have e1 : g (n - 1) = 7 * ((n - 1) / 5) + 5 := by simp [hg, show (n - 1) % 5 = 3 by omega]
            have e5 : g (n - 5) = 7 * ((n - 5) / 5) + 6 := by simp [hg, show (n - 5) % 5 = 4 by omega]
            have e6 : g (n - 6) = 7 * ((n - 6) / 5) + 5 := by simp [hg, show (n - 6) % 5 = 3 by omega]
            rw [e0, e1, e5, e6]
            omega
        have hcast := congrArg (fun m : ℕ => (m : ℤ)) hnat
        push_cast at hcast
        linarith
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  have hnth' : Nat.nth (fun x : ℕ => ∀ j, P11625755087919652436.f1 j ≠ (x : ℤ)) n = g n := hnth n
  simp only [P11625755087919652436.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth', A047309, hn1, hc n]
