import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[C(n, n%5)]` -/
theorem A047203.P11278072437467248277.correct : A047203.P11278072437467248277.Spec := by
  classical
  have h2 : ∀ t : ℕ, (t + 2).choose 2 * 2 = (t + 2) * (t + 1) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      show (t + 3).choose 2 * 2 = (t + 3) * (t + 2)
      have hchoose : (t + 3).choose 2 = (t + 2).choose 1 + (t + 2).choose 2 :=
        Nat.choose_succ_succ (t + 2) 1
      calc (t + 3).choose 2 * 2 = (t + 2).choose 2 * 2 + (t + 2) * 2 := by
            rw [hchoose, Nat.choose_one_right]; ring
        _ = (t + 2) * (t + 1) + (t + 2) * 2 := by rw [ih]
        _ = (t + 3) * (t + 2) := by ring
  have h3 : ∀ t : ℕ, (t + 3).choose 3 * 6 = (t + 3) * (t + 2) * (t + 1) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      show (t + 4).choose 3 * 6 = (t + 4) * (t + 3) * (t + 2)
      have hchoose : (t + 4).choose 3 = (t + 3).choose 2 + (t + 3).choose 3 :=
        Nat.choose_succ_succ (t + 3) 2
      have h2t : (t + 3).choose 2 * 2 = (t + 3) * (t + 2) := h2 (t + 1)
      calc (t + 4).choose 3 * 6 = (t + 3).choose 3 * 6 + ((t + 3).choose 2 * 2) * 3 := by
            rw [hchoose]; ring
        _ = (t + 3) * (t + 2) * (t + 1) + ((t + 3) * (t + 2)) * 3 := by rw [ih, h2t]
        _ = (t + 4) * (t + 3) * (t + 2) := by ring
  have h4 : ∀ t : ℕ, (t + 4).choose 4 * 24 = (t + 4) * (t + 3) * (t + 2) * (t + 1) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      show (t + 5).choose 4 * 24 = (t + 5) * (t + 4) * (t + 3) * (t + 2)
      have hchoose : (t + 5).choose 4 = (t + 4).choose 3 + (t + 4).choose 4 :=
        Nat.choose_succ_succ (t + 4) 3
      have h3t : (t + 4).choose 3 * 6 = (t + 4) * (t + 3) * (t + 2) := h3 (t + 1)
      calc (t + 5).choose 4 * 24 = (t + 4).choose 4 * 24 + ((t + 4).choose 3 * 6) * 4 := by
            rw [hchoose]; ring
        _ = (t + 4) * (t + 3) * (t + 2) * (t + 1) + ((t + 4) * (t + 3) * (t + 2)) * 4 := by
            rw [ih, h3t]
        _ = (t + 5) * (t + 4) * (t + 3) * (t + 2) := by ring
  have hfmod : ∀ j : ℕ, P11278072437467248277.f1 j % 5 = 1 := by
    intro j
    have hf : P11278072437467248277.f1 j = j.choose (j % 5) := by
      simp only [P11278072437467248277.f1, SequenceMachineLib.memo_apply]
    rw [hf]
    have hr : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · rw [hr]; simp
    · rw [hr, Nat.choose_one_right]; exact hr
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 5 * k + 2 := ⟨j / 5, by omega⟩
      have hj2 : j.choose 2 * 2 = j * (5 * k + 1) := by
        have htmp := h2 (5 * k)
        rw [← hk] at htmp
        exact htmp
      have hexp : j * (5 * k + 1) = 2 + 5 * (5 * (k * k) + 3 * k) := by
        rw [hk]; ring
      rw [hr]; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 5 * k + 3 := ⟨j / 5, by omega⟩
      have hj3 : j.choose 3 * 6 = j * (5 * k + 2) * (5 * k + 1) := by
        have htmp := h3 (5 * k)
        rw [← hk] at htmp
        exact htmp
      have hexp : j * (5 * k + 2) * (5 * k + 1) =
          1 + 5 * (25 * (k * k * k) + 30 * (k * k) + 11 * k + 1) := by
        rw [hk]; ring
      rw [hr]; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 5 * k + 4 := ⟨j / 5, by omega⟩
      have hj4 : j.choose 4 * 24 = j * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) := by
        have htmp := h4 (5 * k)
        rw [← hk] at htmp
        exact htmp
      have hexp : j * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) =
          4 + 5 * (125 * (k * k * k * k) + 250 * (k * k * k) + 175 * (k * k) + 50 * k + 4) := by
        rw [hk]; ring
      rw [hr]; omega
  have hp : ∀ x : ℕ, (∀ j, P11278072437467248277.f1 j ≠ x) ↔ x % 5 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h x
      simp only [P11278072437467248277.f1, SequenceMachineLib.memo_apply]
      rw [hx, Nat.choose_one_right]
    · intro hx j hj
      have hmod := hfmod j
      rw [hj] at hmod
      exact hx hmod
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P11278072437467248277.f1 j ≠ x) m =
      4 * (m / 5) + (m % 5) - (if 2 ≤ m % 5 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P11278072437467248277.f1 j ≠ m
      · rw [if_pos hm]
        have hm5 := (hp m).mp hm
        split_ifs <;> omega
      · rw [if_neg hm]
        have hm5 : m % 5 = 1 := by
          have hne : ¬ (m % 5 ≠ 1) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P11278072437467248277.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨5 * (a + 1), ?_, by omega⟩
    show ∀ j, P11278072437467248277.f1 j ≠ 5 * (a + 1)
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P11278072437467248277.f1 j ≠ x) n =
      5 * (n / 4) + (n % 4) + (if n % 4 = 0 then 0 else 1) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P11278072437467248277.f1 j ≠ x) n)] at hc
    have hmem5 := (hp _).mp hmem
    have hy5lt : Nat.nth (fun x => ∀ j, P11278072437467248277.f1 j ≠ x) n % 5 < 5 :=
      Nat.mod_lt _ (by norm_num)
    have hn4lt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hyeq := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P11278072437467248277.f1 j ≠ x) n) 5
    have hneq := Nat.div_add_mod n 4
    split_ifs at hc ⊢ <;> omega
  have hseq : ∀ n : ℕ, P9378854928714187791.a n =
      ((5 * (n / 4) + (n % 4) + (if n % 4 = 0 then 0 else 1) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · unfold P9378854928714187791.a
        rw [SequenceMachineLib.rec_of_lt _ _ (show n < ([0, 2, 3, 4, 5] : List ℤ).length from hn)]
        interval_cases n <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have key : P9378854928714187791.a n = P9378854928714187791.a (n - 1) +
            P9378854928714187791.a (n - 4) - P9378854928714187791.a (n - 5) := by
          unfold P9378854928714187791.a
          rw [SequenceMachineLib.rec_of_le _ _ (show ([0, 2, 3, 4, 5] : List ℤ).length ≤ n from hn5)]
          simp only []
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
            if_pos (show n - 5 < n by omega)]
        rw [key, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        push_cast
        split_ifs <;> omega
  intro n
  have ha : P11278072437467248277.a n =
      5 * (n / 4) + (n % 4) + (if n % 4 = 0 then 0 else 1) := by
    simp only [P11278072437467248277.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hn_th n
  rw [ha]
  exact (hseq n).symm
