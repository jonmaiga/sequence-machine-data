import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047354(n+1)+1]` -/
theorem A047312.P13838075753734815853.correct : A047312.P13838075753734815853.Spec := by
  classical
  have hcosper : ∀ (t : ℕ) (x : ℝ), Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
        push_cast
        rw [show x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, Real.cos_add_two_pi, ih]
  have hsinper : ∀ (t : ℕ) (x : ℝ), Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
        push_cast
        rw [show x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three] <;> ring
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi]
    ring
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi]
    ring
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℝ)) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ (m : ℝ) by positivity), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf1 : ∀ j, P13838075753734815853.f1 j = ((7 * (j / 3) + j % 3 + 1 : ℕ) : ℤ) := by
    intro j
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hreal : A047354.P2490861339891534541.a j = ((7 * (j / 3) + j % 3 : ℕ) : ℝ) := by
      have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
        have hlt : j % 3 < 3 := Nat.mod_lt j (by norm_num)
        omega
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      push_cast
      rcases hr with hr | hr | hr
      · have hj : j = 3 * (j / 3) := by omega
        have hjR : (j : ℝ) = 3 * ((j / 3 : ℕ) : ℝ) := by exact_mod_cast hj
        have hrR : ((j % 3 : ℕ) : ℝ) = 0 := by exact_mod_cast hr
        have hangle : 2 * ((j : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + ((j / 3 : ℕ) : ℝ) * (2 * Real.pi) := by rw [hjR]; ring
        have hst : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by linear_combination 2 * hs3
        rw [hangle, hcosper, hsinper, hcos23, hsin23, hst]
        linarith
      · have hj : j = 3 * (j / 3) + 1 := by omega
        have hjR : (j : ℝ) = 3 * ((j / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hj
        have hrR : ((j % 3 : ℕ) : ℝ) = 1 := by exact_mod_cast hr
        have hangle : 2 * ((j : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + ((j / 3 : ℕ) : ℝ) * (2 * Real.pi) := by rw [hjR]; ring
        have hst : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by linear_combination -2 * hs3
        rw [hangle, hcosper, hsinper, hcos43, hsin43, hst]
        linarith
      · have hj : j = 3 * (j / 3) + 2 := by omega
        have hjR : (j : ℝ) = 3 * ((j / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hj
        have hrR : ((j % 3 : ℕ) : ℝ) = 2 := by exact_mod_cast hr
        have hangle : 2 * ((j : ℝ) + 1) * Real.pi / 3 = 0 + (((j / 3 : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) := by rw [hjR]; push_cast; ring
        rw [hangle, hcosper, hsinper, Real.cos_zero, Real.sin_zero]
        linarith
    simp only [P13838075753734815853.f1, SequenceMachineLib.memo_apply, A047354, Nat.add_sub_cancel]
    rw [hreal, hround]
    push_cast
    ring
  have hp : ∀ x : ℕ, (∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) ↔ x % 7 = 0 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      by_contra hc
      simp only [not_or] at hc
      have hbad : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 := by
        have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
        omega
      rcases hbad with hx | hx | hx
      · apply h (3 * (x / 7))
        rw [hf1]
        exact_mod_cast (show 7 * ((3 * (x / 7)) / 3) + ((3 * (x / 7)) % 3) + 1 = x by omega)
      · apply h (3 * (x / 7) + 1)
        rw [hf1]
        exact_mod_cast (show 7 * ((3 * (x / 7) + 1) / 3) + ((3 * (x / 7) + 1) % 3) + 1 = x by omega)
      · apply h (3 * (x / 7) + 2)
        rw [hf1]
        exact_mod_cast (show 7 * ((3 * (x / 7) + 2) / 3) + ((3 * (x / 7) + 2) % 3) + 1 = x by omega)
    · intro h j hj
      rw [hf1] at hj
      have hnat : 7 * (j / 3) + j % 3 + 1 = x := by exact_mod_cast hj
      have hr3 : j % 3 < 3 := Nat.mod_lt j (by norm_num)
      have hxmod : x % 7 = j % 3 + 1 := by omega
      rcases h with h | h | h | h <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) m = 4 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 ≤ 4 then 1 else m % 7 - 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hm : (∀ j, P13838075753734815853.f1 j ≠ (m : ℤ))
        · rw [if_pos hm]
          have hm7 : m % 7 = 0 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := (hp m).mp hm
          split_ifs <;> omega
        · rw [if_neg hm]
          have hm7 : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 := by
            have hnot : ¬ (m % 7 = 0 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6) := fun hh => hm ((hp m).mpr hh)
            have hlt : m % 7 < 7 := Nat.mod_lt m (by norm_num)
            omega
          split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), (hp _).mpr (Or.inl (by omega)), by omega⟩
  have hnth : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) n = 7 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 3) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    have hmem7 : Nat.nth (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) n % 7 = 0 ∨ Nat.nth (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) n % 7 = 4 ∨ Nat.nth (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) n % 7 = 5 ∨ Nat.nth (fun x => ∀ j, P13838075753734815853.f1 j ≠ (x : ℤ)) n % 7 = 6 := (hp _).mp hmem
    split_ifs at hc ⊢ <;> omega
  have hbF : ∀ n : ℕ, P2553062006577992457.a n = ((7 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 3) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        by_cases hn : n < 5
        · have hb0 : P2553062006577992457.a n = [0, 4, 5, 6, 7][n] := SequenceMachineLib.rec_of_lt _ _ (show n < ([0, 4, 5, 6, 7] : List ℤ).length by simp; exact hn)
          rw [hb0]
          interval_cases n <;> simp <;> norm_num
        · have hn5 : 5 ≤ n := by omega
          have hbrec : P2553062006577992457.a n = P2553062006577992457.a (n - 1) + P2553062006577992457.a (n - 4) - P2553062006577992457.a (n - 5) := by
            have h2 : P2553062006577992457.a n = (if n - 1 < n then P2553062006577992457.a (n - 1) else 0) + (if n - 4 < n then P2553062006577992457.a (n - 4) else 0) - (if n - 5 < n then P2553062006577992457.a (n - 5) else 0) := SequenceMachineLib.rec_of_le ([0, 4, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show ([0, 4, 5, 6, 7] : List ℤ).length ≤ n by simp; omega)
            rw [h2, if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega), if_pos (show n - 5 < n by omega)]
          rw [hbrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
          push_cast
          split_ifs <;> omega
  intro n
  have ha : P13838075753734815853.a n = 7 * (n / 4) + (if n % 4 = 0 then 0 else n % 4 + 3) := by
    simp only [P13838075753734815853.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  rw [ha]
  simp only [A047312, Nat.add_sub_cancel]
  rw [hbF n]
