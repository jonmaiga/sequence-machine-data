import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047361.P2465876526391463869.correct : A047361.P2465876526391463869.Spec := by
  have hfval0 : P2465876526391463869.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P2465876526391463869.f1] using h
  have hfval1 : P2465876526391463869.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P2465876526391463869.f1] using h
  have hfval2 : P2465876526391463869.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P2465876526391463869.f1] using h
  have hfval3 : P2465876526391463869.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P2465876526391463869.f1] using h
  have hfval4 : P2465876526391463869.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P2465876526391463869.f1] using h
  have hfstep5 : ∀ n, 5 ≤ n → P2465876526391463869.f1 n = P2465876526391463869.f1 (n - 4) := by
    intro n hn
    have hlen : ([0, 1, 1, 1, 4] : List ℕ).length ≤ n := by
      show 5 ≤ n
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 4] (fun n f1 => f1 (n - 4)) (n := n) hlen
    simpa [P2465876526391463869.f1, show n - 4 < n by omega] using h
  have hf_closed : ∀ n, 1 ≤ n → P2465876526391463869.f1 n = if n % 4 = 0 then 4 else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih hn
    by_cases hn5 : n < 5
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hfval1]; norm_num
      · rw [hfval2]; norm_num
      · rw [hfval3]; norm_num
      · rw [hfval4]; norm_num
    · have hn5' : 5 ≤ n := by omega
      rw [hfstep5 n hn5', ih (n - 4) (by omega) (by omega)]
      have hmod : (n - 4) % 4 = n % 4 := by omega
      rw [hmod]
  have ha_def : ∀ n, P2465876526391463869.a n = ∑ j ∈ Finset.range (n + 1), P2465876526391463869.f1 j := fun n => rfl
  have ha0 : P2465876526391463869.a 0 = 0 := by
    rw [ha_def]; simp [hfval0]
  have ha1 : P2465876526391463869.a 1 = 1 := by
    rw [ha_def]; simp [Finset.sum_range_succ, hfval0, hfval1]
  have ha2 : P2465876526391463869.a 2 = 2 := by
    rw [ha_def]; simp [Finset.sum_range_succ, hfval0, hfval1, hfval2]
  have ha3 : P2465876526391463869.a 3 = 3 := by
    rw [ha_def]; simp [Finset.sum_range_succ, hfval0, hfval1, hfval2, hfval3]
  have hfloor_small : ∀ n : ℕ, n < 4 → ⌊(n : ℚ) / 4⌋ = 0 := by
    intro n hn
    rw [Int.floor_eq_iff]
    have hnq : (n : ℚ) < 4 := by exact_mod_cast hn
    have hnn : (0 : ℚ) ≤ (n : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  have ha_step : ∀ m, P2465876526391463869.a (m + 4) = P2465876526391463869.a m + (P2465876526391463869.f1 (m + 1) + P2465876526391463869.f1 (m + 2) + P2465876526391463869.f1 (m + 3) + P2465876526391463869.f1 (m + 4)) := by
    intro m
    rw [ha_def (m + 4), ha_def m]
    simp only [Finset.sum_range_succ]
    ring
  have hP : ∀ n, (P2465876526391463869.a n : ℤ) = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · interval_cases n
      · rw [ha0, hfloor_small 0 (by norm_num)]; norm_num
      · rw [ha1, hfloor_small 1 (by norm_num)]; norm_num
      · rw [ha2, hfloor_small 2 (by norm_num)]; norm_num
      · rw [ha3, hfloor_small 3 (by norm_num)]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ihm := ih m (by omega)
      have hfloor_shift : ⌊(((m + 4) : ℕ) : ℚ) / 4⌋ = ⌊(m : ℚ) / 4⌋ + 1 := by
        have heq : (((m + 4) : ℕ) : ℚ) / 4 = (m : ℚ) / 4 + 1 := by push_cast; ring
        rw [heq, Int.floor_add_one]
      have hstep_nat := ha_step m
      have hsumf : P2465876526391463869.f1 (m + 1) + P2465876526391463869.f1 (m + 2) + P2465876526391463869.f1 (m + 3) + P2465876526391463869.f1 (m + 4) = 7 := by
        have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
          have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
          omega
        rcases hcases with hm | hm | hm | hm
        · have e1 : (m + 1) % 4 = 1 := by omega
          have e2 : (m + 2) % 4 = 2 := by omega
          have e3 : (m + 3) % 4 = 3 := by omega
          have e4 : (m + 4) % 4 = 0 := by omega
          rw [hf_closed (m + 1) (by omega), hf_closed (m + 2) (by omega), hf_closed (m + 3) (by omega), hf_closed (m + 4) (by omega)]
          norm_num [e1, e2, e3, e4]
        · have e1 : (m + 1) % 4 = 2 := by omega
          have e2 : (m + 2) % 4 = 3 := by omega
          have e3 : (m + 3) % 4 = 0 := by omega
          have e4 : (m + 4) % 4 = 1 := by omega
          rw [hf_closed (m + 1) (by omega), hf_closed (m + 2) (by omega), hf_closed (m + 3) (by omega), hf_closed (m + 4) (by omega)]
          norm_num [e1, e2, e3, e4]
        · have e1 : (m + 1) % 4 = 3 := by omega
          have e2 : (m + 2) % 4 = 0 := by omega
          have e3 : (m + 3) % 4 = 1 := by omega
          have e4 : (m + 4) % 4 = 2 := by omega
          rw [hf_closed (m + 1) (by omega), hf_closed (m + 2) (by omega), hf_closed (m + 3) (by omega), hf_closed (m + 4) (by omega)]
          norm_num [e1, e2, e3, e4]
        · have e1 : (m + 1) % 4 = 0 := by omega
          have e2 : (m + 2) % 4 = 1 := by omega
          have e3 : (m + 3) % 4 = 2 := by omega
          have e4 : (m + 4) % 4 = 3 := by omega
          rw [hf_closed (m + 1) (by omega), hf_closed (m + 2) (by omega), hf_closed (m + 3) (by omega), hf_closed (m + 4) (by omega)]
          norm_num [e1, e2, e3, e4]
      rw [hfloor_shift]
      omega
  intro n
  show (P2465876526391463869.a n : ℤ) = (n : ℤ) + 3 * ⌊(n : ℚ) / 4⌋
  exact hP n
