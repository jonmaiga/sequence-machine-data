import Prog.A143.A1435

namespace A143595.P16576405327265001170

open SequenceMachineLib

private lemma two_mul_tri_div_two (r : ℕ) : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
  have heven : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

private lemma triRow_bounds (n : ℕ) :
    triRow n * (triRow n + 1) / 2 ≤ n ∧ n < (triRow n + 1) * (triRow n + 2) / 2 := by
  set s := Nat.sqrt (8 * n + 1) with hs_def
  set r := triRow n with hr_def
  have hr : r = (s - 1) / 2 := rfl
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hlo : 2 * r + 1 ≤ s := by omega
  have hhi : s ≤ 2 * r + 2 := by omega
  have hsq_le : s * s ≤ 8 * n + 1 := Nat.sqrt_le (8 * n + 1)
  have hlt_sq : 8 * n + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * n + 1)
  have h1 : (2 * r + 1) * (2 * r + 1) ≤ s * s := Nat.mul_le_mul hlo hlo
  have h2 : (s + 1) * (s + 1) ≤ (2 * r + 3) * (2 * r + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he1 := two_mul_tri_div_two r
  have he2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := two_mul_tri_div_two (r + 1)
  constructor <;> nlinarith

private lemma triCol_le (n : ℕ) : triCol n ≤ triRow n := by
  have ⟨h1, h2⟩ := triRow_bounds n
  have he1 := two_mul_tri_div_two (triRow n)
  have he2 : 2 * ((triRow n + 1) * (triRow n + 2) / 2) = (triRow n + 1) * (triRow n + 2) :=
    two_mul_tri_div_two (triRow n + 1)
  unfold triCol
  have : triRow n * (triRow n + 1) + 2 * (triRow n + 1) = (triRow n + 1) * (triRow n + 2) := by ring
  omega

private lemma tri_decomp (n : ℕ) : n = triRow n * (triRow n + 1) / 2 + triCol n := by
  have ⟨h1, _⟩ := triRow_bounds n
  unfold triCol
  omega

private lemma triRow_eq (r c : ℕ) (hc : c ≤ r) :
    triRow (r * (r + 1) / 2 + c) = r := by
  unfold triRow
  have he := two_mul_tri_div_two r
  have hlo : (2 * r + 1) * (2 * r + 1) ≤ 8 * (r * (r + 1) / 2 + c) + 1 := by nlinarith
  have hhi : 8 * (r * (r + 1) / 2 + c) + 1 < (2 * r + 3) * (2 * r + 3) := by nlinarith
  have hs_lo : 2 * r + 1 ≤ Nat.sqrt (8 * (r * (r + 1) / 2 + c) + 1) :=
    Nat.le_sqrt.mpr hlo
  have hs_hi : Nat.sqrt (8 * (r * (r + 1) / 2 + c) + 1) < 2 * r + 3 :=
    Nat.sqrt_lt.mpr hhi
  omega

private lemma triCol_eq (r c : ℕ) (hc : c ≤ r) :
    triCol (r * (r + 1) / 2 + c) = c := by
  unfold triCol
  rw [triRow_eq r c hc]
  omega

private lemma tri_up_coords {n : ℕ} (h : triCol n < triRow n) :
    triRow (n - triRow n) = triRow n - 1 ∧ triCol (n - triRow n) = triCol n := by
  set r := triRow n
  set c := triCol n
  have hr : 1 ≤ r := by omega
  have hdec := tri_decomp n
  have he1 := two_mul_tri_div_two r
  have he2 := two_mul_tri_div_two (r - 1)
  have hsub : n - r = (r - 1) * (r - 1 + 1) / 2 + c := by
    have hstep : r - 1 + 1 = r := by omega
    rw [hstep] at he2 ⊢
    have : r * (r + 1) / 2 = (r - 1) * r / 2 + r := by
      have : 2 * (r * (r + 1) / 2) = 2 * ((r - 1) * r / 2) + 2 * r := by
        rw [he1, he2]
        zify [hr]
        ring
      omega
    change n = r * (r + 1) / 2 + c at hdec
    omega
  rw [hsub]
  exact ⟨triRow_eq (r - 1) c (by omega), triCol_eq (r - 1) c (by omega)⟩

private lemma b_formula (n : ℕ) :
    A143956.P1371318794104656067.a n =
      if triCol n = 0 then 2 * triRow n + 1 else 2 * (triRow n - triCol n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [A143956.P1371318794104656067.a, SequenceMachineLib.rec_of_lt _ _ (by simp)]
      have hr : triRow 0 = 0 := by decide
      have hc : triCol 0 = 0 := by decide
      simp [hr, hc]
    · rw [A143956.P1371318794104656067.a, SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
      have hpos_r : 1 ≤ triRow n := by
        have ⟨_, h2⟩ := triRow_bounds n
        by_contra hr0
        have : triRow n = 0 := by omega
        rw [this] at h2
        omega
      have hcle := triCol_le n
      by_cases hlt : triCol n < triRow n
      · have hsub_lt : n - triRow n < n := by omega
        have ⟨hr', hc'⟩ := tri_up_coords hlt
        simp only [triUp, hlt, ite_true, hsub_lt]
        have heq_rec : SequenceMachineLib.rec [1]
            (fun n a => 2 + if triCol n < triRow n then a (n - triRow n) else 0) (n - triRow n) =
            A143956.P1371318794104656067.a (n - triRow n) := rfl
        rw [heq_rec, ih (n - triRow n) hsub_lt, hr', hc']
        split_ifs with hc0 <;> omega
      · have hceq : triCol n = triRow n := by omega
        simp only [triUp, hlt, ite_false]
        have hr_ne : triRow n ≠ 0 := by omega
        simp [hceq, hr_ne]

private lemma rhs_formula (n : ℕ) :
    A143595 (n + 1) =
      if triCol n = 0 then (triRow n : ℤ) + 1 else 2 * ((triRow n : ℤ) - (triCol n : ℤ) + 1) := by
  have hcle := triCol_le n
  unfold A143595 A143595.P4643358724247871193.a A143593 A143593.P13769069135629193761.a
    A022998 A022998.P6062845442791183064.a A143956
  simp only [Nat.add_sub_cancel, SequenceMachineLib.memo_apply, Int.toNat_natCast]
  rw [b_formula n]
  split_ifs with hc0
  · have hmod : (2 * triRow n + 1) % 2 = 1 := by omega
    rw [hmod]
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  · have hmod : (2 * (triRow n - triCol n + 1)) % 2 = 0 := by omega
    rw [hmod]
    have hval : ((2 * (triRow n - triCol n + 1) : ℕ) : ℤ) * (2 - ((0 : ℕ) : ℤ)) =
        2 * (2 * ((triRow n : ℤ) - (triCol n : ℤ) + 1)) := by
      omega
    rw [hval]
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith

private lemma lhs_formula (n : ℕ) :
    P16576405327265001170.a n =
      if triCol n = 0 then (triRow n : ℤ) + 1 else 2 * ((triRow n : ℤ) - (triCol n : ℤ) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [P16576405327265001170.a, SequenceMachineLib.rec_of_lt _ _ (by simp)]
      have hr : triRow 0 = 0 := by decide
      have hc : triCol 0 = 0 := by decide
      simp [hr, hc]
    · rw [P16576405327265001170.a, SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
      set prev : ℕ → ℤ := fun i => if i < n then P16576405327265001170.a i else 0 with hprev_def
      have hpos : ∀ i < n, 1 ≤ prev i := by
        intro i hi
        simp only [hprev_def, hi, ite_true]
        rw [ih i hi]
        have := triCol_le i
        split_ifs <;> omega
      have hnn : ∀ i, 0 ≤ prev i := by
        intro i
        by_cases hi : i < n
        · linarith [hpos i hi]
        · simp [hprev_def, hi]
      have h_ur_nn : 0 ≤ triUpRight prev n := by
        unfold triUpRight
        split_ifs
        · exact hnn _
        · omega
      have h_inner : triAt prev 1 (triUpRight prev n + 2) = 0 := by
        unfold triAt
        have : ¬ (0 ≤ triUpRight prev n + 2 ∧ triUpRight prev n + 2 ≤ 1) := by omega
        simp [this]
      rw [show (fun i => if i < n then SequenceMachineLib.rec [1] _ i else 0) = prev from rfl]
      rw [h_inner]
      have hpos_r : 1 ≤ triRow n := by
        have ⟨_, h2⟩ := triRow_bounds n
        by_contra hr0
        have : triRow n = 0 := by omega
        rw [this] at h2
        omega
      have hcle := triCol_le n
      by_cases hc0 : triCol n = 0
      · have h_ul : triUpLeft prev n = 0 := by
          unfold triUpLeft
          simp [hc0]
        have h_at00 : triAt prev 0 0 = 1 := by
          unfold triAt
          simp only [le_refl, and_self, ite_true, Int.toNat_zero, zero_mul, Nat.zero_div,
            add_zero, hprev_def, show 0 < n by omega]
          rw [P16576405327265001170.a, SequenceMachineLib.rec_of_lt _ _ (by simp)]
          rfl
        have hlt : triCol n < triRow n := by omega
        have hsub_lt : n - triRow n < n := by omega
        have ⟨hr', hc'⟩ := tri_up_coords hlt
        simp only [h_ul, h_at00, hc0, ite_true, triUp]
        simp only [hprev_def, hsub_lt, ite_true]
        rw [ih (n - triRow n) hsub_lt, hr', hc']
        simp only [hc0, ite_true]
        omega
      · have hc_pos : 0 < triCol n := by omega
        have h_ul_lt : n - triRow n - 1 < n := by omega
        have h_ul_pos : 1 ≤ triUpLeft prev n := by
          unfold triUpLeft
          simp only [hc_pos, ite_true]
          exact hpos _ h_ul_lt
        have h_at0 : triAt prev 0 (triUpLeft prev n) = 0 := by
          unfold triAt
          have : ¬ (0 ≤ triUpLeft prev n ∧ triUpLeft prev n ≤ 0) := by omega
          simp [this]
        rw [h_at0]
        simp only [hc0, ite_false, sub_zero]
        by_cases hlt : triCol n < triRow n
        · have hsub_lt : n - triRow n < n := by omega
          have ⟨hr', hc'⟩ := tri_up_coords hlt
          simp only [triUp, hlt, ite_true, hprev_def, hsub_lt]
          rw [ih (n - triRow n) hsub_lt, hr', hc']
          simp only [hc0, ite_false]
          omega
        · have hceq : triCol n = triRow n := by omega
          simp only [triUp, hlt, ite_false]
          omega

end A143595.P16576405327265001170

theorem A143595.P16576405327265001170.correct : A143595.P16576405327265001170.Spec := by
  intro n
  rw [A143595.P16576405327265001170.lhs_formula n, A143595.P16576405327265001170.rhs_formula n]
