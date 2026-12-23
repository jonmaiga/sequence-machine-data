import Prog.A339.A3399

namespace A339916.P7721946883895120870

private theorem a131572_formula :
    ∀ n : ℕ, A131572.P9577111679709135137.a n = if n = 0 then 0 else 2 ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [A131572.P9577111679709135137.a, SequenceMachineLib.rec_of_lt _ _ (by decide)]
      rfl
    | succ k =>
      cases k with
      | zero =>
        rw [A131572.P9577111679709135137.a, SequenceMachineLib.rec_of_lt _ _ (by decide)]
        rfl
      | succ m =>
        cases m with
        | zero =>
          rw [A131572.P9577111679709135137.a, SequenceMachineLib.rec_of_lt _ _ (by decide)]
          rfl
        | succ r =>
          rw [A131572.P9577111679709135137.a, SequenceMachineLib.rec_of_le _ _ (by simp)]
          simp only [show r + 1 + 1 + 1 - 2 = r + 1 by omega, show r + 1 < r + 1 + 1 + 1 by omega,
            ↓reduceIte, show r + 1 + 1 + 1 ≠ 0 by omega]
          have hih := ih (r + 1) (by omega)
          simp only [A131572.P9577111679709135137.a, show r + 1 ≠ 0 by omega, ↓reduceIte] at hih
          rw [hih, show (r + 1 + 1 + 1) / 2 = (r + 1) / 2 + 1 by omega, pow_succ, mul_comm]

private theorem a131575_formula (d : ℕ) (hd : 1 ≤ d) :
    A131575 d = if d % 2 = 1 then (2 ^ (d / 2) : ℤ) else 0 := by
  simp only [A131575, A131575.P55044588801403838.a, SequenceMachineLib.memo_apply, A131572]
  rw [a131572_formula (d + 1), a131572_formula d]
  have hd0 : d ≠ 0 := by omega
  have hd1 : d + 1 ≠ 0 := by omega
  simp only [hd0, hd1, ↓reduceIte]
  split_ifs with h
  · rw [show (d + 1) / 2 = d / 2 + 1 by omega]
    push_cast
    rw [pow_succ]
    ring
  · rw [show (d + 1) / 2 = d / 2 by omega, sub_self]

private def g (m : ℕ) : ℕ :=
  ∑ d ∈ (m + 1).divisors.filter (fun d => d % 2 = 1), 2 ^ (d / 2)

private theorem f1_eq_g (m : ℕ) :
    A339916.P17032178087067500628.f1 m = (g m : ℤ) := by
  simp only [A339916.P17032178087067500628.f1, A339916.P17032178087067500628.f2,
    SequenceMachineLib.memo_apply, g, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [a131575_formula d hd_pos]

private theorem g_odd (k : ℕ) : g (2 * k + 1) = g k := by
  simp only [g]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hd, hodd⟩
    have hcop : Nat.Coprime d 2 := by
      rw [Nat.coprime_two_right]
      exact Nat.odd_iff.mpr hodd
    have hd' : d ∣ 2 * (k + 1) := by rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact ⟨hcop.dvd_of_dvd_mul_left hd', hodd⟩
  · rintro ⟨hd, hodd⟩
    refine ⟨?_, hodd⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact dvd_mul_of_dvd_right hd 2

private theorem g_lt_of_lt_even {n l : ℕ} (hl : l < 2 * n) : g l < g (2 * n) := by
  have hlower : 2 ^ n ≤ g (2 * n) := by
    have hmem : 2 * n + 1 ∈ (2 * n + 1).divisors.filter (fun d => d % 2 = 1) := by
      simp only [Finset.mem_filter, Nat.mem_divisors, dvd_refl, ne_eq, true_and]
      omega
    have hle := Finset.single_le_sum (f := fun d => 2 ^ (d / 2)) (fun _ _ => Nat.zero_le _) hmem
    simpa [g, show (2 * n + 1) / 2 = n by omega] using hle
  have hupper : g l < 2 ^ n := by
    let S := (l + 1).divisors.filter (fun d => d % 2 = 1)
    have hsum_eq : g l = ∑ k ∈ S.image (· / 2), 2 ^ k := by
      rw [g, Finset.sum_image]
      intro a ha b hb hab
      have ha' : a % 2 = 1 := (Finset.mem_filter.mp ha).2
      have hb' : b % 2 = 1 := (Finset.mem_filter.mp hb).2
      dsimp at hab
      omega
    have hsub : S.image (· / 2) ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
      rw [Finset.mem_range]
      have ⟨hd_div, hd_odd⟩ := Finset.mem_filter.mp hd
      have hd_le : d ≤ l + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd_div)
      omega
    have hgeom : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
      clear hlower hsum_eq hsub S hl
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    calc g l = ∑ k ∈ S.image (· / 2), 2 ^ k := hsum_eq
      _ ≤ ∑ k ∈ Finset.range n, 2 ^ k := Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ n := hgeom
  omega

private theorem record_iff_even (j : ℕ) :
    (∀ l < j, A339916.P17032178087067500628.f1 l < A339916.P17032178087067500628.f1 j) ↔
      j % 2 = 0 := by
  simp only [f1_eq_g, Nat.cast_lt]
  constructor
  · intro h
    by_contra hodd
    have hj : j = 2 * (j / 2) + 1 := by omega
    have hlt := h (j / 2) (by omega)
    have hodd_eq := g_odd (j / 2)
    rw [← hj] at hodd_eq
    rw [hodd_eq] at hlt
    exact lt_irrefl _ hlt
  · intro heven l hl
    rw [show j = 2 * (j / 2) by omega] at hl ⊢
    exact g_lt_of_lt_even hl

private theorem nth_even (n : ℕ) : Nat.nth (fun j => j % 2 = 0) n = 2 * n := by
  have hcount : ∀ m, Nat.count (fun j => j % 2 = 0) (2 * m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
      simp [show 2 * m % 2 = 0 by omega]
  have h := Nat.nth_count (p := fun j => j % 2 = 0) (n := 2 * n) (by omega)
  rwa [hcount n] at h

private theorem mod_eq_half_of_dvd_two_mul_add_one {n d : ℕ} (hd : d ∣ 2 * n + 1) :
    n % d = d / 2 := by
  rcases hd with ⟨q, hq⟩
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ d := by omega
    have : 2 ∣ 2 * n + 1 := dvd_trans h2 ⟨q, hq⟩
    omega
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have : 2 ∣ 2 * n + 1 := hq ▸ dvd_mul_of_dvd_right h2 d
    omega
  have hdecomp : n = d * (q / 2) + d / 2 := by
    have : d = 2 * (d / 2) + 1 := by omega
    have : q = 2 * (q / 2) + 1 := by omega
    nlinarith
  rw [hdecomp, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

end A339916.P7721946883895120870

theorem A339916.P7721946883895120870.correct : A339916.P7721946883895120870.Spec := by
  open A339916.P7721946883895120870 in
  intro n
  simp only [A339916.P7721946883895120870.a, A339916.P7721946883895120870.f1,
    A339916, A339916.P17032178087067500628.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  have hp : (fun j => ∀ l < j, A339916.P17032178087067500628.f1 l < A339916.P17032178087067500628.f1 j) =
      (fun j => j % 2 = 0) := funext fun j => propext (record_iff_even j)
  rw [hp, nth_even, f1_eq_g, g]
  have hfilt : (2 * n + 1).divisors.filter (fun d => d % 2 = 1) = (2 * n + 1).divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    rcases Nat.dvd_of_mem_divisors hd with ⟨q, hq⟩
    by_contra h
    have h2 : 2 ∣ d := by omega
    have : 2 ∣ 2 * n + 1 := dvd_trans h2 ⟨q, hq⟩
    omega
  rw [hfilt]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mod_eq_half_of_dvd_two_mul_add_one (Nat.dvd_of_mem_divisors hd)]
