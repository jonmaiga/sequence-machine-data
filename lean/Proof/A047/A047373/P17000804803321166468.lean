import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[7-a(n-1)]]` with `a(0)=4, a(1)=2` -/
theorem A047373.P17000804803321166468.correct : A047373.P17000804803321166468.Spec := by
  classical
  intro n
  have hf2_0 : P17000804803321166468.f2 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 2] : List ℤ)
      (fun n f2 => 7 - f2 (n - 1)) (n := 0) (by decide)
    simpa [P17000804803321166468.f2] using h
  have hf2_1 : P17000804803321166468.f2 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 2] : List ℤ)
      (fun n f2 => 7 - f2 (n - 1)) (n := 1) (by decide)
    simpa [P17000804803321166468.f2] using h
  have hf2_rec : ∀ n, P17000804803321166468.f2 (n + 2) =
      7 - P17000804803321166468.f2 (n + 1) := by
    intro n
    have hlen : ([4, 2] : List ℤ).length ≤ n + 2 := by
      have hlen2 : ([4, 2] : List ℤ).length = 2 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([4, 2] : List ℤ)
      (fun n f2 => 7 - f2 (n - 1)) (n := n + 2) hlen
    simp only [P17000804803321166468.f2]
    rw [h]
    simp [show n + 1 < n + 2 by omega]
  have hf2_add2 : ∀ n, P17000804803321166468.f2 (n + 3) =
      P17000804803321166468.f2 (n + 1) := by
    intro n
    have h1 := hf2_rec (n + 1)
    have h2 := hf2_rec n
    have e1 : n + 1 + 2 = n + 3 := by ring
    have e2 : n + 1 + 1 = n + 2 := by ring
    rw [e1, e2] at h1
    rw [h1, h2]
    ring
  have hf2_odd : ∀ m, P17000804803321166468.f2 (2 * m + 1) = 2 := by
    intro m
    induction m with
    | zero =>
      simpa using hf2_1
    | succ m ih =>
      have e : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      have h := hf2_add2 (2 * m)
      rw [e, h, ih]
  have hf2_even : ∀ m, P17000804803321166468.f2 (2 * m + 2) = 5 := by
    intro m
    induction m with
    | zero =>
      simpa [hf2_1] using hf2_rec 0
    | succ m ih =>
      have e : 2 * (m + 1) + 2 = 2 * m + 1 + 3 := by ring
      have h := hf2_add2 (2 * m + 1)
      have e3 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
      rw [e, h, e3, ih]
  have hf1_eq : ∀ n, P17000804803321166468.f1 n =
      ∑ j ∈ Finset.range (n + 1), P17000804803321166468.f2 j := by
    intro n
    simp only [P17000804803321166468.f1, SequenceMachineLib.memo_apply]
  have hf1_step : ∀ n, P17000804803321166468.f1 (n + 1) =
      P17000804803321166468.f1 n + P17000804803321166468.f2 (n + 1) := by
    intro n
    rw [hf1_eq (n + 1), hf1_eq n, Finset.sum_range_succ]
  have hf1_0 : P17000804803321166468.f1 0 = 4 := by
    rw [hf1_eq 0]
    simp [hf2_0]
  have hf1_1 : P17000804803321166468.f1 1 = 6 := by
    have h := hf1_step 0
    simpa [hf1_0, hf2_1] using h
  have hf1_pair : ∀ m, P17000804803321166468.f1 (2 * m) = 7 * (m : ℤ) + 4 ∧
      P17000804803321166468.f1 (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hf1_0
      · simpa using hf1_1
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : P17000804803321166468.f1 (2 * (m + 1)) =
          7 * ((m + 1 : ℕ) : ℤ) + 4 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        have e2 : (2 * m + 1) + 1 = 2 * m + 2 := by ring
        rw [e, hf1_step (2 * m + 1), e2, hf2_even m, ih1]
        push_cast
        ring
      refine ⟨hfirst, ?_⟩
      rw [hf1_step (2 * (m + 1)), hfirst, hf2_odd (m + 1)]
      push_cast
      ring
  have hpar : ∀ j, (∃ m, j = 2 * m) ∨ (∃ m, j = 2 * m + 1) := by
    intro j
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      exact ⟨m, by omega⟩
    · right
      exact ⟨m, by omega⟩
  have hf1_mem : ∀ x : ℕ, (∃ j, P17000804803321166468.f1 j = (x : ℤ)) ↔
      x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      rcases hpar j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [(hf1_pair m).1] at hj
        omega
      · right
        rw [(hf1_pair m).2] at hj
        omega
    · rintro (h | h)
      · refine ⟨2 * (x / 7), ?_⟩
        rw [(hf1_pair (x / 7)).1]
        omega
      · refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [(hf1_pair (x / 7)).2]
        omega
  have hpq : ∀ x : ℕ, (∀ j, P17000804803321166468.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        obtain ⟨j, hj⟩ := (hf1_mem x).mpr (Or.inl hmod)
        exact hx j hj
      · intro hmod
        obtain ⟨j, hj⟩ := (hf1_mem x).mpr (Or.inr hmod)
        exact hx j hj
    · intro hx j hj
      rcases (hf1_mem x).mp ⟨j, hj⟩ with h | h
      · exact hx.1 h
      · exact hx.2 h
  have hb_0 : P12421009453321775014.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 0) (by decide)
    simpa [P12421009453321775014.a] using h
  have hb_1 : P12421009453321775014.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 1) (by decide)
    simpa [P12421009453321775014.a] using h
  have hb_2 : P12421009453321775014.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 2) (by decide)
    simpa [P12421009453321775014.a] using h
  have hb_3 : P12421009453321775014.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 3) (by decide)
    simpa [P12421009453321775014.a] using h
  have hb_4 : P12421009453321775014.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 4) (by decide)
    simpa [P12421009453321775014.a] using h
  have hb_rec : ∀ n, P12421009453321775014.a (n + 5) =
      P12421009453321775014.a n + 7 := by
    intro n
    have hlen : ([0, 1, 2, 3, 5] : List ℕ).length ≤ n + 5 := by
      have hlen5 : ([0, 1, 2, 3, 5] : List ℕ).length = 5 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := n + 5) hlen
    simp only [P12421009453321775014.a]
    rw [h]
    simp [show n < n + 5 by omega]
  have hb_block : ∀ m, P12421009453321775014.a (5 * m) = 7 * m ∧
      P12421009453321775014.a (5 * m + 1) = 7 * m + 1 ∧
      P12421009453321775014.a (5 * m + 2) = 7 * m + 2 ∧
      P12421009453321775014.a (5 * m + 3) = 7 * m + 3 ∧
      P12421009453321775014.a (5 * m + 4) = 7 * m + 5 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hb_0, hb_1, hb_2, hb_3, hb_4]
    | succ m ih =>
      obtain ⟨h0, h1, h2, h3, h4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have e : 5 * (m + 1) = (5 * m) + 5 := by ring
        rw [e, hb_rec, h0]
        ring
      · have e : 5 * (m + 1) + 1 = (5 * m + 1) + 5 := by ring
        rw [e, hb_rec, h1]
        ring
      · have e : 5 * (m + 1) + 2 = (5 * m + 2) + 5 := by ring
        rw [e, hb_rec, h2]
        ring
      · have e : 5 * (m + 1) + 3 = (5 * m + 3) + 5 := by ring
        rw [e, hb_rec, h3]
        ring
      · have e : 5 * (m + 1) + 4 = (5 * m + 4) + 5 := by ring
        rw [e, hb_rec, h4]
        ring
  have hdecomp : ∀ n, (∃ m, n = 5 * m) ∨ (∃ m, n = 5 * m + 1) ∨
      (∃ m, n = 5 * m + 2) ∨ (∃ m, n = 5 * m + 3) ∨
      (∃ m, n = 5 * m + 4) := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
      omega
    rcases hr with hr | hr | hr | hr | hr
    · exact Or.inl ⟨n / 5, by omega⟩
    · exact Or.inr (Or.inl ⟨n / 5, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n / 5, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n / 5, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 5, by omega⟩)))
  have hb_step : ∀ n, P12421009453321775014.a n <
      P12421009453321775014.a (n + 1) := by
    intro n
    rcases hdecomp n with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(hb_block m).1, (hb_block m).2.1]
      omega
    · have e : (5 * m + 1) + 1 = 5 * m + 2 := by ring
      rw [e, (hb_block m).2.1, (hb_block m).2.2.1]
      omega
    · have e : (5 * m + 2) + 1 = 5 * m + 3 := by ring
      rw [e, (hb_block m).2.2.1, (hb_block m).2.2.2.1]
      omega
    · have e : (5 * m + 3) + 1 = 5 * m + 4 := by ring
      rw [e, (hb_block m).2.2.2.1, (hb_block m).2.2.2.2]
      omega
    · have e : (5 * m + 4) + 1 = 5 * (m + 1) := by ring
      rw [e, (hb_block m).2.2.2.2, (hb_block (m + 1)).1]
      omega
  have hb_strict : StrictMono P12421009453321775014.a :=
    strictMono_nat_of_lt_succ hb_step
  have hb_p : ∀ n, (P12421009453321775014.a n) % 7 ≠ 4 ∧
      (P12421009453321775014.a n) % 7 ≠ 6 := by
    intro n
    rcases hdecomp n with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(hb_block m).1]
      constructor <;> omega
    · rw [(hb_block m).2.1]
      constructor <;> omega
    · rw [(hb_block m).2.2.1]
      constructor <;> omega
    · rw [(hb_block m).2.2.2.1]
      constructor <;> omega
    · rw [(hb_block m).2.2.2.2]
      constructor <;> omega
  have hb_surj : ∀ x : ℕ, x % 7 ≠ 4 ∧ x % 7 ≠ 6 →
      ∃ k, P12421009453321775014.a k = x := by
    intro x hx
    obtain ⟨h4, h6⟩ := hx
    have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
      have hlt : x % 7 < 7 := Nat.mod_lt x (by decide)
      omega
    rcases hr with hr | hr | hr | hr | hr
    · refine ⟨5 * (x / 7), ?_⟩
      rw [(hb_block (x / 7)).1]
      omega
    · refine ⟨5 * (x / 7) + 1, ?_⟩
      rw [(hb_block (x / 7)).2.1]
      omega
    · refine ⟨5 * (x / 7) + 2, ?_⟩
      rw [(hb_block (x / 7)).2.2.1]
      omega
    · refine ⟨5 * (x / 7) + 3, ?_⟩
      rw [(hb_block (x / 7)).2.2.2.1]
      omega
    · refine ⟨5 * (x / 7) + 4, ?_⟩
      rw [(hb_block (x / 7)).2.2.2.2]
      omega
  have hq_inf : {x : ℕ | ∀ j, P17000804803321166468.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    show ∀ j, P17000804803321166468.f1 j ≠ ((7 * (a + 1) : ℕ) : ℤ)
    intro j hj
    rcases (hf1_mem (7 * (a + 1))).mp ⟨j, hj⟩ with h | h <;> omega
  have ha_eq : ∀ k, P17000804803321166468.a k =
      Nat.nth (fun x : ℕ => ∀ j, P17000804803321166468.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P17000804803321166468.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have ha_strict : StrictMono P17000804803321166468.a := by
    intro x y hxy
    rw [ha_eq x, ha_eq y]
    first
      | exact Nat.strictMono_nth_of_infinite hq_inf hxy
      | exact Nat.nth_strictMono_of_infinite hq_inf hxy
      | exact Nat.strictMono_nth hq_inf hxy
      | exact Nat.nth_strictMono hq_inf hxy
  have ha_p : ∀ k, (P17000804803321166468.a k) % 7 ≠ 4 ∧
      (P17000804803321166468.a k) % 7 ≠ 6 := by
    intro k
    rw [ha_eq k]
    have hmem := Nat.nth_mem_of_infinite hq_inf k
    exact (hpq _).mp hmem
  have ha_surj : ∀ x : ℕ, x % 7 ≠ 4 ∧ x % 7 ≠ 6 →
      ∃ k, P17000804803321166468.a k = x := by
    intro x hx
    have hqx : ∀ j, P17000804803321166468.f1 j ≠ (x : ℤ) := (hpq x).mpr hx
    refine ⟨Nat.count (fun x : ℕ => ∀ j,
      P17000804803321166468.f1 j ≠ (x : ℤ)) x, ?_⟩
    rw [ha_eq]
    first
      | exact Nat.nth_count_of_infinite hq_inf hqx
      | exact Nat.nth_count hq_inf hqx
      | exact Nat.nth_count hqx
  have key : ∀ n, P17000804803321166468.a n = P12421009453321775014.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_trichotomy (P17000804803321166468.a n)
        (P12421009453321775014.a n) with h | h | h
      · exfalso
        obtain ⟨k, hk⟩ := hb_surj _ (ha_p n)
        have hk_lt : k < n := by
          have hlt : P12421009453321775014.a k < P12421009453321775014.a n := by
            rw [hk]
            exact h
          exact (hb_strict.lt_iff_lt).mp hlt
        have hkn : k = n := ha_strict.injective (by rw [ih k hk_lt, hk])
        omega
      · exact h
      · exfalso
        obtain ⟨m, hm⟩ := ha_surj _ (hb_p n)
        have hm_lt : m < n := by
          have hlt : P17000804803321166468.a m < P17000804803321166468.a n := by
            rw [hm]
            exact h
          exact (ha_strict.lt_iff_lt).mp hlt
        have hlt2 : P12421009453321775014.a m < P12421009453321775014.a n :=
          hb_strict hm_lt
        have heq : P12421009453321775014.a m = P12421009453321775014.a n := by
          rw [← ih m hm_lt, hm]
        omega
  rw [key n]
  simp [A047373]
