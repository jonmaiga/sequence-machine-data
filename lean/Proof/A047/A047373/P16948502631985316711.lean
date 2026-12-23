import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=4, a(1)=6` -/
theorem A047373.P16948502631985316711.correct : A047373.P16948502631985316711.Spec := by
  classical
  have hf1_0 : P16948502631985316711.f1 0 = 4 :=
    SequenceMachineLib.rec_of_lt [4, 6] (fun n f1 => 7 + f1 (n - 2)) (by decide)
  have hf1_1 : P16948502631985316711.f1 1 = 6 :=
    SequenceMachineLib.rec_of_lt [4, 6] (fun n f1 => 7 + f1 (n - 2)) (by decide)
  have hf1_rec : ∀ n, P16948502631985316711.f1 (n + 2) = P16948502631985316711.f1 n + 7 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [4, 6] (fun n f1 => 7 + f1 (n - 2)) (n := n + 2) (Nat.le_add_left 2 n)
    show SequenceMachineLib.rec [4, 6] (fun n f1 => 7 + f1 (n - 2)) (n + 2) =
      SequenceMachineLib.rec [4, 6] (fun n f1 => 7 + f1 (n - 2)) n + 7
    rw [h]
    show 7 + (if n < n + 2 then SequenceMachineLib.rec [4, 6] (fun n f1 => 7 + f1 (n - 2)) n else 0) =
      SequenceMachineLib.rec [4, 6] (fun n f1 => 7 + f1 (n - 2)) n + 7
    rw [if_pos (by omega)]
    omega
  have hf1_even : ∀ q, P16948502631985316711.f1 (2 * q) = 4 + 7 * q := by
    intro q
    induction q with
    | zero => exact hf1_0
    | succ q ih =>
      have harg : 2 * (q + 1) = 2 * q + 2 := by ring
      rw [harg, hf1_rec, ih]
      ring
  have hf1_odd : ∀ q, P16948502631985316711.f1 (2 * q + 1) = 6 + 7 * q := by
    intro q
    induction q with
    | zero => exact hf1_1
    | succ q ih =>
      have harg : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by ring
      rw [harg, hf1_rec, ih]
      ring
  have hf1_mod : ∀ j, P16948502631985316711.f1 j % 7 = 4 ∨ P16948502631985316711.f1 j % 7 = 6 := by
    intro j
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ j = 2 * q + r :=
      ⟨j / 2, j % 2, Nat.mod_lt j (by norm_num), by omega⟩
    interval_cases r
    · left
      show P16948502631985316711.f1 (2 * q) % 7 = 4
      rw [hf1_even q]
      omega
    · right
      rw [hf1_odd q]
      omega
  have hf1_mem_mod : ∀ x, x % 7 = 4 ∨ x % 7 = 6 → ∃ j, P16948502631985316711.f1 j = x := by
    intro x hx
    rcases hx with h | h
    · refine ⟨2 * (x / 7), ?_⟩
      rw [hf1_even]
      omega
    · refine ⟨2 * (x / 7) + 1, ?_⟩
      rw [hf1_odd]
      omega
  have hp_iff : ∀ x, (∀ j, P16948502631985316711.f1 j ≠ x) ↔ x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · intro hmod
        obtain ⟨j, hj⟩ := hf1_mem_mod x (Or.inl hmod)
        exact hp j hj
      · intro hmod
        obtain ⟨j, hj⟩ := hf1_mem_mod x (Or.inr hmod)
        exact hp j hj
    · intro hmod j hjx
      have hm := hf1_mod j
      rw [hjx] at hm
      rcases hm with hm | hm
      · exact hmod.1 hm
      · exact hmod.2 hm
  have hb0 : P12421009453321775014.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (by decide)
  have hb1 : P12421009453321775014.a 1 = 1 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (by decide)
  have hb2 : P12421009453321775014.a 2 = 2 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (by decide)
  have hb3 : P12421009453321775014.a 3 = 3 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (by decide)
  have hb4 : P12421009453321775014.a 4 = 5 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (by decide)
  have hb_rec : ∀ n, P12421009453321775014.a (n + 5) = P12421009453321775014.a n + 7 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := n + 5) (Nat.le_add_left 5 n)
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n + 5) =
      SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) n + 7
    rw [h]
    show (if n < n + 5 then SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) n else 0) + 7 =
      SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) n + 7
    rw [if_pos (by omega)]
  have hb_formula : ∀ q r, P12421009453321775014.a (5 * q + r) = P12421009453321775014.a r + 7 * q := by
    intro q
    induction q with
    | zero =>
      intro r
      simp
    | succ q ih =>
      intro r
      have harg : 5 * (q + 1) + r = (5 * q + r) + 5 := by ring
      rw [harg, hb_rec, ih r]
      ring
  have hb5_0 : ∀ q, P12421009453321775014.a (5 * q) = 7 * q := by
    intro q
    have h := hb_formula q 0
    simpa [hb0] using h
  have hb5_1 : ∀ q, P12421009453321775014.a (5 * q + 1) = 1 + 7 * q := by
    intro q
    have h := hb_formula q 1
    simpa [hb1] using h
  have hb5_2 : ∀ q, P12421009453321775014.a (5 * q + 2) = 2 + 7 * q := by
    intro q
    have h := hb_formula q 2
    simpa [hb2] using h
  have hb5_3 : ∀ q, P12421009453321775014.a (5 * q + 3) = 3 + 7 * q := by
    intro q
    have h := hb_formula q 3
    simpa [hb3] using h
  have hb5_4 : ∀ q, P12421009453321775014.a (5 * q + 4) = 5 + 7 * q := by
    intro q
    have h := hb_formula q 4
    simpa [hb4] using h
  have hb_surj_mod : ∀ x, x % 7 ≠ 4 → x % 7 ≠ 6 → ∃ n, P12421009453321775014.a n = x := by
    intro x h4 h6
    have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      omega
    rcases hcases with h | h | h | h | h
    · refine ⟨5 * (x / 7), ?_⟩
      rw [hb5_0]
      omega
    · refine ⟨5 * (x / 7) + 1, ?_⟩
      rw [hb5_1]
      omega
    · refine ⟨5 * (x / 7) + 2, ?_⟩
      rw [hb5_2]
      omega
    · refine ⟨5 * (x / 7) + 3, ?_⟩
      rw [hb5_3]
      omega
    · refine ⟨5 * (x / 7) + 4, ?_⟩
      rw [hb5_4]
      omega
  have hp_b : ∀ n, ∀ j, P16948502631985316711.f1 j ≠ P12421009453321775014.a n := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
      ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
    interval_cases r
    · refine (hp_iff _).mpr ?_
      show P12421009453321775014.a (5 * q) % 7 ≠ 4 ∧ P12421009453321775014.a (5 * q) % 7 ≠ 6
      rw [hb5_0 q]
      constructor <;> omega
    · refine (hp_iff _).mpr ?_
      rw [hb5_1 q]
      constructor <;> omega
    · refine (hp_iff _).mpr ?_
      rw [hb5_2 q]
      constructor <;> omega
    · refine (hp_iff _).mpr ?_
      rw [hb5_3 q]
      constructor <;> omega
    · refine (hp_iff _).mpr ?_
      rw [hb5_4 q]
      constructor <;> omega
  have hb_succ : ∀ n, P12421009453321775014.a n < P12421009453321775014.a (n + 1) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
      ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
    interval_cases r
    · show P12421009453321775014.a (5 * q) < P12421009453321775014.a (5 * q + 1)
      rw [hb5_0 q, hb5_1 q]
      omega
    · show P12421009453321775014.a (5 * q + 1) < P12421009453321775014.a (5 * q + 2)
      rw [hb5_1 q, hb5_2 q]
      omega
    · show P12421009453321775014.a (5 * q + 2) < P12421009453321775014.a (5 * q + 3)
      rw [hb5_2 q, hb5_3 q]
      omega
    · show P12421009453321775014.a (5 * q + 3) < P12421009453321775014.a (5 * q + 4)
      rw [hb5_3 q, hb5_4 q]
      omega
    · have harg : 5 * q + 4 + 1 = 5 * (q + 1) := by ring
      rw [harg, hb5_0 (q + 1), hb5_4 q]
      omega
  have hb_strict : StrictMono P12421009453321775014.a :=
    strictMono_nat_of_lt_succ hb_succ
  have hcount : ∀ n, Nat.count (fun x => ∀ j, P16948502631985316711.f1 j ≠ x) (P12421009453321775014.a n) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hset : Finset.filter (fun x => ∀ j, P16948502631985316711.f1 j ≠ x) (Finset.range (P12421009453321775014.a n)) =
        Finset.image P12421009453321775014.a (Finset.range n) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hp⟩
        obtain ⟨k, hk⟩ := hb_surj_mod x ((hp_iff x).mp hp).1 ((hp_iff x).mp hp).2
        refine ⟨k, ?_, hk⟩
        by_contra hnot
        push_neg at hnot
        have hle := hb_strict.monotone hnot
        omega
      · rintro ⟨k, hklt, rfl⟩
        exact ⟨hb_strict hklt, hp_b k⟩
    rw [hset, Finset.card_image_of_injective _ hb_strict.injective, Finset.card_range]
  have hmain : ∀ n, P16948502631985316711.a n = P12421009453321775014.a n := by
    intro n
    have hnat : Nat.nth (fun x => ∀ j, P16948502631985316711.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P16948502631985316711.f1 j ≠ x) (P12421009453321775014.a n)) =
        P12421009453321775014.a n :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnat
    have ha : P16948502631985316711.a n =
        Nat.nth (fun x => ∀ j, P16948502631985316711.f1 j ≠ x) n := by
      simp [P16948502631985316711.a, SequenceMachineLib.nth_eq]
    rw [ha, hnat]
  show ∀ n, (P16948502631985316711.a n : ℤ) = (P12421009453321775014.a n : ℤ)
  intro n
  exact_mod_cast hmain n
