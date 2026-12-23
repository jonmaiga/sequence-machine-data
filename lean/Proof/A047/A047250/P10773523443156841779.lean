import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[6-a(n-1)]]` with `a(0)=1, a(1)=1` -/
theorem A047250.P10773523443156841779.correct : A047250.P10773523443156841779.Spec := by
  intro n
  classical
  have hf2_0 : P10773523443156841779.f2 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := 0) (by decide)
    simpa [P10773523443156841779.f2] using h
  have hf2_1 : P10773523443156841779.f2 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := 1) (by decide)
    simpa [P10773523443156841779.f2] using h
  have hf2_rec : ∀ n, P10773523443156841779.f2 (n + 2) =
      6 - P10773523443156841779.f2 (n + 1) := by
    intro n
    have hlen : ([1, 1] : List ℤ).length ≤ n + 2 := by
      rw [show ([1, 1] : List ℤ).length = 2 from rfl]; omega
    have h := SequenceMachineLib.rec_of_le ([1, 1] : List ℤ)
      (fun n f2 => 6 - f2 (n - 1)) (n := n + 2) hlen
    simp only [P10773523443156841779.f2]
    rw [h]
    simp [show n + 1 < n + 2 by omega]
  have hf2_vals : ∀ k, P10773523443156841779.f2 (2 * k + 1) = 1 ∧
      P10773523443156841779.f2 (2 * k + 2) = 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hf2_1, ?_⟩
      have h := hf2_rec 0
      simpa [hf2_1] using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hodd : P10773523443156841779.f2 (2 * (k + 1) + 1) = 1 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hf2_rec (2 * k + 1),
          show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih2]; norm_num
      have heven : P10773523443156841779.f2 (2 * (k + 1) + 2) = 5 := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, hf2_rec (2 * k + 2),
          show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, hodd]; norm_num
      exact ⟨hodd, heven⟩
  have hf1_eq : ∀ n, P10773523443156841779.f1 n =
      ∑ j ∈ Finset.range (n + 1), P10773523443156841779.f2 j := by
    intro n
    simp only [P10773523443156841779.f1, SequenceMachineLib.memo_apply]
  have hf1_step : ∀ n, P10773523443156841779.f1 (n + 1) =
      P10773523443156841779.f1 n + P10773523443156841779.f2 (n + 1) := by
    intro n
    rw [hf1_eq (n + 1), hf1_eq n, Finset.sum_range_succ]
  have hf1_zero : P10773523443156841779.f1 0 = 1 := by
    rw [hf1_eq 0]; simp [hf2_0]
  have hf1_vals : ∀ k, P10773523443156841779.f1 (2 * k) = ((6 * k + 1 : ℕ) : ℤ) ∧
      P10773523443156841779.f1 (2 * k + 1) = ((6 * k + 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hf1_zero, ?_⟩
      simpa [hf1_zero, hf2_1] using hf1_step 0
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P10773523443156841779.f1 (2 * (k + 1)) =
          ((6 * (k + 1) + 1 : ℕ) : ℤ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hf1_step (2 * k + 1),
          show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih1, (hf2_vals k).2]
        push_cast; ring
      have hodd : P10773523443156841779.f1 (2 * (k + 1) + 1) =
          ((6 * (k + 1) + 2 : ℕ) : ℤ) := by
        rw [hf1_step (2 * (k + 1)), heven, (hf2_vals (k + 1)).1]
        push_cast; ring
      exact ⟨heven, hodd⟩
  have hp_iff : ∀ x : ℕ, (∀ j, P10773523443156841779.f1 j ≠ (x : ℤ)) ↔
      ¬ (x % 6 = 1 ∨ x % 6 = 2) := by
    intro x
    constructor
    · intro hx hc
      rcases hc with hc | hc
      · apply hx (2 * (x / 6))
        rw [(hf1_vals (x / 6)).1]
        have hxeq : x = 6 * (x / 6) + 1 := by omega
        exact_mod_cast hxeq.symm
      · apply hx (2 * (x / 6) + 1)
        rw [(hf1_vals (x / 6)).2]
        have hxeq : x = 6 * (x / 6) + 2 := by omega
        exact_mod_cast hxeq.symm
    · intro hx j hj
      obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · apply hx; left
        rw [hk, (hf1_vals k).1] at hj
        have hxeq : x = 6 * k + 1 := by exact_mod_cast hj.symm
        omega
      · apply hx; right
        rw [hk, (hf1_vals k).2] at hj
        have hxeq : x = 6 * k + 2 := by exact_mod_cast hj.symm
        omega
  have hb_0 : P17730186097441094621.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P17730186097441094621.a] using h
  have hb_1 : P17730186097441094621.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P17730186097441094621.a] using h
  have hb_2 : P17730186097441094621.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P17730186097441094621.a] using h
  have hb_3 : P17730186097441094621.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P17730186097441094621.a] using h
  have hb_step4 : ∀ n, P17730186097441094621.a (n + 4) =
      P17730186097441094621.a n + 6 := by
    intro n
    have hlen : ([0, 3, 4, 5] : List ℕ).length ≤ n + 4 := by
      rw [show ([0, 3, 4, 5] : List ℕ).length = 4 from rfl]; omega
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := n + 4) hlen
    simp only [P17730186097441094621.a]
    rw [h]
    simp [show n < n + 4 by omega]
  have hb_block : ∀ k, P17730186097441094621.a (4 * k) = 6 * k ∧
      P17730186097441094621.a (4 * k + 1) = 6 * k + 3 ∧
      P17730186097441094621.a (4 * k + 2) = 6 * k + 4 ∧
      P17730186097441094621.a (4 * k + 3) = 6 * k + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hb_0, hb_1, hb_2, hb_3]
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k + 1) = 4 * k + 4 by ring, hb_step4 (4 * k), ih0]; ring
      · rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring,
          hb_step4 (4 * k + 1), ih1]; ring
      · rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by ring,
          hb_step4 (4 * k + 2), ih2]; ring
      · rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring,
          hb_step4 (4 * k + 3), ih3]; ring
  have hb_succ_lt : ∀ n, P17730186097441094621.a n <
      P17730186097441094621.a (n + 1) := by
    intro n
    obtain ⟨k, hk | hk | hk | hk⟩ :
        ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
      ⟨n / 4, by omega⟩
    · rw [hk, (hb_block k).1, (hb_block k).2.1]; omega
    · rw [hk, (hb_block k).2.1, show 4 * k + 1 + 1 = 4 * k + 2 by ring,
        (hb_block k).2.2.1]; omega
    · rw [hk, (hb_block k).2.2.1, show 4 * k + 2 + 1 = 4 * k + 3 by ring,
        (hb_block k).2.2.2]; omega
    · rw [hk, (hb_block k).2.2.2, show 4 * k + 3 + 1 = 4 * (k + 1) by ring,
        (hb_block (k + 1)).1]; omega
  have hb_strict : StrictMono P17730186097441094621.a :=
    strictMono_nat_of_lt_succ hb_succ_lt
  have hb_inj : Function.Injective P17730186097441094621.a := hb_strict.injective
  have hp_b : ∀ n, ∀ j, P10773523443156841779.f1 j ≠
      ((P17730186097441094621.a n : ℕ) : ℤ) := by
    intro n
    rw [hp_iff (P17730186097441094621.a n)]
    obtain ⟨k, hk | hk | hk | hk⟩ :
        ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
      ⟨n / 4, by omega⟩
    · rw [hk, (hb_block k).1]; omega
    · rw [hk, (hb_block k).2.1]; omega
    · rw [hk, (hb_block k).2.2.1]; omega
    · rw [hk, (hb_block k).2.2.2]; omega
  have hb_surj : ∀ x : ℕ, (∀ j, P10773523443156841779.f1 j ≠ (x : ℤ)) →
      ∃ i, P17730186097441094621.a i = x := by
    intro x hx
    have hxmod := (hp_iff x).mp hx
    have hlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
    have hcases : x % 6 = 0 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases hcases with hc | hc | hc | hc
    · refine ⟨4 * (x / 6), ?_⟩
      rw [(hb_block (x / 6)).1]; omega
    · refine ⟨4 * (x / 6) + 1, ?_⟩
      rw [(hb_block (x / 6)).2.1]; omega
    · refine ⟨4 * (x / 6) + 2, ?_⟩
      rw [(hb_block (x / 6)).2.2.1]; omega
    · refine ⟨4 * (x / 6) + 3, ?_⟩
      rw [(hb_block (x / 6)).2.2.2]; omega
  have hinf : ({x : ℕ | ∀ j,
      P10773523443156841779.f1 j ≠ (x : ℤ)} : Set ℕ).Infinite := by
    have hrange : (Set.range P17730186097441094621.a).Infinite :=
      Set.infinite_range_of_injective hb_inj
    apply hrange.mono
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact hp_b i
  have hfilter : ∀ k, Finset.filter (fun x : ℕ => ∀ j,
        P10773523443156841779.f1 j ≠ (x : ℤ))
        (Finset.range (P17730186097441094621.a k)) =
      (Finset.range k).image P17730186097441094621.a := by
    intro k
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxlt, hpx⟩
      obtain ⟨i, hi⟩ := hb_surj x hpx
      refine ⟨i, ?_, hi⟩
      by_contra hik
      push Not at hik
      have hle : P17730186097441094621.a k ≤ P17730186097441094621.a i :=
        hb_strict.monotone hik
      have hlt2 : P17730186097441094621.a i < P17730186097441094621.a k := by
        rw [hi]; exact hxlt
      omega
    · rintro ⟨i, hik, rfl⟩
      exact ⟨hb_strict hik, hp_b i⟩
  have hcount : ∀ k, Nat.count (fun x : ℕ => ∀ j,
        P10773523443156841779.f1 j ≠ (x : ℤ))
        (P17730186097441094621.a k) = k := by
    intro k
    rw [Nat.count_eq_card_filter_range, hfilter k,
      Finset.card_image_of_injective _ hb_inj, Finset.card_range]
  have hnth_eq : ∀ k, Nat.nth (fun x : ℕ => ∀ j,
        P10773523443156841779.f1 j ≠ (x : ℤ)) k =
      P17730186097441094621.a k := by
    intro k
    have hpBk := hp_b k
    have hstep : Nat.nth (fun x : ℕ => ∀ j,
          P10773523443156841779.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j,
          P10773523443156841779.f1 j ≠ (x : ℤ))
          (P17730186097441094621.a k)) = P17730186097441094621.a k := by
      apply Nat.nth_count <;> assumption
    rw [hcount k] at hstep
    exact hstep
  have ha : P10773523443156841779.a n = P17730186097441094621.a n := by
    have h1 : P10773523443156841779.a n = Nat.nth (fun x : ℕ => ∀ j,
        P10773523443156841779.f1 j ≠ (x : ℤ)) n := by
      simp only [P10773523443156841779.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
    rw [h1, hnth_eq n]
  rw [ha]
  simp [A047250]
