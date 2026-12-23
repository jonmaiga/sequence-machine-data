import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047346(n+1)]` -/
theorem A047332.P10983199375653628689.correct : A047332.P10983199375653628689.Spec := by
  intro n
  classical
  have hb0 : P15799004001134296057.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 0) (by decide)
  have hb1 : P15799004001134296057.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 1) (by decide)
  have hb2 : P15799004001134296057.a 2 = 3 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 2) (by decide)
  have hb3 : P15799004001134296057.a 3 = 5 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 3) (by decide)
  have hb4 : P15799004001134296057.a 4 = 6 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 4) (by decide)
  have hb_def : ∀ k : ℕ, P15799004001134296057.a k =
      SequenceMachineLib.rec ([0, 2, 3, 5, 6] : List ℕ)
        (fun n a => a (n - 5) + 7) k := fun k => rfl
  have hb_step : ∀ n : ℕ, 5 ≤ n → P15799004001134296057.a n =
      P15799004001134296057.a (n - 5) + 7 := by
    intro n hn
    have hlen : ([0, 2, 3, 5, 6] : List ℕ).length ≤ n := by
      simpa using hn
    rw [hb_def n, SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (by omega : n - 5 < n), ← hb_def (n - 5)]
  have hb_step5 : ∀ m : ℕ, P15799004001134296057.a (m + 5) =
      P15799004001134296057.a m + 7 := by
    intro m
    have h := hb_step (m + 5) (by omega)
    rwa [Nat.add_sub_cancel] at h
  have hb_closed : ∀ q : ℕ, P15799004001134296057.a (5 * q) = 7 * q ∧
      P15799004001134296057.a (5 * q + 1) = 7 * q + 2 ∧
      P15799004001134296057.a (5 * q + 2) = 7 * q + 3 ∧
      P15799004001134296057.a (5 * q + 3) = 7 * q + 5 ∧
      P15799004001134296057.a (5 * q + 4) = 7 * q + 6 := by
    intro q
    induction q with
    | zero =>
        simp only [mul_zero, add_zero, zero_add]
        exact ⟨hb0, hb1, hb2, hb3, hb4⟩
    | succ q ih =>
        obtain ⟨h0, h1, h2, h3, h4⟩ := ih
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have e : 5 * (q + 1) = 5 * q + 5 := by ring
          rw [e, hb_step5, h0]; ring
        · have e : 5 * (q + 1) + 1 = 5 * q + 1 + 5 := by ring
          rw [e, hb_step5, h1]; ring
        · have e : 5 * (q + 1) + 2 = 5 * q + 2 + 5 := by ring
          rw [e, hb_step5, h2]; ring
        · have e : 5 * (q + 1) + 3 = 5 * q + 3 + 5 := by ring
          rw [e, hb_step5, h3]; ring
        · have e : 5 * (q + 1) + 4 = 5 * q + 4 + 5 := by ring
          rw [e, hb_step5, h4]; ring
  have hf_even : ∀ t : ℕ, P10983199375653628689.f1 (2 * t) =
      7 * (t : ℤ) + 1 := by
    intro t
    simp only [P10983199375653628689.f1, A047346,
      A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf_odd : ∀ t : ℕ, P10983199375653628689.f1 (2 * t + 1) =
      7 * (t : ℤ) + 4 := by
    intro t
    simp only [P10983199375653628689.f1, A047346,
      A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf_iff : ∀ x : ℕ, (∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 1 ∧ x % 7 ≠ 4 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf_even]
        have hxeq : x = 7 * (x / 7) + 1 := by omega
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf_odd]
        have hxeq : x = 7 * (x / 7) + 4 := by omega
        omega
    · intro hmod j hj
      have hpar : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hpar with hpar | hpar
      · rw [hpar, hf_even] at hj
        have hxeq : x = 7 * (j / 2) + 1 := by omega
        apply hmod.1
        omega
      · rw [hpar, hf_odd] at hj
        have hxeq : x = 7 * (j / 2) + 4 := by omega
        apply hmod.2
        omega
  have hb_rep : ∀ k : ℕ, ∃ q r : ℕ, r < 5 ∧ k = 5 * q + r := by
    intro k
    exact ⟨k / 5, k % 5, by omega, by omega⟩
  have hb_p : ∀ k j : ℕ, P10983199375653628689.f1 j ≠
      (P15799004001134296057.a k : ℤ) := by
    intro k j
    have hmod : P15799004001134296057.a k % 7 ≠ 1 ∧
        P15799004001134296057.a k % 7 ≠ 4 := by
      obtain ⟨q, r, hr, hk⟩ := hb_rep k
      interval_cases r
      · rw [hk]
        simp only [add_zero]
        rw [(hb_closed q).1]
        constructor <;> omega
      · rw [hk, (hb_closed q).2.1]
        constructor <;> omega
      · rw [hk, (hb_closed q).2.2.1]
        constructor <;> omega
      · rw [hk, (hb_closed q).2.2.2.1]
        constructor <;> omega
      · rw [hk, (hb_closed q).2.2.2.2]
        constructor <;> omega
    exact ((hf_iff _).mpr hmod) j
  have hb_of_p : ∀ x : ℕ, (∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) →
      ∃ k : ℕ, P15799004001134296057.a k = x := by
    intro x hx
    obtain ⟨h1, h4⟩ := (hf_iff x).mp hx
    obtain ⟨q, r, hr, hxeq⟩ : ∃ q r : ℕ, r < 7 ∧ x = 7 * q + r :=
      ⟨x / 7, x % 7, by omega, by omega⟩
    interval_cases r
    · exact ⟨5 * q, by simp [hxeq, (hb_closed q).1]⟩
    · exact absurd (by omega : x % 7 = 1) h1
    · exact ⟨5 * q + 1, by simp [hxeq, (hb_closed q).2.1]⟩
    · exact ⟨5 * q + 2, by simp [hxeq, (hb_closed q).2.2.1]⟩
    · exact absurd (by omega : x % 7 = 4) h4
    · exact ⟨5 * q + 3, by simp [hxeq, (hb_closed q).2.2.2.1]⟩
    · exact ⟨5 * q + 4, by simp [hxeq, (hb_closed q).2.2.2.2]⟩
  have hb_succ : ∀ k : ℕ, P15799004001134296057.a k <
      P15799004001134296057.a (k + 1) := by
    intro k
    obtain ⟨q, r, hr, hk⟩ := hb_rep k
    interval_cases r
    · rw [hk]
      simp only [add_zero]
      rw [(hb_closed q).1, (hb_closed q).2.1]
      omega
    · rw [hk]
      have e : 5 * q + 1 + 1 = 5 * q + 2 := by ring
      rw [e, (hb_closed q).2.1, (hb_closed q).2.2.1]
      omega
    · rw [hk]
      have e : 5 * q + 2 + 1 = 5 * q + 3 := by ring
      rw [e, (hb_closed q).2.2.1, (hb_closed q).2.2.2.1]
      omega
    · rw [hk]
      have e : 5 * q + 3 + 1 = 5 * q + 4 := by ring
      rw [e, (hb_closed q).2.2.2.1, (hb_closed q).2.2.2.2]
      omega
    · rw [hk]
      have e : 5 * q + 4 + 1 = 5 * (q + 1) := by ring
      rw [e, (hb_closed q).2.2.2.2, (hb_closed (q + 1)).1]
      omega
  have hb_strict : StrictMono P15799004001134296057.a :=
    strictMono_nat_of_lt_succ hb_succ
  have count_lt : ∀ {x y : ℕ},
      (∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) → x < y →
      Nat.count (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) x <
        Nat.count (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) y := by
    intro x y hx hxy
    have hsub : Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range x) ⊆ Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range y) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
      exact ⟨lt_trans hz.1 hxy, hz.2⟩
    have hne : Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range x) ≠ Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range y) := by
      intro heq
      have hxmem : x ∈ Finset.filter
          (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
          (Finset.range y) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hxy, hx⟩
      rw [← heq] at hxmem
      simp only [Finset.mem_filter, Finset.mem_range] at hxmem
      exact Nat.lt_irrefl x hxmem.1
    have hss : Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range x) ⊂ Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_lt_card hss
  have hcount_b : ∀ k : ℕ, Nat.count
      (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
      (P15799004001134296057.a k) = k := by
    intro k
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter
        (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
        (Finset.range (P15799004001134296057.a k)) =
        Finset.image P15799004001134296057.a (Finset.range k) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hz
        obtain ⟨m, hm⟩ := hb_of_p z hz.2
        refine ⟨m, ?_, hm⟩
        have hlt : P15799004001134296057.a m <
            P15799004001134296057.a k := by
          rw [hm]; exact hz.1
        by_contra hle
        push_neg at hle
        have hmono := hb_strict.monotone hle
        omega
      · intro hz
        obtain ⟨m, hm_lt, hm_eq⟩ := hz
        rw [← hm_eq]
        exact ⟨hb_strict hm_lt, hb_p m⟩
    rw [hfilter, Finset.card_image_of_injective _ hb_strict.injective,
      Finset.card_range]
  have hInf : Set.Infinite
      {x : ℕ | ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)} := by
    have hsub : Set.range P15799004001134296057.a ⊆
        {x : ℕ | ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)} := by
      intro x hx
      obtain ⟨m, rfl⟩ := hx
      exact hb_p m
    exact (Set.infinite_range_of_injective hb_strict.injective).mono hsub
  have hcount_nth : Nat.count
      (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ))
      (Nat.nth (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) n) = n :=
    Nat.count_nth_of_infinite hInf n
  have hnth_p : ∀ j : ℕ, P10983199375653628689.f1 j ≠
      ((Nat.nth (fun x : ℕ => ∀ j : ℕ,
        P10983199375653628689.f1 j ≠ (x : ℤ)) n : ℕ) : ℤ) :=
    Nat.nth_mem_of_infinite hInf n
  have heq : Nat.nth (fun x : ℕ => ∀ j : ℕ,
      P10983199375653628689.f1 j ≠ (x : ℤ)) n =
      P15799004001134296057.a n := by
    rcases lt_trichotomy
      (Nat.nth (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) n)
      (P15799004001134296057.a n) with h | h | h
    · exfalso
      have hc := count_lt hnth_p h
      rw [hcount_nth, hcount_b n] at hc
      exact Nat.lt_irrefl n hc
    · exact h
    · exfalso
      have hc := count_lt (hb_p n) h
      rw [hcount_nth, hcount_b n] at hc
      exact Nat.lt_irrefl n hc
  have ha : P10983199375653628689.a n =
      Nat.nth (fun x : ℕ => ∀ j : ℕ, P10983199375653628689.f1 j ≠ (x : ℤ)) n := by
    simp only [P10983199375653628689.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  rw [ha, heq]
  simp [A047332]
