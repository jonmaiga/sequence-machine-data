import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[floor(n/2)+xor(1, 3*n)+1]` -/
theorem A047314.P4404335582065373249.correct : A047314.P4404335582065373249.Spec := by
  intro n
  classical
  have hf_even : ∀ m : ℕ, P4404335582065373249.f1 (2 * m) = 7 * (m : ℤ) + 2 := by
    intro m
    have hx : Nat.xor 1 (3 * (2 * m)) = 6 * m + 1 := by
      have hc : Nat.xor 1 (3 * (2 * m)) = Nat.xor (3 * (2 * m)) 1 := Nat.xor_comm _ _
      have h : Nat.xor (3 * (2 * m)) 1 = 3 * (2 * m) + 1 := by
        first
        | omega
        | exact Nat.xor_one_of_even ⟨3 * m, by ring⟩
        | exact Nat.xor_one_of_even (n := 3 * (2 * m)) ⟨3 * m, by ring⟩
        | (rw [Nat.xor_comm]
           exact Nat.xor_one_of_even ⟨3 * m, by ring⟩)
      rw [hc, h]
      ring
    have hfloor : ⌊(((2 * m : ℕ) : ℚ) / 2)⌋ = (m : ℤ) := by
      have hcast : (((2 * m : ℕ) : ℚ) / 2) = (m : ℚ) := by
        push_cast
        ring
      rw [hcast]
      exact Int.floor_natCast m
    simp only [P4404335582065373249.f1, SequenceMachineLib.memo_apply]
    rw [hx, hfloor]
    push_cast
    ring
  have hf_odd : ∀ m : ℕ, P4404335582065373249.f1 (2 * m + 1) = 7 * (m : ℤ) + 3 := by
    intro m
    have hx : Nat.xor 1 (3 * (2 * m + 1)) = 6 * m + 2 := by
      have hc : Nat.xor 1 (3 * (2 * m + 1)) = Nat.xor (3 * (2 * m + 1)) 1 := Nat.xor_comm _ _
      have h : Nat.xor (3 * (2 * m + 1)) 1 = 3 * (2 * m + 1) - 1 := by
        first
        | omega
        | exact Nat.xor_one_of_odd ⟨3 * m + 1, by ring⟩
        | exact Nat.xor_one_of_odd (n := 3 * (2 * m + 1)) ⟨3 * m + 1, by ring⟩
        | exact Nat.xor_one_of_odd ⟨3 * m + 1, by ring⟩ (by omega)
        | (rw [Nat.xor_comm]
           exact Nat.xor_one_of_odd ⟨3 * m + 1, by ring⟩)
      rw [hc, h]
      omega
    have hfloor : ⌊(((2 * m + 1 : ℕ) : ℚ) / 2)⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P4404335582065373249.f1, SequenceMachineLib.memo_apply]
    rw [hx, hfloor]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, (∀ j, P4404335582065373249.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf_even]
        have hx_eq : x = 7 * (x / 7) + 2 := by omega
        exact_mod_cast hx_eq.symm
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf_odd]
        have hx_eq : x = 7 * (x / 7) + 3 := by omega
        exact_mod_cast hx_eq.symm
    · intro hx j hj
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hjm : m + m = 2 * m := by ring
        rw [hjm, hf_even] at hj
        have hx_eq : x = 7 * m + 2 := by exact_mod_cast hj.symm
        apply hx.1
        omega
      · rw [hf_odd] at hj
        have hx_eq : x = 7 * m + 3 := by exact_mod_cast hj.symm
        apply hx.2
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P4404335582065373249.f1 j ≠ (x : ℤ)) m =
      m - ((m + 4) / 7 + (m + 3) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hbad : m % 7 = 2 ∨ m % 7 = 3
      · have hpm : ¬ (∀ j, P4404335582065373249.f1 j ≠ (m : ℤ)) := by
          intro hp
          have hc := (hp_iff m).mp hp
          rcases hbad with hb | hb
          · exact hc.1 hb
          · exact hc.2 hb
        rw [if_neg hpm]
        rcases hbad with hb | hb <;> omega
      · have hp : ∀ j, P4404335582065373249.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr ⟨fun hb => hbad (Or.inl hb), fun hb => hbad (Or.inr hb)⟩
        rw [if_pos hp]
        omega
  have hc_mod : ∀ k : ℕ, (k + 2 * ((k + 3) / 5)) % 7 ≠ 2 ∧
      (k + 2 * ((k + 3) / 5)) % 7 ≠ 3 := by
    intro k
    obtain ⟨q, r, hn, hr⟩ : ∃ q r, k = 5 * q + r ∧ r < 5 :=
      ⟨k / 5, k % 5, by omega, Nat.mod_lt _ (by norm_num)⟩
    subst hn
    interval_cases r <;> constructor <;> omega
  have hcount_c : ∀ k : ℕ, Nat.count (fun x => ∀ j, P4404335582065373249.f1 j ≠ (x : ℤ))
      (k + 2 * ((k + 3) / 5)) = k := by
    intro k
    rw [hcount]
    obtain ⟨q, r, hn, hr⟩ : ∃ q r, k = 5 * q + r ∧ r < 5 :=
      ⟨k / 5, k % 5, by omega, Nat.mod_lt _ (by norm_num)⟩
    subst hn
    interval_cases r <;> omega
  have hpC : ∀ j, P4404335582065373249.f1 j ≠
      ((n + 2 * ((n + 3) / 5) : ℕ) : ℤ) := (hp_iff _).mpr (hc_mod n)
  have hnth : Nat.nth (fun x => ∀ j, P4404335582065373249.f1 j ≠ (x : ℤ)) n =
      n + 2 * ((n + 3) / 5) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P4404335582065373249.f1 j ≠ (x : ℤ)) hpC
    rw [hcount_c n] at h
    exact h
  have ha_eq : ∀ k : ℕ, P4404335582065373249.a k =
      Nat.nth (fun x => ∀ j, P4404335582065373249.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P4404335582065373249.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hb0 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, List.getD]
  have hb1 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0]
  have hb2 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3, hb4]
  have key_bound : ∀ N k : ℕ, k < N →
      SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
        ([1, -1, 0, 0, 0, -1, 1] : List ℤ) k =
        ((k + 2 * ((k + 3) / 5) : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero =>
      intro k hk
      omega
    | succ N IH =>
      intro k hk
      by_cases hk6 : 6 ≤ k
      · have hnumlen : ([0, 1, 3, 1, 1, 1] : List ℤ).length ≤ k := by
          show 6 ≤ k
          exact hk6
        have hdenlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 1 := by
          show 7 ≤ k + 1
          omega
        have hrec := SequenceMachineLib.ogf_eq_lags ([0, 1, 3, 1, 1, 1] : List ℤ)
          ([1, -1, 0, 0, 0, -1, 1] : List ℤ) k hnumlen hdenlen
        norm_num [Finset.sum_range_succ, List.getD] at hrec
        have e1 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
            ([1, -1, 0, 0, 0, -1, 1] : List ℤ) (k - 1) =
            ((k - 1 + 2 * ((k - 1 + 3) / 5) : ℕ) : ℤ) := IH (k - 1) (by omega)
        have e5 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
            ([1, -1, 0, 0, 0, -1, 1] : List ℤ) (k - 5) =
            ((k - 5 + 2 * ((k - 5 + 3) / 5) : ℕ) : ℤ) := IH (k - 5) (by omega)
        have e6 : SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
            ([1, -1, 0, 0, 0, -1, 1] : List ℤ) (k - 6) =
            ((k - 6 + 2 * ((k - 6 + 3) / 5) : ℕ) : ℤ) := IH (k - 6) (by omega)
        rw [e1, e5, e6] at hrec
        rw [hrec]
        omega
      · have hk6' : k < 6 := by omega
        interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
  have key : ∀ k : ℕ, SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) k =
      ((k + 2 * ((k + 3) / 5) : ℕ) : ℤ) := by
    intro k
    exact key_bound (k + 1) k (by omega)
  have hR : A047314 (n + 1) = SequenceMachineLib.ogf ([0, 1, 3, 1, 1, 1] : List ℤ)
      ([1, -1, 0, 0, 0, -1, 1] : List ℤ) n := by
    simp [A047314, P876396491960630630.a, SequenceMachineLib.memo_apply]
  rw [ha_eq n, hnth, hR, key n]
