import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[floor(lcm(7, n)/2)]` -/
theorem A047317.P15356967195550227418.correct : A047317.P15356967195550227418.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P15356967195550227418.f1 j = ⌊(Nat.lcm 7 j : ℚ) / 2⌋ := by
    intro j
    simp only [P15356967195550227418.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P15356967195550227418.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 0 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx0
        obtain ⟨q, hq⟩ : ∃ q, x = 7 * q := by
          refine ⟨x / 7, ?_⟩
          have hh := Nat.div_add_mod x 7
          rw [hx0] at hh
          omega
        apply h (2 * x)
        have hlcm : Nat.lcm 7 (2 * x) = 2 * x := by
          apply Nat.dvd_antisymm
          · apply Nat.lcm_dvd
            · use 2 * q
              rw [hq]
              ring
            · exact dvd_refl _
          · exact Nat.dvd_lcm_right 7 (2 * x)
        rw [hf1 (2 * x), hlcm, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · intro hx3
        obtain ⟨q, hq⟩ : ∃ q, x = 7 * q + 3 := by
          refine ⟨x / 7, ?_⟩
          have hh := Nat.div_add_mod x 7
          rw [hx3] at hh
          omega
        apply h (2 * x + 1)
        have hlcm : Nat.lcm 7 (2 * x + 1) = 2 * x + 1 := by
          apply Nat.dvd_antisymm
          · apply Nat.lcm_dvd
            · use 2 * q + 1
              rw [hq]
              ring
            · exact dvd_refl _
          · exact Nat.dvd_lcm_right 7 (2 * x + 1)
        rw [hf1 (2 * x + 1), hlcm, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
    · intro hx j hj
      obtain ⟨hx0, hx3⟩ := hx
      rw [hf1 j] at hj
      obtain ⟨s, hs⟩ := Nat.dvd_lcm_left 7 j
      have hle1 : (x : ℚ) ≤ (Nat.lcm 7 j : ℚ) / 2 := by
        have h := Int.floor_le ((Nat.lcm 7 j : ℚ) / 2)
        rw [hj] at h
        exact_mod_cast h
      have hle2 : (Nat.lcm 7 j : ℚ) / 2 < (x : ℚ) + 1 := by
        have h := Int.lt_floor_add_one ((Nat.lcm 7 j : ℚ) / 2)
        rw [hj] at h
        exact_mod_cast h
      rw [hs] at hle1 hle2
      push_cast at hle1 hle2
      have h1n : 2 * x ≤ 7 * s := by
        have hq : (2 * (x : ℚ)) ≤ 7 * (s : ℚ) := by linarith
        exact_mod_cast hq
      have h2n : 7 * s < 2 * x + 2 := by
        have hq : (7 * (s : ℚ)) < 2 * (x : ℚ) + 2 := by linarith
        exact_mod_cast hq
      have hcase : 7 * s = 2 * x ∨ 7 * s = 2 * x + 1 := by omega
      obtain ⟨q, r, hrlt, hxr⟩ : ∃ q r, r < 7 ∧ x = 7 * q + r := by
        refine ⟨x / 7, x % 7, Nat.mod_lt x (by norm_num), ?_⟩
        have hh := Nat.div_add_mod x 7
        omega
      have hr0 : r ≠ 0 := by
        intro hr
        apply hx0
        omega
      have hr3 : r ≠ 3 := by
        intro hr
        apply hx3
        omega
      rcases hcase with hc | hc <;> rw [hxr] at hc <;> omega
  have ha_eq : ∀ k : ℕ, P15356967195550227418.a k =
      Nat.nth (fun x => ∀ j, P15356967195550227418.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P15356967195550227418.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hcount_add : ∀ m : ℕ, Nat.count (fun x => ∀ j, P15356967195550227418.f1 j ≠ (x : ℤ)) m +
      (m + 6) / 7 + (m + 3) / 7 = m := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      by_cases h0 : m % 7 = 0
      · have hnot : ¬ ∀ j, P15356967195550227418.f1 j ≠ (m : ℤ) :=
          fun hp => ((hp_iff m).mp hp).1 h0
        obtain ⟨q, hq⟩ : ∃ q, m = 7 * q := by
          refine ⟨m / 7, ?_⟩
          have hh := Nat.div_add_mod m 7
          rw [h0] at hh
          omega
        rw [Nat.count_succ, if_neg hnot]
        subst hq
        omega
      · by_cases h3 : m % 7 = 3
        · have hnot : ¬ ∀ j, P15356967195550227418.f1 j ≠ (m : ℤ) :=
            fun hp => ((hp_iff m).mp hp).2 h3
          obtain ⟨q, hq⟩ : ∃ q, m = 7 * q + 3 := by
            refine ⟨m / 7, ?_⟩
            have hh := Nat.div_add_mod m 7
            rw [h3] at hh
            omega
          rw [Nat.count_succ, if_neg hnot]
          subst hq
          omega
        · have hpm : ∀ j, P15356967195550227418.f1 j ≠ (m : ℤ) :=
            (hp_iff m).mpr ⟨h0, h3⟩
          obtain ⟨q, r, hrlt, hmr⟩ : ∃ q r, r < 7 ∧ m = 7 * q + r := by
            refine ⟨m / 7, m % 7, Nat.mod_lt m (by norm_num), ?_⟩
            have hh := Nat.div_add_mod m 7
            omega
          have hr0 : r ≠ 0 := by
            intro hr
            apply h0
            omega
          have hr3 : r ≠ 3 := by
            intro hr
            apply h3
            omega
          rw [Nat.count_succ, if_pos hpm]
          subst hmr
          omega
  obtain ⟨q5, r5, hr5lt, hn5eq⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), ?_⟩
    have hh := Nat.div_add_mod n 5
    omega
  have hn5 : n / 5 = q5 := by omega
  have hnr : n % 5 = r5 := by omega
  have hpC : ∀ j, P15356967195550227418.f1 j ≠
      ((7 * (n / 5) + n % 5 + 1 + (n % 5 + 2) / 4 : ℕ) : ℤ) := by
    apply (hp_iff _).mpr
    rw [hn5, hnr]
    interval_cases r5 <;> omega
  have hcountC : Nat.count (fun x => ∀ j, P15356967195550227418.f1 j ≠ (x : ℤ))
      (7 * (n / 5) + n % 5 + 1 + (n % 5 + 2) / 4) = n := by
    have h := hcount_add (7 * (n / 5) + n % 5 + 1 + (n % 5 + 2) / 4)
    rw [hn5, hnr] at h
    rw [hn5, hnr]
    interval_cases r5 <;> omega
  have hnth : Nat.nth (fun x => ∀ j, P15356967195550227418.f1 j ≠ (x : ℤ)) n =
      7 * (n / 5) + n % 5 + 1 + (n % 5 + 2) / 4 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P15356967195550227418.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hEshift : ∀ k : ℕ,
      7 * ((k + 5) / 5) + (k + 5) % 5 + 1 + ((k + 5) % 5 + 2) / 4 =
        (7 * (k / 5) + k % 5 + 1 + (k % 5 + 2) / 4) + 7 := by
    intro k
    have hd : (k + 5) / 5 = k / 5 + 1 := by omega
    have hm : (k + 5) % 5 = k % 5 := by omega
    rw [hd, hm]
    ring
  have hrec : ∀ k : ℕ, A047317.P6404990749782166978.a k =
      ((7 * (k / 5) + k % 5 + 1 + (k % 5 + 2) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [A047317.P6404990749782166978.a, SequenceMachineLib.rec_of_lt]
      · have hk6 : 6 ≤ k := by omega
        have hstep : A047317.P6404990749782166978.a k =
            A047317.P6404990749782166978.a (k - 1) +
              A047317.P6404990749782166978.a (k - 5) -
              A047317.P6404990749782166978.a (k - 6) := by
          have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 5, 6, 8]
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
            (show [(1 : ℤ), 2, 4, 5, 6, 8].length ≤ k by simp; omega)
          have h1 : k - 1 < k := by omega
          have h5 : k - 5 < k := by omega
          have h6 : k - 6 < k := by omega
          simp only [A047317.P6404990749782166978.a]
          rw [h]
          simp [h1, h5, h6]
        rw [hstep, IH (k - 1) (by omega), IH (k - 5) (by omega), IH (k - 6) (by omega)]
        have hs5 : 7 * (k / 5) + k % 5 + 1 + (k % 5 + 2) / 4 =
            (7 * ((k - 5) / 5) + (k - 5) % 5 + 1 + ((k - 5) % 5 + 2) / 4) + 7 := by
          have h := hEshift (k - 5)
          rwa [show k - 5 + 5 = k by omega] at h
        have hs6 : 7 * ((k - 1) / 5) + (k - 1) % 5 + 1 + ((k - 1) % 5 + 2) / 4 =
            (7 * ((k - 6) / 5) + (k - 6) % 5 + 1 + ((k - 6) % 5 + 2) / 4) + 7 := by
          have h := hEshift (k - 6)
          rwa [show k - 6 + 5 = k - 1 by omega] at h
        have hs5z : ((7 * (k / 5) + k % 5 + 1 + (k % 5 + 2) / 4 : ℕ) : ℤ) =
            ((7 * ((k - 5) / 5) + (k - 5) % 5 + 1 + ((k - 5) % 5 + 2) / 4 : ℕ) : ℤ) + 7 := by
          exact_mod_cast hs5
        have hs6z : ((7 * ((k - 1) / 5) + (k - 1) % 5 + 1 + ((k - 1) % 5 + 2) / 4 : ℕ) : ℤ) =
            ((7 * ((k - 6) / 5) + (k - 6) % 5 + 1 + ((k - 6) % 5 + 2) / 4 : ℕ) : ℤ) + 7 := by
          exact_mod_cast hs6
        linarith
  have htarget : A047317 (n + 1) = A047317.P6404990749782166978.a n := by
    simp [A047317]
  rw [ha_eq n, hnth, htarget, hrec n]
