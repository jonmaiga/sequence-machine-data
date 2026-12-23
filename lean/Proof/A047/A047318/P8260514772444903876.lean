import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A017017(n)]` -/
theorem A047318.P8260514772444903876.correct : A047318.P8260514772444903876.Spec := by
  classical
  have hf1 : ∀ j : ℕ, P8260514772444903876.f1 j = ((7 * j + 3 : ℕ) : ℤ) := by
    intro j
    simp [P8260514772444903876.f1, A017017, A017017.P16632027915442464889.a]
  have hpred : ∀ x : ℕ, (∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 3 := by
    intro x
    simp only [hf1, Nat.cast_inj]
    constructor
    · intro h hx
      exact h (x / 7) (by omega)
    · intro h j hj
      exact h (by omega)
  let b : ℕ → ℕ := fun n => n + (n + 3) / 6
  have hb_apply : ∀ n : ℕ, b n = n + (n + 3) / 6 := fun n => rfl
  have hb_mod : ∀ n : ℕ, (b n) % 7 ≠ 3 := by
    intro n
    rw [hb_apply n]
    omega
  have hb_orig : ∀ n : ℕ, ∀ j : ℕ, P8260514772444903876.f1 j ≠ (b n : ℤ) := by
    intro n
    exact (hpred (b n)).mpr (hb_mod n)
  have hb_strict : StrictMono b := by
    intro a c hac
    rw [hb_apply a, hb_apply c]
    omega
  have hfloor : ∀ n : ℕ, ⌊(((n : ℚ) - 3) / 6)⌋ = (((n + 3) / 6 : ℕ) : ℤ) - 1 := by
    intro n
    rw [Int.floor_eq_iff]
    have hdm : 6 * ((n + 3) / 6) + (n + 3) % 6 = n + 3 := Nat.div_add_mod _ _
    have hmodlt : (n + 3) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hdmQ : (6 : ℚ) * (((n + 3) / 6 : ℕ) : ℚ) + (((n + 3) % 6 : ℕ) : ℚ) = (n : ℚ) + 3 := by
      exact_mod_cast hdm
    have hmodQ : (((n + 3) % 6 : ℕ) : ℚ) < 6 := by exact_mod_cast hmodlt
    have hmodQ0 : (0 : ℚ) ≤ (((n + 3) % 6 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    constructor
    · linarith
    · linarith
  have hnth_eq_gen : ∀ n : ℕ,
      ∀ [inst : DecidablePred (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ))],
      Nat.nth (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) n = b n := by
    intro n inst
    letI := inst
    have hcount_succ : ∀ m : ℕ,
        Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) (m + 1) =
          Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) m +
            (if (∀ j : ℕ, P8260514772444903876.f1 j ≠ (m : ℤ)) then 1 else 0) := by
      intro m
      first
        | exact Nat.count_succ
        | simp [Nat.count_succ]
    have hcount_b : ∀ k : ℕ,
        Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) (b k) = k := by
      intro k
      induction k with
      | zero => simp [hb_apply, Nat.count]
      | succ k ih =>
        by_cases hcase : (k + 3) % 6 = 5
        · have hstep : b (k + 1) = b k + 2 := by
            rw [hb_apply (k + 1), hb_apply k]
            omega
          have hmid_eq : (b k + 1) % 7 = 3 := by
            rw [hb_apply k]
            omega
          have hmid_false : ¬ (∀ j : ℕ, P8260514772444903876.f1 j ≠ ((b k + 1 : ℕ) : ℤ)) := by
            rw [hpred (b k + 1)]
            omega
          have h1 := hcount_succ (b k + 1)
          rw [if_neg hmid_false] at h1
          simp only [add_zero] at h1
          have htmp : (b k + 1) + 1 = b k + 2 := by ring
          rw [htmp] at h1
          have h2 := hcount_succ (b k)
          rw [if_pos (hb_orig k)] at h2
          rw [hstep]
          omega
        · have hstep : b (k + 1) = b k + 1 := by
            rw [hb_apply (k + 1), hb_apply k]
            omega
          have h1 := hcount_succ (b k)
          rw [if_pos (hb_orig k)] at h1
          rw [hstep]
          omega
    have hcount_mono : ∀ m d : ℕ,
        Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) m ≤
          Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) (m + d) := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : m + (d + 1) = (m + d) + 1 := by ring
        rw [hstep, hcount_succ]
        split <;> omega
    have hcount_lt : ∀ {a t : ℕ}, a < t → (∀ j : ℕ, P8260514772444903876.f1 j ≠ (a : ℤ)) →
        Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) a <
          Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) t := by
      intro a t hat ha
      obtain ⟨d, hd⟩ : ∃ d : ℕ, t = a + 1 + d := ⟨t - (a + 1), by omega⟩
      rw [hd]
      have h1 := hcount_succ a
      rw [if_pos ha] at h1
      have h2 := hcount_mono (a + 1) d
      omega
    have hinf : Set.Infinite {x : ℕ | ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)} := by
      first
        | exact Set.infinite_of_injective_forall_mem hb_strict.injective hb_orig
        | exact Set.infinite_of_injective_forall_mem hb_strict.injective (fun k => hb_orig k)
        | exact (Set.infinite_range_of_injective hb_strict.injective).mono (by rintro x ⟨k, rfl⟩; exact hb_orig k)
    have hm_p : ∀ j : ℕ, P8260514772444903876.f1 j ≠
        ((Nat.nth (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) n : ℕ) : ℤ) := by
      first
        | exact Nat.nth_mem_of_infinite hinf n
        | exact Nat.nth_mem_of_infinite hinf
        | exact Nat.nth_mem_of_infinite n hinf
    have hm_count :
        Nat.count (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ))
          (Nat.nth (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) n) = n := by
      first
        | exact Nat.count_nth_of_infinite hinf n
        | exact Nat.count_nth_of_infinite hinf
        | exact Nat.count_nth_of_infinite n hinf
        | exact Nat.count_nth hinf n
        | exact Nat.count_nth n hinf
    rcases lt_trichotomy
        (Nat.nth (fun x : ℕ => ∀ j : ℕ, P8260514772444903876.f1 j ≠ (x : ℤ)) n) (b n) with
      hlt | heq | hgt
    · have hltc := hcount_lt hlt hm_p
      rw [hm_count, hcount_b n] at hltc
      exact False.elim (lt_irrefl n hltc)
    · exact heq
    · have hgtc := hcount_lt hgt (hb_orig n)
      rw [hm_count, hcount_b n] at hgtc
      exact False.elim (lt_irrefl n hgtc)
  intro n
  have ha_eq : P8260514772444903876.a n = b n := by
    simp only [P8260514772444903876.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact @hnth_eq_gen n _
  have hRHS : A047318 (n + 1) = (b n : ℤ) := by
    have hn1 : n + 1 - 1 = n := by omega
    simp only [A047318, P2905461629642307148.a, SequenceMachineLib.memo_apply, hn1]
    rw [show (((n : ℤ) - 3 : ℚ) / 6) = (((n : ℚ) - 3) / 6) from by simp]
    rw [hfloor n, hb_apply n]
    push_cast
    omega
  rw [ha_eq]
  exact hRHS.symm
