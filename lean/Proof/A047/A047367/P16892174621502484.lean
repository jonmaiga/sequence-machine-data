import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[and(1, n)+2]+n]` -/
theorem A047367.P16892174621502484.correct : A047367.P16892174621502484.Spec := by
  classical
  have hland : ∀ j, Nat.land 1 j = j % 2 := by
    intro j
    simp
  have hf2 : ∀ j, P16892174621502484.f2 j = j % 2 + 2 := by
    intro j
    simp only [P16892174621502484.f2, SequenceMachineLib.memo_apply]
    rw [hland j]
  have hrec : ∀ n, P16892174621502484.f1 (n + 1) =
      P16892174621502484.f1 n + P16892174621502484.f2 (n + 1) + 1 := by
    intro n
    have h1 : P16892174621502484.f1 (n + 1) =
        (∑ j ∈ Finset.range (n + 1 + 1), P16892174621502484.f2 j) + (n + 1) := by
      simp only [P16892174621502484.f1, SequenceMachineLib.memo_apply]
    have h2 : P16892174621502484.f1 n =
        (∑ j ∈ Finset.range (n + 1), P16892174621502484.f2 j) + n := by
      simp only [P16892174621502484.f1, SequenceMachineLib.memo_apply]
    rw [h1, h2, Finset.sum_range_succ] <;> ring
  have hf2even : ∀ m, P16892174621502484.f2 (2 * m) = 2 := by
    intro m
    rw [hf2] <;> omega
  have hf2odd : ∀ m, P16892174621502484.f2 (2 * m + 1) = 3 := by
    intro m
    rw [hf2] <;> omega
  have hf1form : ∀ m, P16892174621502484.f1 (2 * m) = 7 * m + 2 ∧
      P16892174621502484.f1 (2 * m + 1) = 7 * m + 6 := by
    intro m
    induction m with
    | zero =>
      constructor <;> simp [P16892174621502484.f1, hf2, Finset.sum_range_succ]
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have step0 : P16892174621502484.f1 (2 * (m + 1)) = 7 * (m + 1) + 2 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e, hrec (2 * m + 1), ih1]
        have hf : P16892174621502484.f2 ((2 * m + 1) + 1) = 2 := by
          have e2 : (2 * m + 1) + 1 = 2 * (m + 1) := by ring
          rw [e2]
          exact hf2even (m + 1)
        rw [hf] <;> ring
      have step1 : P16892174621502484.f1 (2 * (m + 1) + 1) = 7 * (m + 1) + 6 := by
        rw [hrec (2 * (m + 1)), step0, hf2odd (m + 1)] <;> ring
      exact ⟨step0, step1⟩
  have hmem : ∀ x, (∃ j, P16892174621502484.f1 j = x) ↔ x % 7 = 2 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨m, hm | hm⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
      · rw [hm, (hf1form m).1] <;> omega
      · rw [hm, (hf1form m).2] <;> omega
    · rintro (h | h)
      · exact ⟨2 * ((x - 2) / 7), by rw [(hf1form ((x - 2) / 7)).1] <;> omega⟩
      · exact ⟨2 * ((x - 6) / 7) + 1, by rw [(hf1form ((x - 6) / 7)).2] <;> omega⟩
  have hpiff : ∀ x, (∀ j, P16892174621502484.f1 j ≠ x) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro h
        obtain ⟨j, hj⟩ := (hmem x).mpr (Or.inl h)
        exact hx j hj
      · intro h
        obtain ⟨j, hj⟩ := (hmem x).mpr (Or.inr h)
        exact hx j hj
    · intro hx j hj
      have h := (hmem x).mp ⟨j, hj⟩
      rcases h with h | h
      · exact hx.1 h
      · exact hx.2 h
  have hpb : ∀ n, ∀ j, P16892174621502484.f1 j ≠ (7 * n + 1) / 5 := by
    intro n
    rw [hpiff]
    exact ⟨by omega, by omega⟩
  have hbstrict : StrictMono fun n : ℕ => (7 * n + 1) / 5 := by
    intro a b hab
    show (7 * a + 1) / 5 < (7 * b + 1) / 5
    omega
  have hinf : {x : ℕ | ∀ j, P16892174621502484.f1 j ≠ x}.Infinite := by
    refine Set.infinite_of_injective_forall_mem hbstrict.injective ?_
    intro n
    exact hpb n
  have hcount : ∀ n, Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) ((7 * n + 1) / 5) = n := by
    intro n
    induction n with
    | zero =>
      simp [Nat.count]
    | succ n ih =>
      have hcases : (7 * (n + 1) + 1) / 5 = (7 * n + 1) / 5 + 1 ∨
          (7 * (n + 1) + 1) / 5 = (7 * n + 1) / 5 + 2 := by omega
      rcases hcases with h | h
      · rw [h, Nat.count_succ, ih, if_pos (hpb n)]
      · have h2 : (7 * (n + 1) + 1) / 5 = ((7 * n + 1) / 5 + 1) + 1 := by omega
        have hmidmod : ((7 * n + 1) / 5 + 1) % 7 = 2 ∨ ((7 * n + 1) / 5 + 1) % 7 = 6 := by
          have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases hr with hr | hr | hr | hr | hr
          · exfalso
            have hb1 : (7 * (n + 1) + 1) / 5 = (7 * n + 1) / 5 + 1 := by omega
            omega
          · left
            omega
          · exfalso
            have hb1 : (7 * (n + 1) + 1) / 5 = (7 * n + 1) / 5 + 1 := by omega
            omega
          · exfalso
            have hb1 : (7 * (n + 1) + 1) / 5 = (7 * n + 1) / 5 + 1 := by omega
            omega
          · right
            omega
        have hmid : ¬ (∀ j, P16892174621502484.f1 j ≠ (7 * n + 1) / 5 + 1) := by
          obtain ⟨j, hj⟩ := (hmem ((7 * n + 1) / 5 + 1)).mpr hmidmod
          intro hall
          exact hall j hj
        rw [h2, Nat.count_succ, Nat.count_succ, ih, if_pos (hpb n), if_neg hmid]
  have hcount_mono : ∀ a d : ℕ,
      Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) a ≤
        Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) (a + d) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have e : a + (d + 1) = (a + d) + 1 := by ring
      rw [e, Nat.count_succ]
      split_ifs <;> omega
  have hcount_lt : ∀ {a b : ℕ}, a < b → (∀ j, P16892174621502484.f1 j ≠ a) →
      Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) a <
        Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) b := by
    intro a b hab ha
    have h1 : Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) a <
        Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) (a + 1) := by
      rw [Nat.count_succ, if_pos ha] <;> omega
    have h2 : Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) (a + 1) ≤
        Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x) b := by
      have hmono := hcount_mono (a + 1) (b - (a + 1))
      rwa [show a + 1 + (b - (a + 1)) = b by omega] at hmono
    omega
  have hkey : ∀ n, Nat.nth (fun x => ∀ j, P16892174621502484.f1 j ≠ x) n = (7 * n + 1) / 5 := by
    intro n
    have htmem : ∀ j, P16892174621502484.f1 j ≠
        Nat.nth (fun x => ∀ j, P16892174621502484.f1 j ≠ x) n := by
      first
        | exact Nat.nth_mem_of_infinite hinf
        | exact Nat.nth_mem_of_infinite hinf n
        | (apply Nat.nth_mem_of_infinite; assumption)
        | (apply Nat.nth_mem_of_infinite; exact hinf)
    have htcount : Nat.count (fun x => ∀ j, P16892174621502484.f1 j ≠ x)
        (Nat.nth (fun x => ∀ j, P16892174621502484.f1 j ≠ x) n) = n := by
      first
        | exact Nat.count_nth_of_infinite hinf
        | exact Nat.count_nth_of_infinite hinf n
        | (apply Nat.count_nth_of_infinite; assumption)
        | (apply Nat.count_nth_of_infinite; exact hinf)
    rcases lt_trichotomy (Nat.nth (fun x => ∀ j, P16892174621502484.f1 j ≠ x) n) ((7 * n + 1) / 5) with hlt | heq | hgt
    · have hltc := hcount_lt hlt htmem
      rw [htcount, hcount n] at hltc
      exact absurd hltc (lt_irrefl n)
    · exact heq
    · have hltc := hcount_lt hgt (hpb n)
      rw [htcount, hcount n] at hltc
      exact absurd hltc (lt_irrefl n)
  intro n
  have ha : P16892174621502484.a n = (7 * n + 1) / 5 := by
    simp only [P16892174621502484.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hkey n
  rw [ha]
  have hfloor : ⌊(7 * (n : ℚ) + 1) / 5⌋ = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have hle : ((7 * n + 1) / 5) * 5 ≤ 7 * n + 1 := by omega
      exact_mod_cast hle
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      have hlt : 7 * n + 1 < (((7 * n + 1) / 5) + 1) * 5 := by omega
      exact_mod_cast hlt
  simp only [A047367, P229363764808022562.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
