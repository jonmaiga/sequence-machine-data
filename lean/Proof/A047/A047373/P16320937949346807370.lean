import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047389(n+1)+1]` -/
theorem A047373.P16320937949346807370.correct : A047373.P16320937949346807370.Spec := by
  classical
  have hBrec : ∀ n : ℕ, 1 ≤ n → A047389.P16483093251833599779.a n = (7 * (n + 1) : ℤ) - A047389.P16483093251833599779.a (n - 1) - 6 := by
    intro n hn
    have hlen : ([3] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([3] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) hlen
    have hlt : n - 1 < n := by omega
    simp [hlt] at h
    simpa [A047389.P16483093251833599779.a] using h
  have hB0 : A047389.P16483093251833599779.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by decide)
    first
      | exact h
      | simpa [A047389.P16483093251833599779.a] using h
  have hBform : ∀ k : ℕ, A047389.P16483093251833599779.a (2 * k) = 7 * (k : ℤ) + 3 ∧ A047389.P16483093251833599779.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hB0]
      · have h1 := hBrec 1 (by omega)
        rw [show (1 : ℕ) - 1 = 0 by omega, hB0] at h1
        norm_num at h1
        norm_num
        exact h1
    | succ k ih =>
      obtain ⟨ihEven, ihOdd⟩ := ih
      have heven : A047389.P16483093251833599779.a (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have hrec := hBrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ihOdd] at hrec
        rw [hrec]
        push_cast
        ring
      have hodd : A047389.P16483093251833599779.a (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have hrec := hBrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, heven] at hrec
        rw [hrec]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hCrec : ∀ n : ℕ, 5 ≤ n → P12421009453321775014.a n = P12421009453321775014.a (n - 5) + 7 := by
    intro n hn
    have hlen : ([0, 1, 2, 3, 5] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) hlen
    have hlt : n - 5 < n := by omega
    simp [hlt] at h
    simpa [A047373.P12421009453321775014.a] using h
  have hC0 : P12421009453321775014.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := 0) (by decide)
    first
      | exact h
      | simpa [A047373.P12421009453321775014.a] using h
  have hC1 : P12421009453321775014.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := 1) (by decide)
    first
      | exact h
      | simpa [A047373.P12421009453321775014.a] using h
  have hC2 : P12421009453321775014.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := 2) (by decide)
    first
      | exact h
      | simpa [A047373.P12421009453321775014.a] using h
  have hC3 : P12421009453321775014.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := 3) (by decide)
    first
      | exact h
      | simpa [A047373.P12421009453321775014.a] using h
  have hC4 : P12421009453321775014.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ) (fun n a => a (n - 5) + 7) (n := 4) (by decide)
    first
      | exact h
      | simpa [A047373.P12421009453321775014.a] using h
  have hCform : ∀ k : ℕ, P12421009453321775014.a (5 * k) = 7 * k ∧ P12421009453321775014.a (5 * k + 1) = 7 * k + 1 ∧ P12421009453321775014.a (5 * k + 2) = 7 * k + 2 ∧ P12421009453321775014.a (5 * k + 3) = 7 * k + 3 ∧ P12421009453321775014.a (5 * k + 4) = 7 * k + 5 := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hC0], by simp [hC1], by simp [hC2], by simp [hC3], by simp [hC4]⟩
    | succ k ih =>
      obtain ⟨i0, i1, i2, i3, i4⟩ := ih
      have e0 : P12421009453321775014.a (5 * (k + 1)) = 7 * (k + 1) := by
        have hrec := hCrec (5 * (k + 1)) (by omega)
        rw [show 5 * (k + 1) - 5 = 5 * k by omega, i0] at hrec
        rw [hrec]
        ring
      have e1 : P12421009453321775014.a (5 * (k + 1) + 1) = 7 * (k + 1) + 1 := by
        have hrec := hCrec (5 * (k + 1) + 1) (by omega)
        rw [show 5 * (k + 1) + 1 - 5 = 5 * k + 1 by omega, i1] at hrec
        rw [hrec]
        ring
      have e2 : P12421009453321775014.a (5 * (k + 1) + 2) = 7 * (k + 1) + 2 := by
        have hrec := hCrec (5 * (k + 1) + 2) (by omega)
        rw [show 5 * (k + 1) + 2 - 5 = 5 * k + 2 by omega, i2] at hrec
        rw [hrec]
        ring
      have e3 : P12421009453321775014.a (5 * (k + 1) + 3) = 7 * (k + 1) + 3 := by
        have hrec := hCrec (5 * (k + 1) + 3) (by omega)
        rw [show 5 * (k + 1) + 3 - 5 = 5 * k + 3 by omega, i3] at hrec
        rw [hrec]
        ring
      have e4 : P12421009453321775014.a (5 * (k + 1) + 4) = 7 * (k + 1) + 5 := by
        have hrec := hCrec (5 * (k + 1) + 4) (by omega)
        rw [show 5 * (k + 1) + 4 - 5 = 5 * k + 4 by omega, i4] at hrec
        rw [hrec]
        ring
      exact ⟨e0, e1, e2, e3, e4⟩
  have hf1even : ∀ k : ℕ, P16320937949346807370.f1 (2 * k) = 7 * (k : ℤ) + 4 := by
    intro k
    have hb := (hBform k).1
    simp only [P16320937949346807370.f1, SequenceMachineLib.memo_apply, A047389]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, hb]
    push_cast
    ring
  have hf1odd : ∀ k : ℕ, P16320937949346807370.f1 (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    have hb := (hBform k).2
    simp only [P16320937949346807370.f1, SequenceMachineLib.memo_apply, A047389]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, hb]
    push_cast
    ring
  have hp_char : ∀ x : ℕ, (∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) ↔ x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
    intro x
    constructor
    · intro hx
      have h4 : x % 7 ≠ 4 := by
        intro h4eq
        apply hx (2 * (x / 7))
        rw [hf1even (x / 7)]
        push_cast
        omega
      have h6 : x % 7 ≠ 6 := by
        intro h6eq
        apply hx (2 * (x / 7) + 1)
        rw [hf1odd (x / 7)]
        push_cast
        omega
      have hlt : x % 7 < 7 := by omega
      omega
    · intro hx j hj
      obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · subst hk
        rw [hf1even k] at hj
        push_cast at hj
        rcases hx with h | h | h | h | h <;> omega
      · subst hk
        rw [hf1odd k] at hj
        push_cast at hj
        rcases hx with h | h | h | h | h <;> omega
  have hCp : ∀ n : ℕ, ∀ j : ℕ, P16320937949346807370.f1 j ≠ (P12421009453321775014.a n : ℤ) := by
    intro n
    rw [hp_char (P12421009453321775014.a n)]
    have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr
    · have e : P12421009453321775014.a n = 7 * (n / 5) := by
        have ec := (hCform (n / 5)).1
        rw [show 5 * (n / 5) = n by omega] at ec
        exact ec
      rw [e]
      left
      omega
    · have e : P12421009453321775014.a n = 7 * (n / 5) + 1 := by
        have ec := (hCform (n / 5)).2.1
        rw [show 5 * (n / 5) + 1 = n by omega] at ec
        exact ec
      rw [e]
      right
      left
      omega
    · have e : P12421009453321775014.a n = 7 * (n / 5) + 2 := by
        have ec := (hCform (n / 5)).2.2.1
        rw [show 5 * (n / 5) + 2 = n by omega] at ec
        exact ec
      rw [e]
      right
      right
      left
      omega
    · have e : P12421009453321775014.a n = 7 * (n / 5) + 3 := by
        have ec := (hCform (n / 5)).2.2.2.1
        rw [show 5 * (n / 5) + 3 = n by omega] at ec
        exact ec
      rw [e]
      right
      right
      right
      left
      omega
    · have e : P12421009453321775014.a n = 7 * (n / 5) + 5 := by
        have ec := (hCform (n / 5)).2.2.2.2
        rw [show 5 * (n / 5) + 4 = n by omega] at ec
        exact ec
      rw [e]
      right
      right
      right
      right
      omega
  have hC_range : ∀ x : ℕ, (∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) → ∃ n : ℕ, P12421009453321775014.a n = x := by
    intro x hx
    rw [hp_char x] at hx
    rcases hx with h | h | h | h | h
    · refine ⟨5 * (x / 7), ?_⟩
      rw [(hCform (x / 7)).1]
      omega
    · refine ⟨5 * (x / 7) + 1, ?_⟩
      rw [(hCform (x / 7)).2.1]
      omega
    · refine ⟨5 * (x / 7) + 2, ?_⟩
      rw [(hCform (x / 7)).2.2.1]
      omega
    · refine ⟨5 * (x / 7) + 3, ?_⟩
      rw [(hCform (x / 7)).2.2.2.1]
      omega
    · refine ⟨5 * (x / 7) + 4, ?_⟩
      rw [(hCform (x / 7)).2.2.2.2]
      omega
  have hCstep : ∀ n : ℕ, P12421009453321775014.a n < P12421009453321775014.a (n + 1) := by
    intro n
    have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr
    · have e1 : P12421009453321775014.a n = 7 * (n / 5) := by
        have ec := (hCform (n / 5)).1
        rw [show 5 * (n / 5) = n by omega] at ec
        exact ec
      have e2 : P12421009453321775014.a (n + 1) = 7 * (n / 5) + 1 := by
        have ec := (hCform (n / 5)).2.1
        rw [show 5 * (n / 5) + 1 = n + 1 by omega] at ec
        exact ec
      rw [e1, e2]
      omega
    · have e1 : P12421009453321775014.a n = 7 * (n / 5) + 1 := by
        have ec := (hCform (n / 5)).2.1
        rw [show 5 * (n / 5) + 1 = n by omega] at ec
        exact ec
      have e2 : P12421009453321775014.a (n + 1) = 7 * (n / 5) + 2 := by
        have ec := (hCform (n / 5)).2.2.1
        rw [show 5 * (n / 5) + 2 = n + 1 by omega] at ec
        exact ec
      rw [e1, e2]
      omega
    · have e1 : P12421009453321775014.a n = 7 * (n / 5) + 2 := by
        have ec := (hCform (n / 5)).2.2.1
        rw [show 5 * (n / 5) + 2 = n by omega] at ec
        exact ec
      have e2 : P12421009453321775014.a (n + 1) = 7 * (n / 5) + 3 := by
        have ec := (hCform (n / 5)).2.2.2.1
        rw [show 5 * (n / 5) + 3 = n + 1 by omega] at ec
        exact ec
      rw [e1, e2]
      omega
    · have e1 : P12421009453321775014.a n = 7 * (n / 5) + 3 := by
        have ec := (hCform (n / 5)).2.2.2.1
        rw [show 5 * (n / 5) + 3 = n by omega] at ec
        exact ec
      have e2 : P12421009453321775014.a (n + 1) = 7 * (n / 5) + 5 := by
        have ec := (hCform (n / 5)).2.2.2.2
        rw [show 5 * (n / 5) + 4 = n + 1 by omega] at ec
        exact ec
      rw [e1, e2]
      omega
    · have e1 : P12421009453321775014.a n = 7 * (n / 5) + 5 := by
        have ec := (hCform (n / 5)).2.2.2.2
        rw [show 5 * (n / 5) + 4 = n by omega] at ec
        exact ec
      have e2 : P12421009453321775014.a (n + 1) = 7 * (n / 5 + 1) := by
        have ec := (hCform (n / 5 + 1)).1
        rw [show 5 * (n / 5 + 1) = n + 1 by omega] at ec
        exact ec
      rw [e1, e2]
      omega
  have hg_strict : StrictMono P12421009453321775014.a := by
    have key : ∀ d a : ℕ, P12421009453321775014.a a < P12421009453321775014.a (a + d + 1) := by
      intro d
      induction d with
      | zero =>
        intro a
        simpa using hCstep a
      | succ d ih =>
        intro a
        have h1 := ih a
        have h2 := hCstep (a + d + 1)
        have e : a + (d + 1) + 1 = (a + d + 1) + 1 := by ring
        rw [e]
        exact lt_trans h1 h2
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    rw [hd]
    exact key d a
  have hp_inf : {x : ℕ | ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)}.Infinite := by
    have hinj : Function.Injective (fun k : ℕ => 7 * k) := by
      intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    have hsubset : Set.range (fun k : ℕ => 7 * k) ⊆ {x : ℕ | ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)} := by
      intro x hx
      obtain ⟨k, rfl⟩ := hx
      show ∀ j, P16320937949346807370.f1 j ≠ ((7 * k : ℕ) : ℤ)
      rw [hp_char (7 * k)]
      left
      omega
    first
      | exact (Set.infinite_range_of_injective hinj).mono hsubset
      | exact Set.Infinite.mono hsubset (Set.infinite_range_of_injective hinj)
      | exact Set.Infinite.mono (Set.infinite_range_of_injective hinj) hsubset
  haveI : Infinite {x : ℕ // ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)} := by
    first
      | exact Set.infinite_coe_iff.mpr hp_inf
      | exact hp_inf
  have hcount : ∀ n : ℕ, Nat.count (fun x : ℕ => ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) (P12421009453321775014.a n) = n := by
    intro n
    have hset : Finset.filter (fun x : ℕ => ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) (Finset.range (P12421009453321775014.a n)) = (Finset.range n).image P12421009453321775014.a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hpx⟩
        obtain ⟨m, hm⟩ := hC_range x hpx
        refine ⟨m, ?_, hm⟩
        by_contra hmn
        push Not at hmn
        have hle := hg_strict.monotone hmn
        omega
      · rintro ⟨m, hm, rfl⟩
        exact ⟨hg_strict hm, hCp m⟩
    first
      | rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective _ hg_strict.injective, Finset.card_range]
      | simp [Nat.count, hset, hg_strict.injective]
      | (unfold Nat.count; rw [hset, Finset.card_image_of_injective _ hg_strict.injective, Finset.card_range])
  have hnth_eq : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) n = P12421009453321775014.a n := by
    intro n
    have h : Nat.nth (fun x : ℕ => ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) (Nat.count (fun x : ℕ => ∀ j, P16320937949346807370.f1 j ≠ (x : ℤ)) (P12421009453321775014.a n)) = P12421009453321775014.a n := by
      apply Nat.nth_count
      all_goals first
        | exact hCp n
        | exact hp_inf
        | exact Set.infinite_coe_iff.mpr hp_inf
        | assumption
    rw [hcount n] at h
    exact h
  intro n
  have hn : n + 1 - 1 = n := by omega
  simp only [P16320937949346807370.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047373, hn]
  first
    | rw [hnth_eq n]
    | exact congrArg (fun m : ℕ => (m : ℤ)) (hnth_eq n)
    | simpa using congrArg (fun m : ℕ => (m : ℤ)) (hnth_eq n)
