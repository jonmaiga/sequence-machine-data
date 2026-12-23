import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(2, n)]+n]` -/
theorem A047220.P9672550462894618572.correct : A047220.P9672550462894618572.Spec := by
  classical
  have hf2eq : ∀ j, P9672550462894618572.f2 j = 2 - j % 2 := by
    intro j
    simp only [P9672550462894618572.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec]
    have hd : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hd with hd | hd <;> rw [hd] <;> decide
  have hsum : ∀ k, (∑ j ∈ Finset.range (2 * k + 1), P9672550462894618572.f2 j) = 3 * k + 2 ∧ (∑ j ∈ Finset.range (2 * k + 2), P9672550462894618572.f2 j) = 3 * k + 3 := by
    intro k
    induction k with
    | zero => constructor <;> simp [Finset.sum_range_succ, hf2eq]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hfe : P9672550462894618572.f2 (2 * k + 2) = 2 := by
        have hm : (2 * k + 2) % 2 = 0 := by omega
        simp [hf2eq, hm]
      have hfo : P9672550462894618572.f2 (2 * k + 3) = 1 := by
        have hm : (2 * k + 3) % 2 = 1 := by omega
        simp [hf2eq, hm]
      have hsum3 : (∑ j ∈ Finset.range (2 * k + 3), P9672550462894618572.f2 j) = 3 * k + 5 := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ih2, hfe]
      constructor
      · rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ih2, hfe]
        ring
      · rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, Finset.sum_range_succ, hsum3, hfo]
        ring
  have hf1even : ∀ k, P9672550462894618572.f1 (2 * k) = 5 * k + 2 := by
    intro k
    simp only [P9672550462894618572.f1, SequenceMachineLib.memo_apply]
    rw [(hsum k).1]
    ring
  have hf1odd : ∀ k, P9672550462894618572.f1 (2 * k + 1) = 5 * k + 4 := by
    intro k
    simp only [P9672550462894618572.f1, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hsum k).2]
    ring
  have hf1mem : ∀ x, (∃ j, P9672550462894618572.f1 j = x) ↔ x % 5 = 2 ∨ x % 5 = 4 := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hm | hm
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
        rw [hk, hf1even]
        left
        omega
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
        rw [hk, hf1odd]
        right
        omega
    · intro hx
      rcases hx with hx | hx
      · use 2 * (x / 5)
        rw [hf1even]
        omega
      · use 2 * (x / 5) + 1
        rw [hf1odd]
        omega
  have hp_eq : (fun x : ℕ => ∀ j, P9672550462894618572.f1 j ≠ x) = (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) := by
    funext x
    apply propext
    constructor
    · intro h
      have h2 : x % 5 ≠ 2 := by
        intro hx2
        obtain ⟨j, hj⟩ := (hf1mem x).2 (Or.inl hx2)
        exact h j hj
      have h4 : x % 5 ≠ 4 := by
        intro hx4
        obtain ⟨j, hj⟩ := (hf1mem x).2 (Or.inr hx4)
        exact h j hj
      have hlt : x % 5 < 5 := Nat.mod_lt x (by norm_num)
      omega
    · intro h j hj
      have hx := (hf1mem x).1 ⟨j, hj⟩
      rcases h with h | h | h <;> rcases hx with hx | hx <;> omega
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  have ha_eq : ∀ n, P9672550462894618572.a n = Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) n := by
    intro n
    simp only [P9672550462894618572.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact nth_congr hp_eq n
  have hp0 : ∀ k, (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k) :=
    fun k => Or.inl (by omega)
  have hp1 : ∀ k, (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 1) :=
    fun k => Or.inr (Or.inl (by omega))
  have hp2 : ∀ k, ¬ (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 1 + 1) := by
    intro k h
    rcases h with h | h | h <;> omega
  have hp3 : ∀ k, (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 1 + 1 + 1) :=
    fun k => Or.inr (Or.inr (by omega))
  have hp4 : ∀ k, ¬ (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 1 + 1 + 1 + 1) := by
    intro k h
    rcases h with h | h | h <;> omega
  have hcount5 : ∀ k, Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 5 * (k + 1) = 5 * k + 1 + 1 + 1 + 1 + 1 by ring,
        Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
        ih, if_pos (hp0 k), if_pos (hp1 k), if_neg (hp2 k), if_pos (hp3 k), if_neg (hp4 k)]
      ring
  have hcount1 : ∀ k, Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 1) = 3 * k + 1 := by
    intro k
    rw [Nat.count_succ, hcount5 k, if_pos (hp0 k)]
  have hcount3 : ∀ k, Nat.count (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (5 * k + 3) = 3 * k + 2 := by
    intro k
    rw [show 5 * k + 3 = 5 * k + 1 + 1 + 1 by ring,
      Nat.count_succ, Nat.count_succ, Nat.count_succ,
      hcount5 k, if_pos (hp0 k), if_pos (hp1 k), if_neg (hp2 k)]
  have hnth0 : ∀ k, Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (3 * k) = 5 * k := by
    intro k
    have hp : (5 * k) % 5 = 0 ∨ (5 * k) % 5 = 1 ∨ (5 * k) % 5 = 3 := Or.inl (by omega)
    have h := Nat.nth_count (p := fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (n := 5 * k) hp
    rw [hcount5 k] at h
    exact h
  have hnth1 : ∀ k, Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (3 * k + 1) = 5 * k + 1 := by
    intro k
    have hp : (5 * k + 1) % 5 = 0 ∨ (5 * k + 1) % 5 = 1 ∨ (5 * k + 1) % 5 = 3 := Or.inr (Or.inl (by omega))
    have h := Nat.nth_count (p := fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (n := 5 * k + 1) hp
    rw [hcount1 k] at h
    exact h
  have hnth2 : ∀ k, Nat.nth (fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (3 * k + 2) = 5 * k + 3 := by
    intro k
    have hp : (5 * k + 3) % 5 = 0 ∨ (5 * k + 3) % 5 = 1 ∨ (5 * k + 3) % 5 = 3 := Or.inr (Or.inr (by omega))
    have h := Nat.nth_count (p := fun x : ℕ => x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) (n := 5 * k + 3) hp
    rw [hcount3 k] at h
    exact h
  have ha0 : ∀ k, P9672550462894618572.a (3 * k) = 5 * k := by
    intro k
    rw [ha_eq (3 * k), hnth0 k]
  have ha1 : ∀ k, P9672550462894618572.a (3 * k + 1) = 5 * k + 1 := by
    intro k
    rw [ha_eq (3 * k + 1), hnth1 k]
  have ha2 : ∀ k, P9672550462894618572.a (3 * k + 2) = 5 * k + 3 := by
    intro k
    rw [ha_eq (3 * k + 2), hnth2 k]
  have hc0 : P4379332822883347461.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P4379332822883347461.a] using h
  have hc1 : P4379332822883347461.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P4379332822883347461.a] using h
  have hc2 : P4379332822883347461.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P4379332822883347461.a] using h
  have hc3 : P4379332822883347461.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P4379332822883347461.a] using h
  have hrec : ∀ n, 4 ≤ n → P4379332822883347461.a n = P4379332822883347461.a (n - 1) + P4379332822883347461.a (n - 3) - P4379332822883347461.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [P4379332822883347461.a, h1, h2, h3] using h
  have key : ∀ n, (P9672550462894618572.a n : ℤ) = P4379332822883347461.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · have haa0 : P9672550462894618572.a 0 = 0 := by simpa using ha0 0
      have haa1 : P9672550462894618572.a 1 = 1 := by simpa using ha1 0
      have haa2 : P9672550462894618572.a 2 = 3 := by simpa using ha2 0
      have haa3 : P9672550462894618572.a 3 = 5 := by simpa using ha0 1
      interval_cases n <;> simp [haa0, haa1, haa2, haa3, hc0, hc1, hc2, hc3]
    · have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
        omega
      rcases hmod3 with hcase | hcase | hcase
      · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t + 6 := ⟨n / 3 - 2, by omega⟩
        subst ht
        have ea : P9672550462894618572.a (3 * t + 6) = 5 * (t + 2) := by
          have e : 3 * t + 6 = 3 * (t + 2) := by ring
          rw [e]
          exact ha0 (t + 2)
        have hb1 : P4379332822883347461.a (3 * t + 6 - 1) = ((5 * t + 8 : ℕ) : ℤ) := by
          have e : 3 * t + 6 - 1 = 3 * (t + 1) + 2 := by omega
          rw [← ih (3 * t + 6 - 1) (by omega), e, ha2 (t + 1)]
          push_cast
          ring
        have hb2 : P4379332822883347461.a (3 * t + 6 - 3) = ((5 * t + 5 : ℕ) : ℤ) := by
          have e : 3 * t + 6 - 3 = 3 * (t + 1) := by omega
          rw [← ih (3 * t + 6 - 3) (by omega), e, ha0 (t + 1)]
          push_cast
          ring
        have hb3 : P4379332822883347461.a (3 * t + 6 - 4) = ((5 * t + 3 : ℕ) : ℤ) := by
          have e : 3 * t + 6 - 4 = 3 * t + 2 := by omega
          rw [← ih (3 * t + 6 - 4) (by omega), e, ha2 t]
        rw [ea, hrec (3 * t + 6) (by omega), hb1, hb2, hb3]
        push_cast
        ring
      · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t + 4 := ⟨n / 3 - 1, by omega⟩
        subst ht
        have ea : P9672550462894618572.a (3 * t + 4) = 5 * (t + 1) + 1 := by
          have e : 3 * t + 4 = 3 * (t + 1) + 1 := by ring
          rw [e]
          exact ha1 (t + 1)
        have hb1 : P4379332822883347461.a (3 * t + 4 - 1) = ((5 * t + 5 : ℕ) : ℤ) := by
          have e : 3 * t + 4 - 1 = 3 * (t + 1) := by omega
          rw [← ih (3 * t + 4 - 1) (by omega), e, ha0 (t + 1)]
          push_cast
          ring
        have hb2 : P4379332822883347461.a (3 * t + 4 - 3) = ((5 * t + 1 : ℕ) : ℤ) := by
          have e : 3 * t + 4 - 3 = 3 * t + 1 := by omega
          rw [← ih (3 * t + 4 - 3) (by omega), e, ha1 t]
        have hb3 : P4379332822883347461.a (3 * t + 4 - 4) = ((5 * t : ℕ) : ℤ) := by
          have e : 3 * t + 4 - 4 = 3 * t := by omega
          rw [← ih (3 * t + 4 - 4) (by omega), e, ha0 t]
        rw [ea, hrec (3 * t + 4) (by omega), hb1, hb2, hb3]
        push_cast
        ring
      · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t + 5 := ⟨n / 3 - 1, by omega⟩
        subst ht
        have ea : P9672550462894618572.a (3 * t + 5) = 5 * (t + 1) + 3 := by
          have e : 3 * t + 5 = 3 * (t + 1) + 2 := by ring
          rw [e]
          exact ha2 (t + 1)
        have hb1 : P4379332822883347461.a (3 * t + 5 - 1) = ((5 * t + 6 : ℕ) : ℤ) := by
          have e : 3 * t + 5 - 1 = 3 * (t + 1) + 1 := by omega
          rw [← ih (3 * t + 5 - 1) (by omega), e, ha1 (t + 1)]
          push_cast
          ring
        have hb2 : P4379332822883347461.a (3 * t + 5 - 3) = ((5 * t + 3 : ℕ) : ℤ) := by
          have e : 3 * t + 5 - 3 = 3 * t + 2 := by omega
          rw [← ih (3 * t + 5 - 3) (by omega), e, ha2 t]
        have hb3 : P4379332822883347461.a (3 * t + 5 - 4) = ((5 * t + 1 : ℕ) : ℤ) := by
          have e : 3 * t + 5 - 4 = 3 * t + 1 := by omega
          rw [← ih (3 * t + 5 - 4) (by omega), e, ha1 t]
        rw [ea, hrec (3 * t + 5) (by omega), hb1, hb2, hb3]
        push_cast
        ring
  intro n
  show (P9672550462894618572.a n : ℤ) = P4379332822883347461.a n
  exact key n
