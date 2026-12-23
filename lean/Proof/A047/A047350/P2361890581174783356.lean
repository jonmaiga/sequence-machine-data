import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A016993(n), A047348(n+1)]` -/
theorem A047350.P2361890581174783356.correct : A047350.P2361890581174783356.Spec := by
  classical
  intro n
  simp only [A047350, P2361890581174783356.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  set p : ℕ → Prop := fun x => (∃ j, P2361890581174783356.f1 j = (x : ℤ)) ∨
    ∃ j, P2361890581174783356.f2 j = (x : ℤ) with hpdef
  have hB0 : A047348.P8293776699486499960.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    simpa [A047348.P8293776699486499960.a] using h
  have hBrec : ∀ n, 1 ≤ n → A047348.P8293776699486499960.a n =
      (7 * (n + 1) : ℤ) - A047348.P8293776699486499960.a (n - 1) - 8 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n) (by simpa using hn)
    simpa [A047348.P8293776699486499960.a, hlt] using h
  have hb_pair : ∀ k, A047348.P8293776699486499960.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      A047348.P8293776699486499960.a (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · have h := hBrec 1 (by norm_num)
        rw [hB0] at h
        simpa using h
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : A047348.P8293776699486499960.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have h := hBrec (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih1] at h
        rw [h]
        push_cast
        ring
      have hodd : A047348.P8293776699486499960.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 4 := by
        have h := hBrec (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, heven] at h
        rw [h]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hC0 : A047350.P10128043703620444739.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4]
      (fun n a => a (n - 3) + 7) (n := 0) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hC1 : A047350.P10128043703620444739.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4]
      (fun n a => a (n - 3) + 7) (n := 1) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hC2 : A047350.P10128043703620444739.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4]
      (fun n a => a (n - 3) + 7) (n := 2) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hCrec : ∀ n, 3 ≤ n → A047350.P10128043703620444739.a n =
      A047350.P10128043703620444739.a (n - 3) + 7 := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 2, 4]
      (fun n a => a (n - 3) + 7) (n := n) (by simpa using hn)
    simpa [A047350.P10128043703620444739.a, hlt] using h
  have hc_pair : ∀ k, A047350.P10128043703620444739.a (3 * k) = 7 * k + 1 ∧
      A047350.P10128043703620444739.a (3 * k + 1) = 7 * k + 2 ∧
      A047350.P10128043703620444739.a (3 * k + 2) = 7 * k + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hC0
      · simpa using hC1
      · simpa using hC2
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have he0 : A047350.P10128043703620444739.a (3 * (k + 1)) = 7 * (k + 1) + 1 := by
        have h := hCrec (3 * (k + 1)) (by omega)
        have e : 3 * (k + 1) - 3 = 3 * k := by omega
        rw [e, ih0] at h
        rw [h]
        omega
      have he1 : A047350.P10128043703620444739.a (3 * (k + 1) + 1) = 7 * (k + 1) + 2 := by
        have h := hCrec (3 * (k + 1) + 1) (by omega)
        have e : 3 * (k + 1) + 1 - 3 = 3 * k + 1 := by omega
        rw [e, ih1] at h
        rw [h]
        omega
      have he2 : A047350.P10128043703620444739.a (3 * (k + 1) + 2) = 7 * (k + 1) + 4 := by
        have h := hCrec (3 * (k + 1) + 2) (by omega)
        have e : 3 * (k + 1) + 2 - 3 = 3 * k + 2 := by omega
        rw [e, ih2] at h
        rw [h]
        omega
      exact ⟨he0, he1, he2⟩
  have hf1 : ∀ j, P2361890581174783356.f1 j = (((7 * j + 1 : ℕ)) : ℤ) := by
    intro j
    simp [P2361890581174783356.f1, A016993, A016993.P16783903167149097063.a]
  have hf2 : ∀ j, P2361890581174783356.f2 j =
      A047348.P8293776699486499960.a j := by
    intro j
    simp [P2361890581174783356.f2, A047348]
  have hp_iff : ∀ x, p x ↔ ∃ m, A047350.P10128043703620444739.a m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨3 * j, ?_⟩
        rw [(hc_pair j).1]
        exact_mod_cast (hf1 j).symm.trans hj
      · obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
        · rw [hf2 (2 * k), (hb_pair k).1] at hj
          refine ⟨3 * k + 1, ?_⟩
          rw [(hc_pair k).2.1]
          omega
        · rw [hf2 (2 * k + 1), (hb_pair k).2] at hj
          refine ⟨3 * k + 2, ?_⟩
          rw [(hc_pair k).2.2]
          omega
    · rintro ⟨m, rfl⟩
      obtain ⟨k, r, rfl, hr⟩ : ∃ k r, m = 3 * k + r ∧ r < 3 :=
        ⟨m / 3, m % 3, by omega, by omega⟩
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · have e : 3 * k + 0 = 3 * k := by omega
        rw [e, (hc_pair k).1]
        simp only [hpdef]
        left
        refine ⟨k, ?_⟩
        rw [hf1 k]
      · rw [(hc_pair k).2.1]
        simp only [hpdef]
        right
        refine ⟨2 * k, ?_⟩
        rw [hf2 (2 * k), (hb_pair k).1]
        push_cast
        ring
      · rw [(hc_pair k).2.2]
        simp only [hpdef]
        right
        refine ⟨2 * k + 1, ?_⟩
        rw [hf2 (2 * k + 1), (hb_pair k).2]
        push_cast
        ring
  have hCsucc : ∀ m, A047350.P10128043703620444739.a m <
      A047350.P10128043703620444739.a (m + 1) := by
    intro m
    obtain ⟨k, r, rfl, hr⟩ : ∃ k r, m = 3 * k + r ∧ r < 3 :=
      ⟨m / 3, m % 3, by omega, by omega⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · have e1 : 3 * k + 0 = 3 * k := by omega
      have e2 : 3 * k + 0 + 1 = 3 * k + 1 := by omega
      rw [e2, e1, (hc_pair k).1, (hc_pair k).2.1]
      omega
    · have e2 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
      rw [e2, (hc_pair k).2.1, (hc_pair k).2.2]
      omega
    · have e2 : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
      rw [e2, (hc_pair k).2.2, (hc_pair (k + 1)).1]
      omega
  have hCmono : StrictMono A047350.P10128043703620444739.a := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    clear hab
    induction d with
    | zero =>
      simpa using hCsucc a
    | succ d ih =>
      have hstep := hCsucc (a + d + 1)
      have e : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
      rw [e]
      exact lt_trans ih hstep
  have hcount : Nat.count p (A047350.P10128043703620444739.a n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p
        (Finset.range (A047350.P10128043703620444739.a n)) =
        (Finset.range n).image A047350.P10128043703620444739.a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : A047350.P10128043703620444739.a n ≤
            A047350.P10128043703620444739.a m := hCmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hCmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hCmono.injective, Finset.card_range]
  have hpcn : p (A047350.P10128043703620444739.a n) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = A047350.P10128043703620444739.a n := by
    have h := Nat.nth_count hpcn
    rw [hcount] at h
    exact h
  rw [hnth]
