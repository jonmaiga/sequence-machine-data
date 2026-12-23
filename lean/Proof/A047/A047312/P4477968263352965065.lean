import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047375(n+1), A017053(n)]` -/
theorem A047312.P4477968263352965065.correct : A047312.P4477968263352965065.Spec := by
  classical
  have hg0 : A047375.P15012479228159849092.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by simp)
    exact h
  have hg1 : A047375.P15012479228159849092.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by simp)
    exact h
  have hg2 : A047375.P15012479228159849092.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by simp)
    exact h
  have hg3 : A047375.P15012479228159849092.a 3 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by simp)
    exact h
  have hh0 : A047312.P2553062006577992457.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by simp)
    exact h
  have hh1 : A047312.P2553062006577992457.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by simp)
    exact h
  have hh2 : A047312.P2553062006577992457.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by simp)
    exact h
  have hh3 : A047312.P2553062006577992457.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by simp)
    exact h
  have hh4 : A047312.P2553062006577992457.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by simp)
    exact h
  have hg_rec : ∀ n, 4 ≤ n → A047375.P15012479228159849092.a n =
      A047375.P15012479228159849092.a (n - 1) +
      A047375.P15012479228159849092.a (n - 3) -
      A047375.P15012479228159849092.a (n - 4) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047375.P15012479228159849092.a, h1, h3, h4] using h
  have hh_rec : ∀ n, 5 ≤ n → A047312.P2553062006577992457.a n =
      A047312.P2553062006577992457.a (n - 1) +
      A047312.P2553062006577992457.a (n - 4) -
      A047312.P2553062006577992457.a (n - 5) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [A047312.P2553062006577992457.a, h1, h4, h5] using h
  have hP : ∀ k, A047375.P15012479228159849092.a (3 * k) = ((7 * k : ℕ) : ℤ) ∧
      A047375.P15012479228159849092.a (3 * k + 1) = ((7 * k + 4 : ℕ) : ℤ) ∧
      A047375.P15012479228159849092.a (3 * k + 2) = ((7 * k + 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨?_, ?_, ?_⟩
        · simpa using hg0
        · simpa using hg1
        · simpa using hg2
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        have hfirst : A047375.P15012479228159849092.a (3 * (t + 1)) =
            ((7 * (t + 1) : ℕ) : ℤ) := by
          by_cases ht0 : t = 0
          · subst ht0
            simpa using hg3
          · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have hrec := hg_rec (3 * ((s + 1) + 1)) (by omega)
            have e1 : 3 * ((s + 1) + 1) - 1 = 3 * (s + 1) + 2 := by omega
            have e2 : 3 * ((s + 1) + 1) - 3 = 3 * (s + 1) := by omega
            have e3 : 3 * ((s + 1) + 1) - 4 = 3 * s + 2 := by omega
            rw [e1, e2, e3] at hrec
            rw [(ih (s + 1) (by omega)).2.2, (ih (s + 1) (by omega)).1,
              (ih s (by omega)).2.2] at hrec
            rw [hrec]
            push_cast
            ring
        have hsecond : A047375.P15012479228159849092.a (3 * (t + 1) + 1) =
            ((7 * (t + 1) + 4 : ℕ) : ℤ) := by
          have hrec := hg_rec (3 * (t + 1) + 1) (by omega)
          have e1 : 3 * (t + 1) + 1 - 1 = 3 * (t + 1) := by omega
          have e2 : 3 * (t + 1) + 1 - 3 = 3 * t + 1 := by omega
          have e3 : 3 * (t + 1) + 1 - 4 = 3 * t := by omega
          rw [e1, e2, e3] at hrec
          rw [hfirst, (ih t (by omega)).2.1, (ih t (by omega)).1] at hrec
          rw [hrec]
          push_cast
          ring
        have hthird : A047375.P15012479228159849092.a (3 * (t + 1) + 2) =
            ((7 * (t + 1) + 5 : ℕ) : ℤ) := by
          have hrec := hg_rec (3 * (t + 1) + 2) (by omega)
          have e1 : 3 * (t + 1) + 2 - 1 = 3 * (t + 1) + 1 := by omega
          have e2 : 3 * (t + 1) + 2 - 3 = 3 * t + 2 := by omega
          have e3 : 3 * (t + 1) + 2 - 4 = 3 * t + 1 := by omega
          rw [e1, e2, e3] at hrec
          rw [hsecond, (ih t (by omega)).2.2, (ih t (by omega)).2.1] at hrec
          rw [hrec]
          push_cast
          ring
        exact ⟨hfirst, hsecond, hthird⟩
  have hQ : ∀ k, A047312.P2553062006577992457.a (4 * k) = ((7 * k : ℕ) : ℤ) ∧
      A047312.P2553062006577992457.a (4 * k + 1) = ((7 * k + 4 : ℕ) : ℤ) ∧
      A047312.P2553062006577992457.a (4 * k + 2) = ((7 * k + 5 : ℕ) : ℤ) ∧
      A047312.P2553062006577992457.a (4 * k + 3) = ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using hh0
        · simpa using hh1
        · simpa using hh2
        · simpa using hh3
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        have hfirst : A047312.P2553062006577992457.a (4 * (t + 1)) =
            ((7 * (t + 1) : ℕ) : ℤ) := by
          by_cases ht0 : t = 0
          · subst ht0
            simpa using hh4
          · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have hrec := hh_rec (4 * ((s + 1) + 1)) (by omega)
            have e1 : 4 * ((s + 1) + 1) - 1 = 4 * (s + 1) + 3 := by omega
            have e2 : 4 * ((s + 1) + 1) - 4 = 4 * (s + 1) := by omega
            have e3 : 4 * ((s + 1) + 1) - 5 = 4 * s + 3 := by omega
            rw [e1, e2, e3] at hrec
            rw [(ih (s + 1) (by omega)).2.2.2, (ih (s + 1) (by omega)).1,
              (ih s (by omega)).2.2.2] at hrec
            rw [hrec]
            push_cast
            ring
        have hsecond : A047312.P2553062006577992457.a (4 * (t + 1) + 1) =
            ((7 * (t + 1) + 4 : ℕ) : ℤ) := by
          have hrec := hh_rec (4 * (t + 1) + 1) (by omega)
          have e1 : 4 * (t + 1) + 1 - 1 = 4 * (t + 1) := by omega
          have e2 : 4 * (t + 1) + 1 - 4 = 4 * t + 1 := by omega
          have e3 : 4 * (t + 1) + 1 - 5 = 4 * t := by omega
          rw [e1, e2, e3] at hrec
          rw [hfirst, (ih t (by omega)).2.1, (ih t (by omega)).1] at hrec
          rw [hrec]
          push_cast
          ring
        have hthird : A047312.P2553062006577992457.a (4 * (t + 1) + 2) =
            ((7 * (t + 1) + 5 : ℕ) : ℤ) := by
          have hrec := hh_rec (4 * (t + 1) + 2) (by omega)
          have e1 : 4 * (t + 1) + 2 - 1 = 4 * (t + 1) + 1 := by omega
          have e2 : 4 * (t + 1) + 2 - 4 = 4 * t + 2 := by omega
          have e3 : 4 * (t + 1) + 2 - 5 = 4 * t + 1 := by omega
          rw [e1, e2, e3] at hrec
          rw [hsecond, (ih t (by omega)).2.2.1, (ih t (by omega)).2.1] at hrec
          rw [hrec]
          push_cast
          ring
        have hfourth : A047312.P2553062006577992457.a (4 * (t + 1) + 3) =
            ((7 * (t + 1) + 6 : ℕ) : ℤ) := by
          have hrec := hh_rec (4 * (t + 1) + 3) (by omega)
          have e1 : 4 * (t + 1) + 3 - 1 = 4 * (t + 1) + 2 := by omega
          have e2 : 4 * (t + 1) + 3 - 4 = 4 * t + 3 := by omega
          have e3 : 4 * (t + 1) + 3 - 5 = 4 * t + 2 := by omega
          rw [e1, e2, e3] at hrec
          rw [hthird, (ih t (by omega)).2.2.2, (ih t (by omega)).2.2.1] at hrec
          rw [hrec]
          push_cast
          ring
        exact ⟨hfirst, hsecond, hthird, hfourth⟩
  set φ : ℕ → ℕ := fun m => if m % 4 = 0 then 7 * (m / 4)
    else if m % 4 = 1 then 7 * (m / 4) + 4
    else if m % 4 = 2 then 7 * (m / 4) + 5
    else 7 * (m / 4) + 6 with hφdef
  have hφ0 : ∀ k, φ (4 * k) = 7 * k := by
    intro k
    have hm : (4 * k) % 4 = 0 := by omega
    have hd : (4 * k) / 4 = k := by omega
    simp [hφdef, hm, hd]
  have hφ1 : ∀ k, φ (4 * k + 1) = 7 * k + 4 := by
    intro k
    have hm : (4 * k + 1) % 4 = 1 := by omega
    have hd : (4 * k + 1) / 4 = k := by omega
    simp [hφdef, hm, hd]
  have hφ2 : ∀ k, φ (4 * k + 2) = 7 * k + 5 := by
    intro k
    have hm : (4 * k + 2) % 4 = 2 := by omega
    have hd : (4 * k + 2) / 4 = k := by omega
    simp [hφdef, hm, hd]
  have hφ3 : ∀ k, φ (4 * k + 3) = 7 * k + 6 := by
    intro k
    have hm : (4 * k + 3) % 4 = 3 := by omega
    have hd : (4 * k + 3) / 4 = k := by omega
    simp [hφdef, hm, hd]
  have hhφ : ∀ m, A047312.P2553062006577992457.a m = ((φ m : ℕ) : ℤ) := by
    intro m
    have hdecomp : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
    have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hm_eq : m = 4 * (m / 4) := by omega
      rw [hm_eq, (hQ (m / 4)).1, hφ0]
    · have hm_eq : m = 4 * (m / 4) + 1 := by omega
      rw [hm_eq, (hQ (m / 4)).2.1, hφ1]
    · have hm_eq : m = 4 * (m / 4) + 2 := by omega
      rw [hm_eq, (hQ (m / 4)).2.2.1, hφ2]
    · have hm_eq : m = 4 * (m / 4) + 3 := by omega
      rw [hm_eq, (hQ (m / 4)).2.2.2, hφ3]
  have hf1 : ∀ j, P4477968263352965065.f1 j =
      A047375.P15012479228159849092.a j := by
    intro j
    simp [P4477968263352965065.f1, A047375]
  have hf2 : ∀ j, P4477968263352965065.f2 j = ((7 * j + 6 : ℕ) : ℤ) := by
    intro j
    simp [P4477968263352965065.f2, A017053, A017053.P7458143650627556555.a]
  intro n
  simp only [P4477968263352965065.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047312]
  set p : ℕ → Prop := fun x => (∃ j, P4477968263352965065.f1 j = (x : ℤ)) ∨
    ∃ j, P4477968263352965065.f2 j = (x : ℤ) with hpdef
  have hp_iff : ∀ x, p x ↔ ∃ m, φ m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hdecomp : 3 * (j / 3) + j % 3 = j := Nat.div_add_mod j 3
        have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hr with hr | hr | hr
        · have hj_eq : j = 3 * (j / 3) := by omega
          have hg := (hP (j / 3)).1
          rw [hj_eq] at hj
          have hnat : 7 * (j / 3) = x := by exact_mod_cast hg.symm.trans hj
          refine ⟨4 * (j / 3), ?_⟩
          rw [hφ0]
          exact hnat
        · have hj_eq : j = 3 * (j / 3) + 1 := by omega
          have hg := (hP (j / 3)).2.1
          rw [hj_eq] at hj
          have hnat : 7 * (j / 3) + 4 = x := by exact_mod_cast hg.symm.trans hj
          refine ⟨4 * (j / 3) + 1, ?_⟩
          rw [hφ1]
          exact hnat
        · have hj_eq : j = 3 * (j / 3) + 2 := by omega
          have hg := (hP (j / 3)).2.2
          rw [hj_eq] at hj
          have hnat : 7 * (j / 3) + 5 = x := by exact_mod_cast hg.symm.trans hj
          refine ⟨4 * (j / 3) + 2, ?_⟩
          rw [hφ2]
          exact hnat
      · rw [hf2 j] at hj
        have hnat : 7 * j + 6 = x := by exact_mod_cast hj
        refine ⟨4 * j + 3, ?_⟩
        rw [hφ3]
        exact hnat
    · rintro ⟨m, rfl⟩
      have hdecomp : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
      have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · have hm_eq : m = 4 * (m / 4) := by omega
        rw [hm_eq]
        simp only [hpdef]
        left
        refine ⟨3 * (m / 4), ?_⟩
        rw [hf1, (hP (m / 4)).1, hφ0]
      · have hm_eq : m = 4 * (m / 4) + 1 := by omega
        rw [hm_eq]
        simp only [hpdef]
        left
        refine ⟨3 * (m / 4) + 1, ?_⟩
        rw [hf1, (hP (m / 4)).2.1, hφ1]
      · have hm_eq : m = 4 * (m / 4) + 2 := by omega
        rw [hm_eq]
        simp only [hpdef]
        left
        refine ⟨3 * (m / 4) + 2, ?_⟩
        rw [hf1, (hP (m / 4)).2.2, hφ2]
      · have hm_eq : m = 4 * (m / 4) + 3 := by omega
        rw [hm_eq]
        simp only [hpdef]
        right
        refine ⟨m / 4, ?_⟩
        rw [hf2, hφ3]
  have hgmono : StrictMono φ := by
    intro a b hab
    simp only [hφdef]
    split_ifs <;> omega
  have hcount : Nat.count p (φ n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (φ n)) =
        (Finset.range n).image φ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : φ n ≤ φ m := hgmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (φ n) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = φ n := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  rw [hnth]
  exact (hhφ n).symm
