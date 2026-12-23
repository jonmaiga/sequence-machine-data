import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=1, a(1)=5` -/
theorem A047229.P9367451820071748804.correct : A047229.P9367451820071748804.Spec := by
  classical
  have hf_zero : P9367451820071748804.f1 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 5] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := 0) (by simp)
    unfold P9367451820071748804.f1
    rw [h0]
    simp
  have hf_one : P9367451820071748804.f1 1 = 5 := by
    have h1 := SequenceMachineLib.rec_of_lt ([1, 5] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := 1) (by simp)
    unfold P9367451820071748804.f1
    rw [h1]
    simp
  have hf_step : ∀ n, P9367451820071748804.f1 (n + 2) = P9367451820071748804.f1 n + 6 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([1, 5] : List ℕ) (fun n f1 => f1 (n - 2) + 6) (n := n + 2) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P9367451820071748804.f1
    rw [hrec]
    simp
  have hf_even : ∀ q, P9367451820071748804.f1 (2 * q) = 6 * q + 1 := by
    intro q
    induction q with
    | zero => simpa using hf_zero
    | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 2 by ring, hf_step (2 * q), ih]
      ring
  have hf_odd : ∀ q, P9367451820071748804.f1 (2 * q + 1) = 6 * q + 5 := by
    intro q
    induction q with
    | zero => simpa using hf_one
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, hf_step (2 * q + 1), ih]
      ring
  have hf_mod : ∀ j, P9367451820071748804.f1 j % 6 = 1 ∨ P9367451820071748804.f1 j % 6 = 5 := by
    intro j
    have hj : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    rcases hj with hj | hj
    · left
      rw [hj, hf_even]
      omega
    · right
      rw [hj, hf_odd]
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P9367451820071748804.f1 j ≠ x) ↔ x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 := by
    intro x
    constructor
    · intro hx
      have hxmod : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
        have h := Nat.mod_lt x (show 0 < 6 by norm_num)
        omega
      rcases hxmod with h | h | h | h | h | h
      · exact Or.inl h
      · exfalso
        have heq : P9367451820071748804.f1 (2 * (x / 6)) = x := by
          rw [hf_even]
          omega
        exact hx _ heq
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        have heq : P9367451820071748804.f1 (2 * (x / 6) + 1) = x := by
          rw [hf_odd]
          omega
        exact hx _ heq
    · intro hx j hj
      have hm := hf_mod j
      rw [hj] at hm
      omega
  have hb_nth : ∀ n, P9367451820071748804.a n = Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) n := by
    intro n
    unfold P9367451820071748804.a
    simp only [SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
  have hinf : ({x : ℕ | ∀ j, P9367451820071748804.f1 j ≠ x} : Set ℕ).Infinite := by
    have hrange : (Set.range fun n : ℕ => 6 * n).Infinite := by
      apply Set.infinite_range_of_injective
      intro a b hab
      have hab' : 6 * a = 6 * b := hab
      omega
    refine hrange.mono ?_
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    show ∀ j, P9367451820071748804.f1 j ≠ 6 * n
    rw [hp_iff]
    left
    omega
  have hmem : ∀ k, ∀ j, P9367451820071748804.f1 j ≠ Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k := by
    intro k
    first
      | exact Nat.nth_mem_of_infinite hinf k
      | exact Nat.nth_mem_of_infinite hinf
      | exact Nat.nth_mem_of_infinite (p := fun x : ℕ => ∀ j, P9367451820071748804.f1 j ≠ x) hinf k
      | exact Nat.nth_mem_of_infinite k
  have hcount_nth : ∀ k, Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k) = k := by
    intro k
    first
      | exact Nat.count_nth_of_infinite hinf k
      | exact Nat.count_nth_of_infinite hinf
      | exact Nat.count_nth_of_infinite (p := fun x : ℕ => ∀ j, P9367451820071748804.f1 j ≠ x) hinf k
      | exact Nat.count_nth_of_infinite k
      | exact Nat.count_nth hinf k
  have hcount_mono : ∀ {u v : ℕ}, u ≤ v → Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) u ≤ Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) v := by
    intro u v huv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show u + (d + 1) = (u + d) + 1 by ring, Nat.count_succ]
      split_ifs <;> omega
  have hnth_of : ∀ {k m : ℕ}, (∀ j, P9367451820071748804.f1 j ≠ m) → Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) m = k → Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k = m := by
    intro k m hm hc
    have hy_mem := hmem k
    have hy_count := hcount_nth k
    rcases lt_trichotomy (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k) m with hlt | heq | hgt
    · exfalso
      have hle : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k + 1) ≤ Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) m := hcount_mono hlt
      have hsucc : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k + 1) = Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k) + 1 := by
        rw [Nat.count_succ]
        simp [hy_mem]
      omega
    · exact heq
    · exfalso
      have hle : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (m + 1) ≤ Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (Nat.nth (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) k) := hcount_mono hgt
      have hsucc : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (m + 1) = Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) m + 1 := by
        rw [Nat.count_succ]
        simp [hm]
      omega
  have hcount6 : ∀ x : ℕ, Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (x + 6) = Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) x + 4 := by
    intro x
    have hcases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
      have h := Nat.mod_lt x (show 0 < 6 by norm_num)
      omega
    rw [show x + 6 = (x + 5) + 1 by ring, Nat.count_succ, show x + 5 = (x + 4) + 1 by ring, Nat.count_succ, show x + 4 = (x + 3) + 1 by ring, Nat.count_succ, show x + 3 = (x + 2) + 1 by ring, Nat.count_succ, show x + 2 = (x + 1) + 1 by ring, Nat.count_succ, Nat.count_succ]
    rcases hcases with hx | hx | hx | hx | hx | hx <;> simp [hp_iff, hx, Nat.add_mod] <;> omega
  have hb_period : ∀ n, P9367451820071748804.a (n + 4) = P9367451820071748804.a n + 6 := by
    intro n
    have hpbn : ∀ j, P9367451820071748804.f1 j ≠ P9367451820071748804.a n := by
      rw [hb_nth n]
      exact hmem n
    have hcountbn : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (P9367451820071748804.a n) = n := by
      rw [hb_nth n]
      exact hcount_nth n
    have hpy : ∀ j, P9367451820071748804.f1 j ≠ P9367451820071748804.a n + 6 := by
      rw [hp_iff] at hpbn ⊢
      have hmod : (P9367451820071748804.a n + 6) % 6 = (P9367451820071748804.a n) % 6 := by omega
      omega
    have hcount : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) (P9367451820071748804.a n + 6) = n + 4 := by
      rw [hcount6, hcountbn]
    rw [hb_nth (n + 4)]
    exact hnth_of hpy hcount
  have hb_apply : ∀ {n m : ℕ}, (∀ j, P9367451820071748804.f1 j ≠ m) → Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) m = n → P9367451820071748804.a n = m := by
    intro n m hm hc
    rw [hb_nth n]
    exact hnth_of hm hc
  have hcount_p0 : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) 0 = 0 := by simp
  have hcount_p1 : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ, hcount_p0]
    simp [hp_iff]
  have hcount_p2 : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Nat.count_succ, hcount_p1]
    simp [hp_iff]
  have hcount_p3 : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) 3 = 2 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.count_succ, hcount_p2]
    simp [hp_iff]
  have hcount_p4 : Nat.count (fun x => ∀ j, P9367451820071748804.f1 j ≠ x) 4 = 3 := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, Nat.count_succ, hcount_p3]
    simp [hp_iff]
  have hb0 : P9367451820071748804.a 0 = 0 := hb_apply (by simp [hp_iff]) hcount_p0
  have hb1 : P9367451820071748804.a 1 = 2 := hb_apply (by simp [hp_iff]) hcount_p2
  have hb2 : P9367451820071748804.a 2 = 3 := hb_apply (by simp [hp_iff]) hcount_p3
  have hb3 : P9367451820071748804.a 3 = 4 := hb_apply (by simp [hp_iff]) hcount_p4
  have hc_zero : A047229.P14164567933214653390.a 0 = 0 := by
    have h0 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    unfold A047229.P14164567933214653390.a
    rw [h0]
    simp
  have hc_one : A047229.P14164567933214653390.a 1 = 2 := by
    have h1 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    unfold A047229.P14164567933214653390.a
    rw [h1]
    simp
  have hc_two : A047229.P14164567933214653390.a 2 = 3 := by
    have h2 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    unfold A047229.P14164567933214653390.a
    rw [h2]
    simp
  have hc_three : A047229.P14164567933214653390.a 3 = 4 := by
    have h3 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    unfold A047229.P14164567933214653390.a
    rw [h3]
    simp
  have hc_four : A047229.P14164567933214653390.a 4 = 6 := by
    have h4 := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    unfold A047229.P14164567933214653390.a
    rw [h4]
    simp
  have hc_step : ∀ n, A047229.P14164567933214653390.a (n + 5) = A047229.P14164567933214653390.a (n + 4) + A047229.P14164567933214653390.a (n + 1) - A047229.P14164567933214653390.a n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n + 5) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold A047229.P14164567933214653390.a
    rw [hrec]
    simp [show n + 5 - 1 = n + 4 by omega, show n + 5 - 4 = n + 1 by omega, show n + 5 - 5 = n by omega]
  have hc_period : ∀ n, A047229.P14164567933214653390.a (n + 4) = A047229.P14164567933214653390.a n + 6 := by
    intro n
    induction n with
    | zero =>
      rw [show 0 + 4 = 4 by norm_num, hc_four, hc_zero]
      norm_num
    | succ n ih =>
      rw [show n + 1 + 4 = n + 5 by omega, hc_step n, ih]
      ring
  have hmain_q : ∀ q r : ℕ, r < 4 → (P9367451820071748804.a (4 * q + r) : ℤ) = A047229.P14164567933214653390.a (4 * q + r) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simp only [mul_zero, zero_add]
      interval_cases r <;> simp [hb0, hb1, hb2, hb3, hc_zero, hc_one, hc_two, hc_three]
    | succ q ih =>
      intro r hr
      have hidx : 4 * (q + 1) + r = (4 * q + r) + 4 := by ring
      rw [hidx, hb_period, hc_period]
      push_cast
      rw [ih r hr]
  intro n
  unfold A047229
  rw [show n + 1 - 1 = n by omega]
  have hdecomp := hmain_q (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
  rwa [show 4 * (n / 4) + n % 4 = n by omega] at hdecomp
