import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(6, n%2)]-2]` -/
theorem A047287.P17447559717113950550.correct : A047287.P17447559717113950550.Spec := by
  classical
  have hf2_even : ∀ k : ℕ, P17447559717113950550.f2 (2 * k) = 6 := by
    intro k
    simp only [P17447559717113950550.f2, SequenceMachineLib.memo_apply]
    rw [show (2 * k) % 2 = 0 by omega]
    simp
  have hf2_odd : ∀ k : ℕ, P17447559717113950550.f2 (2 * k + 1) = 1 := by
    intro k
    simp only [P17447559717113950550.f2, SequenceMachineLib.memo_apply]
    rw [show (2 * k + 1) % 2 = 1 by omega]
    simp
  have hS : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k + 1), P17447559717113950550.f2 j = 6 + 7 * k) ∧ (∑ j ∈ Finset.range (2 * k + 2), P17447559717113950550.f2 j = 7 + 7 * k) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hf2_even 0]
      · simp [Finset.sum_range_succ, hf2_even 0, hf2_odd 0]
    | succ k ih =>
      have hf_even_succ : P17447559717113950550.f2 (2 * k + 2) = 6 := by
        have h := hf2_even (k + 1)
        rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
      have hfirst : ∑ j ∈ Finset.range (2 * (k + 1) + 1), P17447559717113950550.f2 j = 6 + 7 * (k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ih.2, hf_even_succ]
        ring
      have hsecond : ∑ j ∈ Finset.range (2 * (k + 1) + 2), P17447559717113950550.f2 j = 7 + 7 * (k + 1) := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, Finset.sum_range_succ, hfirst, hf2_odd (k + 1)]
        ring
      exact ⟨hfirst, hsecond⟩
  have hf1_even : ∀ k : ℕ, P17447559717113950550.f1 (2 * k) = 4 + 7 * (k : ℤ) := by
    intro k
    simp only [P17447559717113950550.f1, SequenceMachineLib.memo_apply]
    rw [(hS k).1]
    push_cast
    ring
  have hf1_odd : ∀ k : ℕ, P17447559717113950550.f1 (2 * k + 1) = 5 + 7 * (k : ℤ) := by
    intro k
    simp only [P17447559717113950550.f1, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hS k).2]
    push_cast
    ring
  have hpred : ∀ x : ℕ, (∀ j, P17447559717113950550.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 4 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1_even (x / 7)]
        have hxeq : x = 7 * (x / 7) + 4 := by omega
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1_odd (x / 7)]
        have hxeq : x = 7 * (x / 7) + 5 := by omega
        omega
    · intro h j hj
      have hjpar : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hjpar with hjj | hjj
      · rw [hjj, hf1_even (j / 2)] at hj
        have hx7 : x % 7 = 4 := by omega
        exact h.1 hx7
      · rw [hjj, hf1_odd (j / 2)] at hj
        have hx7 : x % 7 = 5 := by omega
        exact h.2 hx7
  have hfun : (fun x : ℕ => ∀ j, P17447559717113950550.f1 j ≠ (x : ℤ)) = (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) := by
    funext x
    apply propext
    exact hpred x
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  have hFq : ∀ n : ℕ, (7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0)) % 7 ≠ 4 ∧ (7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0)) % 7 ≠ 5 := by
    intro n
    constructor <;> by_cases h : n % 5 = 4 <;> simp [h] <;> omega
  have hFsurj : ∀ x : ℕ, x % 7 ≠ 4 → x % 7 ≠ 5 → ∃ n : ℕ, 7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0) = x := by
    intro x h4 h5
    by_cases h6 : x % 7 = 6
    · use 5 * (x / 7) + 4
      have hd : (5 * (x / 7) + 4) / 5 = x / 7 := by omega
      have hm : (5 * (x / 7) + 4) % 5 = 4 := by omega
      rw [hd, hm, if_pos rfl]
      omega
    · use 5 * (x / 7) + x % 7
      have hd : (5 * (x / 7) + x % 7) / 5 = x / 7 := by omega
      have hm : (5 * (x / 7) + x % 7) % 5 = x % 7 := by omega
      rw [hd, hm, if_neg h4]
      omega
  have hFmono : StrictMono (fun n : ℕ => 7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0)) := by
    intro a b hab
    by_cases ha : a % 5 = 4 <;> by_cases hb : b % 5 = 4 <;> simp [ha, hb] <;> omega
  have hinf : {x : ℕ | x % 7 ≠ 4 ∧ x % 7 ≠ 5}.Infinite := by
    exact Set.infinite_of_injective_forall_mem hFmono.injective (fun n => hFq n)
  have hcount : ∀ n : ℕ, Nat.count (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) (7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0)) = n := by
    intro n
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0))).filter (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) = (Finset.range n).image (fun m : ℕ => 7 * (m / 5) + m % 5 + (if m % 5 = 4 then 2 else 0)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxq⟩
        obtain ⟨i, hi⟩ := hFsurj x hxq.1 hxq.2
        refine ⟨i, ?_, hi⟩
        by_contra hnot
        push_neg at hnot
        have hle : 7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0) ≤ 7 * (i / 5) + i % 5 + (if i % 5 = 4 then 2 else 0) := hFmono.monotone hnot
        omega
      · rintro ⟨i, hi_lt, hi_eq⟩
        refine ⟨?_, ?_⟩
        · rw [← hi_eq]
          exact hFmono hi_lt
        · rw [← hi_eq]
          exact hFq i
    rw [hset, Finset.card_image_of_injective _ hFmono.injective, Finset.card_range]
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) n = 7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0) := by
    intro n
    have hFqn := hFq n
    have h : Nat.nth (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) (Nat.count (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 5) (7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0))) = 7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0) := by
      apply Nat.nth_count <;> assumption
    rw [hcount n] at h
    exact h
  have hB0 : P1044627375723699757.a 0 = 0 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hB1 : P1044627375723699757.a 1 = 1 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hB2 : P1044627375723699757.a 2 = 2 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hB3 : P1044627375723699757.a 3 = 3 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hB4 : P1044627375723699757.a 4 = 6 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hB5 : P1044627375723699757.a 5 = 7 := by
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by norm_num)]
    rfl
  have hBrec : ∀ n : ℕ, 6 ≤ n → P1044627375723699757.a n = P1044627375723699757.a (n - 1) + P1044627375723699757.a (n - 5) - P1044627375723699757.a (n - 6) := by
    intro n hn
    simp only [P1044627375723699757.a]
    rw [SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 6, 7] : List ℤ) _ (by simpa using hn)]
    simp only []
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have hBE : ∀ n : ℕ, P1044627375723699757.a n = ((7 * (n / 5) + n % 5 + (if n % 5 = 4 then 2 else 0) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [hB0, hB1, hB2, hB3, hB4, hB5]
      · push_neg at hn
        rw [hBrec n hn, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        split_ifs <;> omega
  intro n
  have hA : A047287 (n + 1) = P1044627375723699757.a n := by
    simp only [A047287, Nat.add_sub_cancel]
  rw [hA, hBE n]
  simp only [P17447559717113950550.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [nth_congr hfun n, hnth n]
