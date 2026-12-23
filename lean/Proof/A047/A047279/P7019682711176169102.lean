import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[2*gcd(3, n)]-3-n]` -/
theorem A047279.P7019682711176169102.correct : A047279.P7019682711176169102.Spec := by
  classical
  have hf2 : ∀ j : ℕ, P7019682711176169102.f2 j = if j % 3 = 0 then 6 else 2 := by
    intro j
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    simp only [P7019682711176169102.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec]
    rcases hd with hd | hd | hd <;> rw [hd] <;> decide
  have hsum3 : ∀ k : ℕ, ∑ j ∈ Finset.range (3 * k), P7019682711176169102.f2 j = 10 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have m0 : (3 * k) % 3 = 0 := by omega
      have m1 : (3 * k + 1) % 3 = 1 := by omega
      have m2 : (3 * k + 2) % 3 = 2 := by omega
      rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, hf2 (3 * k), hf2 (3 * k + 1), hf2 (3 * k + 2), m0, m1, m2]
      norm_num <;> ring
  have hsumr : ∀ k r : ℕ, r < 3 → ∑ j ∈ Finset.range (3 * k + r + 1), P7019682711176169102.f2 j = 10 * k + 6 + 2 * r := by
    intro k r hr
    have hd : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have m0 : (3 * k) % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have m2 : (3 * k + 2) % 3 = 2 := by omega
    rcases hd with rfl | rfl | rfl
    · rw [show 3 * k + 0 + 1 = 3 * k + 1 by ring, Finset.sum_range_succ, hsum3 k, hf2 (3 * k), m0]
      norm_num <;> ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum3 k, hf2 (3 * k), hf2 (3 * k + 1), m0, m1]
      norm_num <;> ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hsum3 k, hf2 (3 * k), hf2 (3 * k + 1), hf2 (3 * k + 2), m0, m1, m2]
      norm_num <;> ring
  have hf1form : ∀ k r : ℕ, r < 3 → P7019682711176169102.f1 (3 * k + r) = ((7 * k + 3 + r : ℕ) : ℤ) := by
    intro k r hr
    simp only [P7019682711176169102.f1, SequenceMachineLib.memo_apply]
    rw [hsumr k r hr]
    push_cast
    ring
  have hf1gen : ∀ j : ℕ, P7019682711176169102.f1 j = ((7 * (j / 3) + 3 + j % 3 : ℕ) : ℤ) := by
    intro j
    have h := hf1form (j / 3) (j % 3) (by omega)
    rw [show 3 * (j / 3) + j % 3 = j by omega] at h
    exact h
  have hchar : ∀ x : ℕ, (∀ j, P7019682711176169102.f1 j ≠ (x : ℤ)) ↔ (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push Not at hcon
      obtain ⟨h0, h1, h2, h6⟩ := hcon
      have hbad : x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by omega
      have hex : ∃ j, P7019682711176169102.f1 j = (x : ℤ) := by
        refine ⟨3 * (x / 7) + (x % 7 - 3), ?_⟩
        rw [hf1form (x / 7) (x % 7 - 3) (by omega)]
        have e : 7 * (x / 7) + 3 + (x % 7 - 3) = x := by omega
        rw [e]
      obtain ⟨j, hj⟩ := hex
      exact hx j hj
    · intro hx j hj
      rw [hf1gen j] at hj
      have hxeq : x = 7 * (j / 3) + 3 + j % 3 := by exact_mod_cast hj.symm
      have hTx : x % 7 = 3 + j % 3 := by omega
      have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with hj3 | hj3 | hj3 <;> rcases hx with hx | hx | hx | hx <;> omega
  have hp : (fun x : ℕ => ∀ j, P7019682711176169102.f1 j ≠ (x : ℤ)) = (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) := by
    funext x
    exact propext (hchar x)
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  have hstep7 : ∀ m : ℕ, Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) (m + 7) = Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) m + 4 := by
    intro m
    rw [show m + 7 = m + 6 + 1 by omega, Nat.count_succ, show m + 6 = m + 5 + 1 by omega, Nat.count_succ, show m + 5 = m + 4 + 1 by omega, Nat.count_succ, show m + 4 = m + 3 + 1 by omega, Nat.count_succ, show m + 3 = m + 2 + 1 by omega, Nat.count_succ, show m + 2 = m + 1 + 1 by omega, Nat.count_succ, show m + 1 = m + 0 + 1 by omega, Nat.count_succ]
    have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm | hm <;> simp [Nat.add_mod, hm] <;> omega
  have hcountcore : ∀ k r : ℕ, r < 4 → Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) (7 * k + (if r = 3 then 6 else r)) = 4 * k + r := by
    intro k r hr
    induction k with
    | zero => interval_cases r <;> decide
    | succ k ih =>
      rw [show 7 * (k + 1) + (if r = 3 then 6 else r) = (7 * k + (if r = 3 then 6 else r)) + 7 by ring, hstep7, ih]
      ring
  have hmemcore : ∀ k r : ℕ, r < 4 → ((7 * k + (if r = 3 then 6 else r)) % 7 = 0 ∨ (7 * k + (if r = 3 then 6 else r)) % 7 = 1 ∨ (7 * k + (if r = 3 then 6 else r)) % 7 = 2 ∨ (7 * k + (if r = 3 then 6 else r)) % 7 = 6) := by
    intro k r hr
    have hmod : (7 * k + (if r = 3 then 6 else r)) % 7 = (if r = 3 then 6 else r) % 7 := by omega
    rw [hmod]
    split_ifs with hr3
    · omega
    · omega
  have hcount : ∀ n : ℕ, Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) (7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4)) = n := by
    intro n
    have h := hcountcore (n / 4) (n % 4) (by omega)
    rw [show 4 * (n / 4) + n % 4 = n by omega] at h
    exact h
  have hnthF : ∀ n : ℕ, Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) n = 7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4) := by
    intro n
    have hm : (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) (7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4)) := hmemcore (n / 4) (n % 4) (by omega)
    have h := @Nat.nth_count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6) _ _ hm
    rw [hcount n] at h
    exact h
  have hrec : ∀ n : ℕ, 5 ≤ n → P18291416891113894150.a n = P18291416891113894150.a (n - 1) + P18291416891113894150.a (n - 4) - P18291416891113894150.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simp only [h1, h4, h5, ↓reduceIte] at h
    simpa only [P18291416891113894150.a] using h
  have hseed : ∀ n : ℕ, n < 5 → P18291416891113894150.a n = ((7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4) : ℕ) : ℤ) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hn
    interval_cases n <;> simpa [P18291416891113894150.a] using h
  have hPb : ∀ n : ℕ, P18291416891113894150.a n = ((7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · exact hseed n hn
      · have hn5 : 5 ≤ n := by omega
        rw [hrec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · have e1d : (n - 1) / 4 = n / 4 - 1 := by omega
          have e1m : (n - 1) % 4 = 3 := by omega
          have e4d : (n - 4) / 4 = n / 4 - 1 := by omega
          have e4m : (n - 4) % 4 = 0 := by omega
          have e5d : (n - 5) / 4 = n / 4 - 2 := by omega
          have e5m : (n - 5) % 4 = 3 := by omega
          rw [e1d, e1m, e4d, e4m, e5d, e5m, hr]
          split_ifs <;> push_cast <;> omega
        · have e1d : (n - 1) / 4 = n / 4 := by omega
          have e1m : (n - 1) % 4 = 0 := by omega
          have e4d : (n - 4) / 4 = n / 4 - 1 := by omega
          have e4m : (n - 4) % 4 = 1 := by omega
          have e5d : (n - 5) / 4 = n / 4 - 1 := by omega
          have e5m : (n - 5) % 4 = 0 := by omega
          rw [e1d, e1m, e4d, e4m, e5d, e5m, hr]
          split_ifs <;> push_cast <;> omega
        · have e1d : (n - 1) / 4 = n / 4 := by omega
          have e1m : (n - 1) % 4 = 1 := by omega
          have e4d : (n - 4) / 4 = n / 4 - 1 := by omega
          have e4m : (n - 4) % 4 = 2 := by omega
          have e5d : (n - 5) / 4 = n / 4 - 1 := by omega
          have e5m : (n - 5) % 4 = 1 := by omega
          rw [e1d, e1m, e4d, e4m, e5d, e5m, hr]
          split_ifs <;> push_cast <;> omega
        · have e1d : (n - 1) / 4 = n / 4 := by omega
          have e1m : (n - 1) % 4 = 2 := by omega
          have e4d : (n - 4) / 4 = n / 4 - 1 := by omega
          have e4m : (n - 4) % 4 = 3 := by omega
          have e5d : (n - 5) / 4 = n / 4 - 1 := by omega
          have e5m : (n - 5) % 4 = 2 := by omega
          rw [e1d, e1m, e4d, e4m, e5d, e5m, hr]
          split_ifs <;> push_cast <;> omega
  intro n
  have hA : A047279 (n + 1) = P18291416891113894150.a n := by rfl
  rw [hA, hPb n]
  simp only [P7019682711176169102.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [nth_congr hp n, hnthF n]
