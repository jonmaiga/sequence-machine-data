import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047358(n+1)-1]` -/
theorem A047308.P12203049256052972323.correct : A047308.P12203049256052972323.Spec := by
  classical
  set p : ℕ → Prop := fun x : ℕ => ∀ j, P12203049256052972323.f1 j ≠ (x : ℤ) with hpdef
  have hmod7 : ∀ k s : ℕ, (7 * k + s) % 7 = s % 7 := by
    intro k s
    first
      | omega
      | rw [add_comm (7 * k) s, Nat.add_mul_mod_self_left]
  have hB0 : A047358.P8198623027972847726.a 0 = 2 := by
    unfold A047358.P8198623027972847726.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    simp
  have hBstep : ∀ k : ℕ, 1 ≤ k → A047358.P8198623027972847726.a k = 7 * ((k : ℤ) + 1) - A047358.P8198623027972847726.a (k - 1) - 9 := by
    intro k hk
    have hlen : [(2 : ℤ)].length ≤ k := by
      simp
      exact hk
    have hlt : k - 1 < k := by omega
    have hrec := SequenceMachineLib.rec_of_le [(2 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) hlen
    dsimp only at hrec
    rw [if_pos hlt] at hrec
    exact hrec
  have hBpair : ∀ t : ℕ, A047358.P8198623027972847726.a (2 * t) = 7 * (t : ℤ) + 2 ∧ A047358.P8198623027972847726.a (2 * t + 1) = 7 * (t : ℤ) + 3 := by
    intro t
    induction t with
    | zero =>
      have h1 : A047358.P8198623027972847726.a (2 * 0) = 7 * (((0 : ℕ) : ℤ)) + 2 := by simp [hB0]
      have h2 : A047358.P8198623027972847726.a (2 * 0 + 1) = 7 * (((0 : ℕ) : ℤ)) + 3 := by
        have h := hBstep 1 (by norm_num)
        simp [hB0] at h
        simpa using h
      exact ⟨h1, h2⟩
    | succ t ih =>
      have h1 : A047358.P8198623027972847726.a (2 * (t + 1)) = 7 * (((t + 1 : ℕ) : ℤ)) + 2 := by
        have h := hBstep (2 * (t + 1)) (by omega)
        have e : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
        rw [e, ih.2] at h
        rw [h]
        push_cast
        ring
      have h2 : A047358.P8198623027972847726.a (2 * (t + 1) + 1) = 7 * (((t + 1 : ℕ) : ℤ)) + 3 := by
        have h := hBstep (2 * (t + 1) + 1) (by omega)
        have e : 2 * (t + 1) + 1 - 1 = 2 * (t + 1) := by omega
        rw [e, h1] at h
        rw [h]
        push_cast
        ring
      exact ⟨h1, h2⟩
  have hf : ∀ t : ℕ, P12203049256052972323.f1 (2 * t) = 7 * (t : ℤ) + 1 ∧ P12203049256052972323.f1 (2 * t + 1) = 7 * (t : ℤ) + 2 := by
    intro t
    constructor
    · simp only [P12203049256052972323.f1, SequenceMachineLib.memo_apply, A047358, (show 2 * t + 1 - 1 = 2 * t by omega), (hBpair t).1]
      ring
    · simp only [P12203049256052972323.f1, SequenceMachineLib.memo_apply, A047358, (show 2 * t + 1 + 1 - 1 = 2 * t + 1 by omega), (hBpair t).2]
      ring
  have hpred : ∀ x : ℕ, p x ↔ x % 7 = 0 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    simp only [hpdef]
    constructor
    · intro hx
      have hne1 : x % 7 ≠ 1 := by
        intro hmod
        have hxeq : x = 7 * (x / 7) + 1 := by omega
        apply hx (2 * (x / 7))
        rw [(hf (x / 7)).1]
        exact_mod_cast hxeq.symm
      have hne2 : x % 7 ≠ 2 := by
        intro hmod
        have hxeq : x = 7 * (x / 7) + 2 := by omega
        apply hx (2 * (x / 7) + 1)
        rw [(hf (x / 7)).2]
        exact_mod_cast hxeq.symm
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      omega
    · intro hx j hj
      obtain ⟨t, rfl | rfl⟩ : ∃ t : ℕ, j = 2 * t ∨ j = 2 * t + 1 := ⟨j / 2, by omega⟩
      · rw [(hf t).1] at hj
        have hxeq : x = 7 * t + 1 := by exact_mod_cast hj.symm
        rw [hxeq] at hx
        have hm : (7 * t + 1) % 7 = 1 := by
          have h := hmod7 t 1
          simpa using h
        rw [hm] at hx
        norm_num at hx
      · rw [(hf t).2] at hj
        have hxeq : x = 7 * t + 2 := by exact_mod_cast hj.symm
        rw [hxeq] at hx
        have hm : (7 * t + 2) % 7 = 2 := by
          have h := hmod7 t 2
          simpa using h
        rw [hm] at hx
        norm_num at hx
  have hp0 : p 0 := by
    rw [hpred]
    decide
  have hp3 : p 3 := by
    rw [hpred]
    decide
  have hp4 : p 4 := by
    rw [hpred]
    decide
  have hp5 : p 5 := by
    rw [hpred]
    decide
  have hp6 : p 6 := by
    rw [hpred]
    decide
  have hinf : {x | p x}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k)
    · intro a b hab
      dsimp only at hab
      omega
    · intro k
      show p (7 * k)
      rw [hpred]
      have hm : (7 * k) % 7 = 0 := by
        have h := hmod7 k 0
        simpa using h
      rw [hm]
      simp
  have hexpand7 : ∀ m : ℕ, Nat.count p (m + 7) = Nat.count p m + (if p m then 1 else 0) + (if p (m + 1) then 1 else 0) + (if p (m + 2) then 1 else 0) + (if p (m + 3) then 1 else 0) + (if p (m + 4) then 1 else 0) + (if p (m + 5) then 1 else 0) + (if p (m + 6) then 1 else 0) := by
    intro m
    rw [show m + 7 = (m + 6) + 1 by omega, Nat.count_succ, show m + 6 = (m + 5) + 1 by omega, Nat.count_succ, show m + 5 = (m + 4) + 1 by omega, Nat.count_succ, show m + 4 = (m + 3) + 1 by omega, Nat.count_succ, show m + 3 = (m + 2) + 1 by omega, Nat.count_succ, show m + 2 = (m + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
  have hcount_mul : ∀ k : ℕ, Nat.count p (7 * k) = 5 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 7 * (k + 1) = 7 * k + 7 := by ring
      rw [e, hexpand7, ih]
      have hm0 : (7 * k) % 7 = 0 := by
        have h := hmod7 k 0
        simpa using h
      have hm1 : (7 * k + 1) % 7 = 1 := by
        have h := hmod7 k 1
        simpa using h
      have hm2 : (7 * k + 2) % 7 = 2 := by
        have h := hmod7 k 2
        simpa using h
      have hm3 : (7 * k + 3) % 7 = 3 := by
        have h := hmod7 k 3
        simpa using h
      have hm4 : (7 * k + 4) % 7 = 4 := by
        have h := hmod7 k 4
        simpa using h
      have hm5 : (7 * k + 5) % 7 = 5 := by
        have h := hmod7 k 5
        simpa using h
      have hm6 : (7 * k + 6) % 7 = 6 := by
        have h := hmod7 k 6
        simpa using h
      have hpp0 : p (7 * k) := (hpred _).2 (by rw [hm0]; exact Or.inl rfl)
      have hpp3 : p (7 * k + 3) := (hpred _).2 (by rw [hm3]; exact Or.inr (Or.inl rfl))
      have hpp4 : p (7 * k + 4) := (hpred _).2 (by rw [hm4]; exact Or.inr (Or.inr (Or.inl rfl)))
      have hpp5 : p (7 * k + 5) := (hpred _).2 (by rw [hm5]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hpp6 : p (7 * k + 6) := (hpred _).2 (by rw [hm6]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hnp1 : ¬ p (7 * k + 1) := by
        rw [hpred, hm1]
        decide
      have hnp2 : ¬ p (7 * k + 2) := by
        rw [hpred, hm2]
        decide
      simp [hpp0, hnp1, hnp2, hpp3, hpp4, hpp5, hpp6] <;> ring
  have hcount_block : ∀ k s : ℕ, Nat.count p (7 * k + s) = 5 * k + Nat.count p s := by
    intro k s
    induction s with
    | zero => simp [hcount_mul k]
    | succ s ih =>
      rw [show 7 * k + (s + 1) = (7 * k + s) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
      have hpeq : p (7 * k + s) ↔ p s := by
        rw [hpred, hpred, hmod7 k s]
      rw [hpeq]
      omega
  have hc0 : Nat.count p 0 = 0 := by simp
  have hc1 : Nat.count p 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by omega, Nat.count_succ]
    simp [hpred]
  have hc2 : Nat.count p 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by omega, Nat.count_succ]
    simp [hpred, hc1]
  have hc3 : Nat.count p 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by omega, Nat.count_succ]
    simp [hpred, hc2]
  have hc4 : Nat.count p 4 = 2 := by
    rw [show (4 : ℕ) = 3 + 1 by omega, Nat.count_succ]
    simp [hpred, hc3]
  have hc5 : Nat.count p 5 = 3 := by
    rw [show (5 : ℕ) = 4 + 1 by omega, Nat.count_succ]
    simp [hpred, hc4]
  have hc6 : Nat.count p 6 = 4 := by
    rw [show (6 : ℕ) = 5 + 1 by omega, Nat.count_succ]
    simp [hpred, hc5]
  have key : ∀ (n c : ℕ), Nat.count p c = n → p c → Nat.nth p n = c := by
    intro n c hc hpc
    have hnthc : Nat.nth p (Nat.count p c) = c := by
      first
        | exact Nat.nth_count hpc hinf
        | exact Nat.nth_count hinf hpc
        | exact Nat.nth_count_of_infinite hinf hpc
        | exact Nat.nth_count_of_infinite hpc hinf
        | exact Nat.nth_count hpc
        | exact Nat.nth_count_of_infinite hpc
    rw [hc] at hnthc
    exact hnthc
  have ha : ∀ n : ℕ, P12203049256052972323.a n = Nat.nth p n := by
    intro n
    simp only [P12203049256052972323.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hpdef]
  have hnth_block : ∀ (k off cnt : ℕ), Nat.count p off = cnt → p off → Nat.nth p (5 * k + cnt) = 7 * k + off := by
    intro k off cnt hc hp_off
    apply key
    · rw [hcount_block k off, hc]
    · have hdisj := (hpred off).1 hp_off
      rw [hpred, hmod7 k off]
      exact hdisj
  have hceil5 : ∀ k r : ℕ, r < 5 → ⌈(((5 * k + r : ℕ) : ℚ) / 5)⌉ = (k : ℤ) + (if r = 0 then 0 else 1) := by
    intro k r hr
    have hrq : (r : ℚ) < 5 := by exact_mod_cast hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl]
      have hval : (((5 * k + 0 : ℕ) : ℚ) / 5) = (k : ℚ) := by
        push_cast
        ring
      rw [hval]
      simp
    · rw [if_neg hr0]
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr0q : (0 : ℚ) < r := by exact_mod_cast hrpos
      rw [Int.ceil_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r := ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
  simp only [ha, A047308, (show 5 * k + r + 1 - 1 = 5 * k + r by omega), A047308.P17500574212671478449.a, SequenceMachineLib.memo_apply, hceil5 k r hr]
  interval_cases r
  · rw [hnth_block k 0 0 hc0 hp0]
    simp <;> push_cast <;> ring
  · rw [hnth_block k 3 1 hc3 hp3]
    simp <;> push_cast <;> ring
  · rw [hnth_block k 4 2 hc4 hp4]
    simp <;> push_cast <;> ring
  · rw [hnth_block k 5 3 hc5 hp5]
    simp <;> push_cast <;> ring
  · rw [hnth_block k 6 4 hc6 hp6]
    simp <;> push_cast <;> ring
