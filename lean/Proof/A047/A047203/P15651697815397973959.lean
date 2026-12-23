import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, n*gcd(5, 1-n)]` -/
theorem A047203.P15651697815397973959.correct : A047203.P15651697815397973959.Spec := by
  intro n
  set f : ℕ → ℕ := fun n => 5 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 4) with hf_def
  set pMod : ℕ → Prop := fun j => j % 5 ≠ 1 with hpMod_def
  have hf_apply : ∀ k, f k = 5 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 4) := by
    intro k
    simp only [hf_def]
  have hpMod_apply : ∀ j, pMod j ↔ j % 5 ≠ 1 := by
    intro j
    simp only [hpMod_def]
  have hf0 : ∀ q, f (4 * q) = 5 * q := by
    intro q
    rw [hf_apply, show (4 * q) / 4 = q by omega, show (4 * q) % 4 = 0 by omega]
    simp
  have hf1 : ∀ q, f (4 * q + 1) = 5 * q + 2 := by
    intro q
    rw [hf_apply, show (4 * q + 1) / 4 = q by omega, show (4 * q + 1) % 4 = 1 by omega]
    simp
  have hf2 : ∀ q, f (4 * q + 2) = 5 * q + 3 := by
    intro q
    rw [hf_apply, show (4 * q + 2) / 4 = q by omega, show (4 * q + 2) % 4 = 2 by omega]
    simp
  have hf3 : ∀ q, f (4 * q + 3) = 5 * q + 4 := by
    intro q
    rw [hf_apply, show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega]
    simp
  have hf_mod : ∀ n, pMod (f n) := by
    intro n
    rw [hpMod_apply]
    have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hdisj : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hdisj with hr | hr | hr | hr
    · have hn : n = 4 * (n / 4) := by omega
      have hfn : f n = 5 * (n / 4) + 0 := by
        have h := hf0 (n / 4)
        rw [← hn] at h
        simpa using h
      rw [hfn]
      have e : (5 * (n / 4) + 0) % 5 = 0 := by omega
      omega
    · have hn : n = 4 * (n / 4) + 1 := by omega
      have hfn : f n = 5 * (n / 4) + 2 := by
        have h := hf1 (n / 4)
        rwa [← hn] at h
      rw [hfn]
      have e : (5 * (n / 4) + 2) % 5 = 2 := by omega
      omega
    · have hn : n = 4 * (n / 4) + 2 := by omega
      have hfn : f n = 5 * (n / 4) + 3 := by
        have h := hf2 (n / 4)
        rwa [← hn] at h
      rw [hfn]
      have e : (5 * (n / 4) + 3) % 5 = 3 := by omega
      omega
    · have hn : n = 4 * (n / 4) + 3 := by omega
      have hfn : f n = 5 * (n / 4) + 4 := by
        have h := hf3 (n / 4)
        rwa [← hn] at h
      rw [hfn]
      have e : (5 * (n / 4) + 4) % 5 = 4 := by omega
      omega
  have hcount5 : ∀ m, Nat.count pMod (m + 5) = Nat.count pMod m + 4 := by
    intro m
    have s0 := Nat.count_succ pMod m
    have s1 := Nat.count_succ pMod (m + 1)
    have s2 := Nat.count_succ pMod (m + 2)
    have s3 := Nat.count_succ pMod (m + 3)
    have s4 := Nat.count_succ pMod (m + 4)
    rw [show m + 5 = (m + 4) + 1 by omega, s4, show m + 4 = (m + 3) + 1 by omega, s3, show m + 3 = (m + 2) + 1 by omega, s2, show m + 2 = (m + 1) + 1 by omega, s1, s0]
    have hlt : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hm with hm | hm | hm | hm | hm
    · have e0 : m % 5 = 0 := hm
      have e1 : (m + 1) % 5 = 1 := by omega
      have e2 : ((m + 1) + 1) % 5 = 2 := by omega
      have e3 : ((m + 2) + 1) % 5 = 3 := by omega
      have e4 : ((m + 3) + 1) % 5 = 4 := by omega
      simp [hpMod_apply, e0, e1, e2, e3, e4] <;> omega
    · have e0 : m % 5 = 1 := hm
      have e1 : (m + 1) % 5 = 2 := by omega
      have e2 : ((m + 1) + 1) % 5 = 3 := by omega
      have e3 : ((m + 2) + 1) % 5 = 4 := by omega
      have e4 : ((m + 3) + 1) % 5 = 0 := by omega
      simp [hpMod_apply, e0, e1, e2, e3, e4] <;> omega
    · have e0 : m % 5 = 2 := hm
      have e1 : (m + 1) % 5 = 3 := by omega
      have e2 : ((m + 1) + 1) % 5 = 4 := by omega
      have e3 : ((m + 2) + 1) % 5 = 0 := by omega
      have e4 : ((m + 3) + 1) % 5 = 1 := by omega
      simp [hpMod_apply, e0, e1, e2, e3, e4] <;> omega
    · have e0 : m % 5 = 3 := hm
      have e1 : (m + 1) % 5 = 4 := by omega
      have e2 : ((m + 1) + 1) % 5 = 0 := by omega
      have e3 : ((m + 2) + 1) % 5 = 1 := by omega
      have e4 : ((m + 3) + 1) % 5 = 2 := by omega
      simp [hpMod_apply, e0, e1, e2, e3, e4] <;> omega
    · have e0 : m % 5 = 4 := hm
      have e1 : (m + 1) % 5 = 0 := by omega
      have e2 : ((m + 1) + 1) % 5 = 1 := by omega
      have e3 : ((m + 2) + 1) % 5 = 2 := by omega
      have e4 : ((m + 3) + 1) % 5 = 3 := by omega
      simp [hpMod_apply, e0, e1, e2, e3, e4] <;> omega
  have hcount_block : ∀ q t, Nat.count pMod (5 * q + t) = 4 * q + Nat.count pMod t := by
    intro q t
    induction q with
    | zero => simp
    | succ q IH =>
      have e : 5 * (q + 1) + t = (5 * q + t) + 5 := by ring
      rw [e, hcount5, IH]
      ring
  have hc0 : Nat.count pMod 0 = 0 := Nat.count_zero pMod
  have hc1 : Nat.count pMod 1 = 1 := by
    show Nat.count pMod (0 + 1) = 1
    rw [Nat.count_succ, hc0]
    simp [hpMod_apply]
  have hc2 : Nat.count pMod 2 = 1 := by
    show Nat.count pMod (1 + 1) = 1
    rw [Nat.count_succ, hc1]
    simp [hpMod_apply]
  have hc3 : Nat.count pMod 3 = 2 := by
    show Nat.count pMod (2 + 1) = 2
    rw [Nat.count_succ, hc2]
    simp [hpMod_apply]
  have hc4 : Nat.count pMod 4 = 3 := by
    show Nat.count pMod (3 + 1) = 3
    rw [Nat.count_succ, hc3]
    simp [hpMod_apply]
  have hcount_f : ∀ n, Nat.count pMod (f n) = n := by
    intro n
    have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hdisj : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hdisj with hr | hr | hr | hr
    · have hn : n = 4 * (n / 4) := by omega
      have hfn : f n = 5 * (n / 4) + 0 := by
        have h := hf0 (n / 4)
        rw [← hn] at h
        simpa using h
      rw [hfn, hcount_block, hc0]
      omega
    · have hn : n = 4 * (n / 4) + 1 := by omega
      have hfn : f n = 5 * (n / 4) + 2 := by
        have h := hf1 (n / 4)
        rwa [← hn] at h
      rw [hfn, hcount_block, hc2]
      omega
    · have hn : n = 4 * (n / 4) + 2 := by omega
      have hfn : f n = 5 * (n / 4) + 3 := by
        have h := hf2 (n / 4)
        rwa [← hn] at h
      rw [hfn, hcount_block, hc3]
      omega
    · have hn : n = 4 * (n / 4) + 3 := by omega
      have hfn : f n = 5 * (n / 4) + 4 := by
        have h := hf3 (n / 4)
        rwa [← hn] at h
      rw [hfn, hcount_block, hc4]
      omega
  have hnth_mod : ∀ n, Nat.nth pMod n = f n := by
    intro n
    have h := Nat.nth_count (hf_mod n)
    rw [hcount_f n] at h
    exact h
  have hp : ∀ j, (A047203.P15651697815397973959.f1 j = A047203.P15651697815397973959.f2 j) ↔ j % 5 ≠ 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [A047203.P15651697815397973959.f1, A047203.P15651697815397973959.f2, SequenceMachineLib.memo_apply]
      decide
    · have hj1 : 1 ≤ j := by omega
      have hnatAbs : (1 - (j : ℤ)).natAbs = j - 1 := by
        have hcastsub : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
          rw [Nat.cast_sub hj1]
          simp
        have hneg : (1 - (j : ℤ)) = -(((j - 1 : ℕ) : ℤ)) := by
          rw [hcastsub]
          ring
        rw [hneg]
        simp
      have h5iff : (5 ∣ (1 - (j : ℤ)).natAbs) ↔ j % 5 = 1 := by
        rw [hnatAbs]
        constructor
        · intro h
          obtain ⟨k, hk⟩ := h
          omega
        · intro h
          refine ⟨j / 5, ?_⟩
          omega
      have hprime : Nat.Prime 5 := by norm_num
      have hdvd5 : Int.gcd 5 (1 - (j : ℤ)) ∣ 5 := Nat.gcd_dvd_left _ _
      have hdvd : Int.gcd 5 (1 - (j : ℤ)) ∣ (1 - (j : ℤ)).natAbs := Nat.gcd_dvd_right _ _
      have hcases : Int.gcd 5 (1 - (j : ℤ)) = 1 ∨ Int.gcd 5 (1 - (j : ℤ)) = 5 := (Nat.dvd_prime hprime).mp hdvd5
      simp only [A047203.P15651697815397973959.f1, A047203.P15651697815397973959.f2, SequenceMachineLib.memo_apply]
      by_cases hjmod : j % 5 = 1
      · have h5dvd : 5 ∣ (1 - (j : ℤ)).natAbs := h5iff.mpr hjmod
        have hgcd : Int.gcd 5 (1 - (j : ℤ)) = 5 := Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl 5) h5dvd)
        rw [hgcd]
        have hne : j ≠ j * 5 := by omega
        simp [hne, hjmod]
      · have hnot5 : ¬ 5 ∣ (1 - (j : ℤ)).natAbs := fun h => hjmod (h5iff.mp h)
        have hgcd : Int.gcd 5 (1 - (j : ℤ)) = 1 := by
          rcases hcases with h | h
          · exact h
          · exfalso
            apply hnot5
            rw [← h]
            exact hdvd
        rw [hgcd]
        simp [hjmod]
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q], (∀ j, p j ↔ q j) → ∀ k, Nat.nth p k = Nat.nth q k := by
    intro p q instp instq h k
    have hpq : p = q := funext fun j => propext (h j)
    subst hpq
    rfl
  have hp_raw_mod : ∀ j, (fun j => A047203.P15651697815397973959.f1 j = A047203.P15651697815397973959.f2 j) j ↔ pMod j := by
    intro j
    exact (hp j).trans (hpMod_apply j).symm
  have hnth_raw : ∀ n, Nat.nth (fun j => A047203.P15651697815397973959.f1 j = A047203.P15651697815397973959.f2 j) n = f n := by
    intro n
    rw [nth_congr hp_raw_mod n]
    exact hnth_mod n
  have hRec : ∀ n, A047203.P9378854928714187791.a n = ((f n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn5 : n < 5
      · interval_cases n <;> simp [A047203.P9378854928714187791.a, hf_apply, SequenceMachineLib.rec_of_lt]
      · have hstep : A047203.P9378854928714187791.a n = A047203.P9378854928714187791.a (n - 1) + A047203.P9378854928714187791.a (n - 4) - A047203.P9378854928714187791.a (n - 5) := by
          simp only [A047203.P9378854928714187791.a]
          rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
          simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
        rw [hstep, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
        have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have hdisj : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hdisj with hr | hr | hr | hr
        · have hn : n = 4 * (n / 4) := by omega
          have hfn : f n = 5 * (n / 4) := by
            have h := hf0 (n / 4)
            rwa [← hn] at h
          have e1 : n - 1 = 4 * ((n / 4) - 1) + 3 := by omega
          have e4 : n - 4 = 4 * ((n / 4) - 1) := by omega
          have e5 : n - 5 = 4 * ((n / 4) - 2) + 3 := by omega
          rw [hfn, e1, e4, e5, hf3, hf0, hf3]
          omega
        · have hn : n = 4 * (n / 4) + 1 := by omega
          have hfn : f n = 5 * (n / 4) + 2 := by
            have h := hf1 (n / 4)
            rwa [← hn] at h
          have e1 : n - 1 = 4 * (n / 4) := by omega
          have e4 : n - 4 = 4 * ((n / 4) - 1) + 1 := by omega
          have e5 : n - 5 = 4 * ((n / 4) - 1) := by omega
          rw [hfn, e1, e4, e5, hf0, hf1, hf0]
          omega
        · have hn : n = 4 * (n / 4) + 2 := by omega
          have hfn : f n = 5 * (n / 4) + 3 := by
            have h := hf2 (n / 4)
            rwa [← hn] at h
          have e1 : n - 1 = 4 * (n / 4) + 1 := by omega
          have e4 : n - 4 = 4 * ((n / 4) - 1) + 2 := by omega
          have e5 : n - 5 = 4 * ((n / 4) - 1) + 1 := by omega
          rw [hfn, e1, e4, e5, hf1, hf2, hf1]
          omega
        · have hn : n = 4 * (n / 4) + 3 := by omega
          have hfn : f n = 5 * (n / 4) + 4 := by
            have h := hf3 (n / 4)
            rwa [← hn] at h
          have e1 : n - 1 = 4 * (n / 4) + 2 := by omega
          have e4 : n - 4 = 4 * ((n / 4) - 1) + 3 := by omega
          have e5 : n - 5 = 4 * ((n / 4) - 1) + 2 := by omega
          rw [hfn, e1, e4, e5, hf2, hf3, hf2]
          omega
  simp only [A047203.P15651697815397973959.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047203, Nat.add_sub_cancel]
  rw [hnth_raw]
  exact (hRec n).symm
