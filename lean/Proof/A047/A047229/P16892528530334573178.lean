import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)-(n+3)]` -/
theorem A047229.P16892528530334573178.correct : A047229.P16892528530334573178.Spec := by
  intro n
  classical
  have hf_dvd : ∀ j : ℕ, 3 ∣ j → P16892528530334573178.f1 j = -3 := by
    intro j hj
    have hlcm : Nat.lcm 3 j = j := by
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd hj (dvd_refl j)
      · exact Nat.dvd_lcm_right 3 j
    simp only [P16892528530334573178.f1, SequenceMachineLib.memo_apply]
    rw [hlcm]
    push_cast
    ring
  have hf_ndvd : ∀ j : ℕ, ¬ 3 ∣ j → P16892528530334573178.f1 j = 2 * (j : ℤ) - 3 := by
    intro j hj
    have hgcd : Nat.gcd 3 j = 1 := by
      have hdvd : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h | h
      · exact h
      · exfalso
        have hdvdj : Nat.gcd 3 j ∣ j := Nat.gcd_dvd_right 3 j
        rw [h] at hdvdj
        exact hj hdvdj
    have hlcm : Nat.lcm 3 j = 3 * j := by
      have h := Nat.gcd_mul_lcm 3 j
      rw [hgcd] at h
      omega
    simp only [P16892528530334573178.f1, SequenceMachineLib.memo_apply]
    rw [hlcm]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, (∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro hp
      constructor
      · intro hx
        have hndvd : ¬ 3 ∣ (x + 3) / 2 := by omega
        have hf := hf_ndvd ((x + 3) / 2) hndvd
        apply hp ((x + 3) / 2)
        rw [hf]
        have hnat : 2 * ((x + 3) / 2) = x + 3 := by omega
        omega
      · intro hx
        have hndvd : ¬ 3 ∣ (x + 3) / 2 := by omega
        have hf := hf_ndvd ((x + 3) / 2) hndvd
        apply hp ((x + 3) / 2)
        rw [hf]
        have hnat : 2 * ((x + 3) / 2) = x + 3 := by omega
        omega
    · intro hx j hj
      by_cases hdvd : 3 ∣ j
      · rw [hf_dvd j hdvd] at hj
        omega
      · rw [hf_ndvd j hdvd] at hj
        obtain ⟨hx1, hx2⟩ := hx
        have hmod : x % 6 = 1 ∨ x % 6 = 5 := by omega
        omega
  have hp0 : ∀ j, P16892528530334573178.f1 j ≠ ((0 : ℕ) : ℤ) :=
    (hp_iff 0).mpr ⟨by norm_num, by norm_num⟩
  have hp1 : ¬ ∀ j, P16892528530334573178.f1 j ≠ ((1 : ℕ) : ℤ) := by
    intro h
    exact ((hp_iff 1).mp h).1 rfl
  have hp2 : ∀ j, P16892528530334573178.f1 j ≠ ((2 : ℕ) : ℤ) :=
    (hp_iff 2).mpr ⟨by norm_num, by norm_num⟩
  have hp3 : ∀ j, P16892528530334573178.f1 j ≠ ((3 : ℕ) : ℤ) :=
    (hp_iff 3).mpr ⟨by norm_num, by norm_num⟩
  have hif : ∀ z : ℕ, (if (∀ j, P16892528530334573178.f1 j ≠ (z : ℤ)) then 1 else 0) =
      if z % 6 = 1 ∨ z % 6 = 5 then 0 else 1 := by
    intro z
    by_cases hz : z % 6 = 1 ∨ z % 6 = 5
    · have hpnot : ¬ ∀ j, P16892528530334573178.f1 j ≠ (z : ℤ) := by
        intro hp
        obtain ⟨h1, h2⟩ := (hp_iff z).mp hp
        rcases hz with h | h <;> omega
      rw [if_pos hz, if_neg hpnot]
    · have hp : ∀ j, P16892528530334573178.f1 j ≠ (z : ℤ) :=
        (hp_iff z).mpr ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
      rw [if_neg hz, if_pos hp]
  have hcount6 : ∀ y : ℕ, Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (y + 6) =
      Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) y + 4 := by
    intro y
    rw [show y + 6 = y + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.count_succ, hif]
    by_cases b0 : y % 6 = 1 ∨ y % 6 = 5 <;> by_cases b1 : (y + 1) % 6 = 1 ∨ (y + 1) % 6 = 5 <;> by_cases b2 : (y + 1 + 1) % 6 = 1 ∨ (y + 1 + 1) % 6 = 5 <;> by_cases b3 : (y + 1 + 1 + 1) % 6 = 1 ∨ (y + 1 + 1 + 1) % 6 = 5 <;> by_cases b4 : (y + 1 + 1 + 1 + 1) % 6 = 1 ∨ (y + 1 + 1 + 1 + 1) % 6 = 5 <;> by_cases b5 : (y + 1 + 1 + 1 + 1 + 1) % 6 = 1 ∨ (y + 1 + 1 + 1 + 1 + 1) % 6 = 5 <;> simp [b0, b1, b2, b3, b4, b5] <;> omega
  have hcount_block : ∀ q r : ℕ, Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (6 * q + r) =
      4 * q + Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) r := by
    intro q r
    induction q with
    | zero => simp
    | succ q IH =>
      rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by ring, hcount6, IH]
      ring
  have hc0 : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) 0 = 0 := by simp
  have hc1 : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Nat.count_succ, Nat.count_zero, if_pos hp0]
  have hc2 : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.count_succ, hc1, if_neg hp1]
  have hc3 : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) 3 = 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.count_succ, hc2, if_pos hp2]
  have hc4 : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) 4 = 3 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.count_succ, hc3, if_pos hp3]
  have hnth_formula : ∀ q r : ℕ, r < 4 →
      Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (4 * q + r) =
        6 * q + (if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 3 else 4) := by
    intro q r hr
    interval_cases r
    · show Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (4 * q + 0) = 6 * q + 0
      have hpc : ∀ j, P16892528530334573178.f1 j ≠ ((6 * q + 0 : ℕ) : ℤ) :=
        (hp_iff _).mpr ⟨by omega, by omega⟩
      have hcc : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (6 * q + 0) = 4 * q + 0 := by
        rw [hcount_block, hc0]
      have h := Nat.nth_count (p := fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) hpc
      rw [hcc] at h
      exact h
    · show Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (4 * q + 1) = 6 * q + 2
      have hpc : ∀ j, P16892528530334573178.f1 j ≠ ((6 * q + 2 : ℕ) : ℤ) :=
        (hp_iff _).mpr ⟨by omega, by omega⟩
      have hcc : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (6 * q + 2) = 4 * q + 1 := by
        rw [hcount_block, hc2]
      have h := Nat.nth_count (p := fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) hpc
      rw [hcc] at h
      exact h
    · show Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (4 * q + 2) = 6 * q + 3
      have hpc : ∀ j, P16892528530334573178.f1 j ≠ ((6 * q + 3 : ℕ) : ℤ) :=
        (hp_iff _).mpr ⟨by omega, by omega⟩
      have hcc : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (6 * q + 3) = 4 * q + 2 := by
        rw [hcount_block, hc3]
      have h := Nat.nth_count (p := fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) hpc
      rw [hcc] at h
      exact h
    · show Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (4 * q + 3) = 6 * q + 4
      have hpc : ∀ j, P16892528530334573178.f1 j ≠ ((6 * q + 4 : ℕ) : ℤ) :=
        (hp_iff _).mpr ⟨by omega, by omega⟩
      have hcc : Nat.count (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) (6 * q + 4) = 4 * q + 3 := by
        rw [hcount_block, hc4]
      have h := Nat.nth_count (p := fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) hpc
      rw [hcc] at h
      exact h
  have hb0 : A047229.P14164567933214653390.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb1 : A047229.P14164567933214653390.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb2 : A047229.P14164567933214653390.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb3 : A047229.P14164567933214653390.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb4 : A047229.P14164567933214653390.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb_rec : ∀ n : ℕ, 5 ≤ n → A047229.P14164567933214653390.a n =
      A047229.P14164567933214653390.a (n - 1) + A047229.P14164567933214653390.a (n - 4) -
        A047229.P14164567933214653390.a (n - 5) := by
    intro n hn
    have hle : ([0, 2, 3, 4, 6] : List ℤ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [A047229.P14164567933214653390.a, h1, h4, h5] using h
  have hb5 : A047229.P14164567933214653390.a 5 = 8 := by
    norm_num [hb_rec 5 (by norm_num), hb0, hb1, hb4]
  have hb6 : A047229.P14164567933214653390.a 6 = 9 := by
    norm_num [hb_rec 6 (by norm_num), hb1, hb2, hb5]
  have hb7 : A047229.P14164567933214653390.a 7 = 10 := by
    norm_num [hb_rec 7 (by norm_num), hb2, hb3, hb6]
  have hshift_b : ∀ n : ℕ, A047229.P14164567933214653390.a (n + 4) =
      A047229.P14164567933214653390.a n + 6 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn4 : n < 4
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    · have hrec := hb_rec (n + 4) (by omega)
      rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 4 = n by omega,
        show n + 4 - 5 = n - 1 by omega] at hrec
      have hIH := IH (n - 1) (by omega)
      rw [show n - 1 + 4 = n + 3 by omega] at hIH
      rw [hrec]
      linarith
  have hb_formula : ∀ q r : ℕ, r < 4 → A047229.P14164567933214653390.a (4 * q + r) =
      ((6 * q + (if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 3 else 4) : ℕ) : ℤ) := by
    intro q r hr
    induction q with
    | zero => interval_cases r <;> norm_num [hb0, hb1, hb2, hb3]
    | succ q IH =>
      have hshift := hshift_b (4 * q + r)
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by ring, hshift, IH]
      push_cast
      ring
  have hRHS : A047229 (n + 1) = A047229.P14164567933214653390.a n := by
    show A047229.P14164567933214653390.a (n + 1 - 1) = A047229.P14164567933214653390.a n
    simp
  have ha_eq : P16892528530334573178.a n =
      Nat.nth (fun x => ∀ j, P16892528530334573178.f1 j ≠ (x : ℤ)) n := by
    simp only [P16892528530334573178.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hdecomp : 4 * (n / 4) + n % 4 = n := by omega
  have hnth := hnth_formula (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
  rw [hdecomp] at hnth
  have hb := hb_formula (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
  rw [hdecomp] at hb
  rw [ha_eq, hnth, hRHS, hb]
