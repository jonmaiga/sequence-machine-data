import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047296(n+1)]` -/
theorem A047388.P6163622617095748815.correct : A047388.P6163622617095748815.Spec := by
  classical
  set A : ℕ → ℤ := A047296.P14236419836244817206.a with hAdef
  set B : ℕ → ℤ := A047388.P13589031924745103338.a with hBdef
  set P : ℕ → Prop := fun x => ∀ j, P6163622617095748815.f1 j ≠ (x : ℤ) with hPdef
  have hArec : ∀ m, 4 ≤ m → A m = A (m - 1) + A (m - 3) - A (m - 4) := by
    intro m hm
    have hlen : ([3, 4, 6, 10] : List ℤ).length ≤ m := by simpa using hm
    rw [hAdef]
    unfold A047296.P14236419836244817206.a
    rw [SequenceMachineLib.rec_of_le ([3, 4, 6, 10] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) hlen]
    have hm1 : m - 1 < m := by omega
    have hm3 : m - 3 < m := by omega
    have hm4 : m - 4 < m := by omega
    simp [hm1, hm3, hm4]
  have hBrec : ∀ m, 5 ≤ m → B m = B (m - 1) + B (m - 4) - B (m - 5) := by
    intro m hm
    have hlen : ([0, 1, 2, 5, 7] : List ℤ).length ≤ m := by simpa using hm
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_le ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) hlen]
    have hm1 : m - 1 < m := by omega
    have hm4 : m - 4 < m := by omega
    have hm5 : m - 5 < m := by omega
    simp [hm1, hm4, hm5]
  have hA0 : A 0 = 3 := by
    rw [hAdef]
    unfold A047296.P14236419836244817206.a
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)]
    rfl
  have hA1 : A 1 = 4 := by
    rw [hAdef]
    unfold A047296.P14236419836244817206.a
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)]
    rfl
  have hA2 : A 2 = 6 := by
    rw [hAdef]
    unfold A047296.P14236419836244817206.a
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)]
    rfl
  have hA3 : A 3 = 10 := by
    rw [hAdef]
    unfold A047296.P14236419836244817206.a
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 6, 10] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([3, 4, 6, 10] : List ℤ).length by decide)]
    rfl
  have hB0 : B 0 = 0 := by
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([0, 1, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hB1 : B 1 = 1 := by
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([0, 1, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hB2 : B 2 = 2 := by
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([0, 1, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hB3 : B 3 = 5 := by
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([0, 1, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hB4 : B 4 = 7 := by
    rw [hBdef]
    unfold A047388.P13589031924745103338.a
    rw [SequenceMachineLib.rec_of_lt ([0, 1, 2, 5, 7] : List ℤ)
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([0, 1, 2, 5, 7] : List ℤ).length by decide)]
    rfl
  have hAstep3 : ∀ n, A (n + 3) = A n + 7 ∧ A (n + 4) = A (n + 1) + 7 ∧
      A (n + 5) = A (n + 2) + 7 := by
    intro n
    induction n with
    | zero =>
      have h4 : A 4 = 11 := by
        have h := hArec 4 (by norm_num)
        norm_num [hA3, hA1, hA0] at h
        exact h
      have h5 : A 5 = 13 := by
        have h := hArec 5 (by norm_num)
        norm_num [h4, hA2, hA1] at h
        exact h
      refine ⟨?_, ?_, ?_⟩
      · norm_num [hA3, hA0]
      · norm_num [h4, hA1]
      · norm_num [h5, hA2]
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨i2, i3, ?_⟩
      have hrec := hArec (n + 6) (by omega)
      rw [show n + 6 - 1 = n + 5 by omega, show n + 6 - 3 = n + 3 by omega,
        show n + 6 - 4 = n + 2 by omega] at hrec
      show A (n + 6) = A (n + 3) + 7
      rw [hrec, i3]
      ring
  have hBstep4 : ∀ n, B (n + 4) = B n + 7 ∧ B (n + 5) = B (n + 1) + 7 ∧
      B (n + 6) = B (n + 2) + 7 ∧ B (n + 7) = B (n + 3) + 7 := by
    intro n
    induction n with
    | zero =>
      have h5 : B 5 = 8 := by
        have h := hBrec 5 (by norm_num)
        norm_num [hB4, hB1, hB0] at h
        exact h
      have h6 : B 6 = 9 := by
        have h := hBrec 6 (by norm_num)
        norm_num [h5, hB2, hB1] at h
        exact h
      have h7 : B 7 = 12 := by
        have h := hBrec 7 (by norm_num)
        norm_num [h6, hB3, hB2] at h
        exact h
      refine ⟨?_, ?_, ?_, ?_⟩
      · norm_num [hB4, hB0]
      · norm_num [h5, hB1]
      · norm_num [h6, hB2]
      · norm_num [h7, hB3]
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨i2, i3, i4, ?_⟩
      have hrec := hBrec (n + 8) (by omega)
      rw [show n + 8 - 1 = n + 7 by omega, show n + 8 - 4 = n + 4 by omega,
        show n + 8 - 5 = n + 3 by omega] at hrec
      show B (n + 8) = B (n + 4) + 7
      rw [hrec, i4]
      ring
  have hAform : ∀ k, A (3 * k) = 3 + 7 * (k : ℤ) ∧ A (3 * k + 1) = 4 + 7 * (k : ℤ) ∧
      A (3 * k + 2) = 6 + 7 * (k : ℤ) := by
    intro k
    induction k with
    | zero => simp [hA0, hA1, hA2]
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hs := hAstep3 (3 * k)
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) = 3 * k + 3 by ring, hs.1, h0]; push_cast; ring
      · rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring, hs.2.1, h1]; push_cast; ring
      · rw [show 3 * (k + 1) + 2 = 3 * k + 5 by ring, hs.2.2, h2]; push_cast; ring
  have hBform : ∀ k, B (4 * k) = 7 * (k : ℤ) ∧ B (4 * k + 1) = 1 + 7 * (k : ℤ) ∧
      B (4 * k + 2) = 2 + 7 * (k : ℤ) ∧ B (4 * k + 3) = 5 + 7 * (k : ℤ) := by
    intro k
    induction k with
    | zero => simp [hB0, hB1, hB2, hB3]
    | succ k ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hs := hBstep4 (4 * k)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k + 1) = 4 * k + 4 by ring, hs.1, h0]; push_cast; ring
      · rw [show 4 * (k + 1) + 1 = 4 * k + 5 by ring, hs.2.1, h1]; push_cast; ring
      · rw [show 4 * (k + 1) + 2 = 4 * k + 6 by ring, hs.2.2.1, h2]; push_cast; ring
      · rw [show 4 * (k + 1) + 3 = 4 * k + 7 by ring, hs.2.2.2, h3]; push_cast; ring
  have hf1 : ∀ j, P6163622617095748815.f1 j = A j := by
    intro j
    rw [hAdef]
    simp [P6163622617095748815.f1, A047296]
  have hAmem : ∀ x : ℕ, (∃ j, P6163622617095748815.f1 j = (x : ℤ)) ↔
      x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      rw [hf1] at hj
      obtain ⟨k, r, hr, hj_eq⟩ : ∃ k r, r < 3 ∧ j = 3 * k + r :=
        ⟨j / 3, j % 3, by omega, by omega⟩
      subst hj_eq
      interval_cases r
      · simp only [Nat.add_zero] at hj
        rw [(hAform k).1] at hj
        have hx : x = 3 + 7 * k := by exact_mod_cast hj.symm
        omega
      · rw [(hAform k).2.1] at hj
        have hx : x = 4 + 7 * k := by exact_mod_cast hj.symm
        omega
      · rw [(hAform k).2.2] at hj
        have hx : x = 6 + 7 * k := by exact_mod_cast hj.symm
        omega
    · intro hx
      rcases hx with h | h | h
      · refine ⟨3 * (x / 7), ?_⟩
        rw [hf1, (hAform _).1]
        have hn : x = 3 + 7 * (x / 7) := by omega
        have hcast : ((3 + 7 * (x / 7) : ℕ) : ℤ) = (x : ℤ) := by
          exact_mod_cast hn.symm
        push_cast at hcast
        omega
      · refine ⟨3 * (x / 7) + 1, ?_⟩
        rw [hf1, (hAform _).2.1]
        have hn : x = 4 + 7 * (x / 7) := by omega
        have hcast : ((4 + 7 * (x / 7) : ℕ) : ℤ) = (x : ℤ) := by
          exact_mod_cast hn.symm
        push_cast at hcast
        omega
      · refine ⟨3 * (x / 7) + 2, ?_⟩
        rw [hf1, (hAform _).2.2]
        have hn : x = 6 + 7 * (x / 7) := by omega
        have hcast : ((6 + 7 * (x / 7) : ℕ) : ℤ) = (x : ℤ) := by
          exact_mod_cast hn.symm
        push_cast at hcast
        omega
  have hp_iff : ∀ x : ℕ, P x ↔ x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 5 := by
    intro x
    have hlt : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hPnot : P x ↔ ¬ (∃ j, P6163622617095748815.f1 j = (x : ℤ)) := by
      simp [hPdef]
    rw [hPnot, hAmem x]
    omega
  have hP_of : ∀ m, m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 5 → P m := by
    intro m hm
    exact (hp_iff m).mpr hm
  have hN_of : ∀ m, m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 6 → ¬ P m := by
    intro m hm
    rw [hp_iff]
    omega
  set b : ℕ → ℕ := fun n => 7 * (n / 4) +
    (if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else if n % 4 = 2 then 2 else 5) with hbdef
  have hb0 : ∀ k, b (4 * k) = 7 * k := by
    intro k
    have hd : (4 * k) / 4 = k := by omega
    have hm : (4 * k) % 4 = 0 := by omega
    simp [hbdef, hd, hm]
  have hb1 : ∀ k, b (4 * k + 1) = 7 * k + 1 := by
    intro k
    have hd : (4 * k + 1) / 4 = k := by omega
    have hm : (4 * k + 1) % 4 = 1 := by omega
    simp [hbdef, hd, hm]
  have hb2 : ∀ k, b (4 * k + 2) = 7 * k + 2 := by
    intro k
    have hd : (4 * k + 2) / 4 = k := by omega
    have hm : (4 * k + 2) % 4 = 2 := by omega
    simp [hbdef, hd, hm]
  have hb3 : ∀ k, b (4 * k + 3) = 7 * k + 5 := by
    intro k
    have hd : (4 * k + 3) / 4 = k := by omega
    have hm : (4 * k + 3) % 4 = 3 := by omega
    simp [hbdef, hd, hm]
  have hbB : ∀ n, B n = (b n : ℤ) := by
    intro n
    obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
      ⟨n / 4, n % 4, by omega, by omega⟩
    subst hn
    interval_cases r
    · rw [show 4 * k + 0 = 4 * k by ring, hb0 k, (hBform k).1]; push_cast; ring
    · rw [hb1 k, (hBform k).2.1]; push_cast; ring
    · rw [hb2 k, (hBform k).2.2.1]; push_cast; ring
    · rw [hb3 k, (hBform k).2.2.2]; push_cast; ring
  have hbP : ∀ n, P (b n) := by
    intro n
    rw [hp_iff]
    obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
      ⟨n / 4, n % 4, by omega, by omega⟩
    subst hn
    interval_cases r
    · rw [show 4 * k + 0 = 4 * k by ring, hb0 k]; omega
    · rw [hb1 k]; omega
    · rw [hb2 k]; omega
    · rw [hb3 k]; omega
  have hcsP : ∀ m, P m → Nat.count P (m + 1) = Nat.count P m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcsN : ∀ m, ¬ P m → Nat.count P (m + 1) = Nat.count P m := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount : ∀ n, Nat.count P (b n) = n := by
    intro n
    induction n with
    | zero =>
      have hbz : b 0 = 0 := by simp [hbdef]
      rw [hbz]
      simp
    | succ n ih =>
      obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
        ⟨n / 4, n % 4, by omega, by omega⟩
      subst hn
      interval_cases r
      · simp only [Nat.add_zero] at ih ⊢
        rw [hb1 k]
        rw [hb0 k] at ih
        have hP0 : P (7 * k) := by apply hP_of; omega
        rw [hcsP (7 * k) hP0, ih] <;> omega
      · rw [show 4 * k + 1 + 1 = 4 * k + 2 by ring, hb2 k]
        rw [hb1 k] at ih
        have hP1 : P (7 * k + 1) := by apply hP_of; omega
        rw [show 7 * k + 2 = (7 * k + 1) + 1 by ring, hcsP (7 * k + 1) hP1, ih] <;> omega
      · rw [show 4 * k + 2 + 1 = 4 * k + 3 by ring, hb3 k]
        rw [hb2 k] at ih
        have hP2 : P (7 * k + 2) := by apply hP_of; omega
        have hN3 : ¬ P (7 * k + 3) := by apply hN_of; omega
        have hN4 : ¬ P (7 * k + 4) := by apply hN_of; omega
        rw [show 7 * k + 5 = (7 * k + 4) + 1 by ring, hcsN (7 * k + 4) hN4,
          show 7 * k + 4 = (7 * k + 3) + 1 by ring, hcsN (7 * k + 3) hN3,
          show 7 * k + 3 = (7 * k + 2) + 1 by ring, hcsP (7 * k + 2) hP2, ih] <;> omega
      · rw [show 4 * k + 3 + 1 = 4 * (k + 1) by ring, hb0 (k + 1)]
        rw [hb3 k] at ih
        have hP5 : P (7 * k + 5) := by apply hP_of; omega
        have hN6 : ¬ P (7 * k + 6) := by apply hN_of; omega
        rw [show 7 * (k + 1) = 7 * k + 7 by ring,
          show 7 * k + 7 = (7 * k + 6) + 1 by ring, hcsN (7 * k + 6) hN6,
          show 7 * k + 6 = (7 * k + 5) + 1 by ring, hcsP (7 * k + 5) hP5, ih] <;> omega
  have hInf : ({x | P x} : Set ℕ).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k)
    · intro a b hab
      have h : 7 * a = 7 * b := hab
      omega
    · intro k
      show P (7 * k)
      apply hP_of
      omega
  have hnth : ∀ n, Nat.nth P n = b n := by
    intro n
    have h1 : Nat.nth P (Nat.count P (b n)) = b n := by
      first
        | exact Nat.nth_count_of_infinite hInf (hbP n)
        | exact Nat.nth_count_of_infinite (hbP n) hInf
        | exact Nat.nth_count hInf (hbP n)
        | exact Nat.nth_count (hbP n) hInf
        | exact Nat.nth_count_of_infinite hInf (hbP n)
        | exact Nat.nth_count (hbP n)
    rw [hcount n] at h1
    exact h1
  intro n
  calc ((P6163622617095748815.a n : ℕ) : ℤ) = (Nat.nth P n : ℤ) := by
        simp only [P6163622617095748815.a, SequenceMachineLib.memo_apply,
          SequenceMachineLib.nth_eq, hPdef]
    _ = (b n : ℤ) := by rw [hnth n]
    _ = A047388 (n + 1) := by
        rw [← hbB n]
        simp [A047388, hBdef]
