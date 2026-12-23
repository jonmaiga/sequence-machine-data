import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-or(1, n)/3]` -/
theorem A047251.P5642570794652598612.correct : A047251.P5642570794652598612.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hp0 : ∀ n j : ℕ, ((n : ℚ) < P5642570794652598612.f1 j) ↔
      3 * n + Nat.lor 1 j < 3 * j := by
    intro n j
    simp only [P5642570794652598612.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h2 : (((3 * n + Nat.lor 1 j : ℕ)) : ℚ) < (((3 * j : ℕ)) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h1 : (((3 * n + Nat.lor 1 j : ℕ)) : ℚ) < (((3 * j : ℕ)) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      linarith
  have hp : ∀ n j : ℕ, ((n : ℚ) < P5642570794652598612.f1 j) ↔
      3 * n + (2 * (j / 2) + 1) < 3 * j := by
    intro n j
    rw [hp0 n j, hlor j]
  have hnth_of : ∀ n m : ℕ, 3 * n + (2 * (m / 2) + 1) < 3 * m →
      (∀ j : ℕ, j < m → ¬ (3 * n + (2 * (j / 2) + 1) < 3 * j)) →
      P5642570794652598612.a n = m := by
    intro n m hm hmnot
    have hm_p : (n : ℚ) < P5642570794652598612.f1 m := (hp n m).mpr hm
    have hm_not : ∀ j : ℕ, j < m → ¬ ((n : ℚ) < P5642570794652598612.f1 j) := by
      intro j hj hpj
      exact hmnot j hj ((hp n j).mp hpj)
    have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
        ¬ ((n : ℚ) < P5642570794652598612.f1 j)) →
        Nat.count (fun j => (n : ℚ) < P5642570794652598612.f1 j) k = 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          rfl
      | succ k ih =>
          intro hk
          have hk0 : ∀ j : ℕ, j < k →
              ¬ ((n : ℚ) < P5642570794652598612.f1 j) :=
            fun j hj => hk j (by omega)
          have hkk : ¬ ((n : ℚ) < P5642570794652598612.f1 k) := hk k (by omega)
          rw [Nat.count_succ, ih hk0]
          simp [hkk]
    have hcount : Nat.count (fun j => (n : ℚ) < P5642570794652598612.f1 j) m = 0 :=
      hcount_gen m hm_not
    have hnth : Nat.nth (fun j => (n : ℚ) < P5642570794652598612.f1 j) 0 = m := by
      have h := Nat.nth_count (p := fun j => (n : ℚ) < P5642570794652598612.f1 j) hm_p
      rw [hcount] at h
      exact h
    simp only [P5642570794652598612.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hfp : ∀ k : ℕ, P5642570794652598612.a (4 * k) = 6 * k + 1 ∧
      P5642570794652598612.a (4 * k + 1) = 6 * k + 3 ∧
      P5642570794652598612.a (4 * k + 2) = 6 * k + 4 ∧
      P5642570794652598612.a (4 * k + 3) = 6 * k + 5 := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply hnth_of
      · omega
      · intro j hj hc
        omega
    · apply hnth_of
      · omega
      · intro j hj hc
        omega
    · apply hnth_of
      · omega
      · intro j hj hc
        omega
    · apply hnth_of
      · omega
      · intro j hj hc
        omega
  have hb0 : A047251.P12400982931357912050.a 0 = 1 := by
    simpa [A047251.P12400982931357912050.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
        (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
        (n := 0) (by decide)
  have hb1 : A047251.P12400982931357912050.a 1 = 3 := by
    simpa [A047251.P12400982931357912050.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
        (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
        (n := 1) (by decide)
  have hb2 : A047251.P12400982931357912050.a 2 = 4 := by
    simpa [A047251.P12400982931357912050.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
        (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
        (n := 2) (by decide)
  have hb3 : A047251.P12400982931357912050.a 3 = 5 := by
    simpa [A047251.P12400982931357912050.a] using
      SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
        (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
        (n := 3) (by decide)
  have hstep : ∀ n : ℕ, 4 ≤ n → A047251.P12400982931357912050.a n =
      2 * A047251.P12400982931357912050.a (n - 1) -
      2 * A047251.P12400982931357912050.a (n - 2) +
      2 * A047251.P12400982931357912050.a (n - 3) -
      A047251.P12400982931357912050.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 2 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) hn
    simpa [A047251.P12400982931357912050.a, h1, h2, h3, h4] using h
  have hrec : ∀ k : ℕ, A047251.P12400982931357912050.a (4 * k) = 6 * (k : ℤ) + 1 ∧
      A047251.P12400982931357912050.a (4 * k + 1) = 6 * (k : ℤ) + 3 ∧
      A047251.P12400982931357912050.a (4 * k + 2) = 6 * (k : ℤ) + 4 ∧
      A047251.P12400982931357912050.a (4 * k + 3) = 6 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2, hb3]
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
        have g0 : A047251.P12400982931357912050.a (4 * (k + 1)) =
            6 * ((k + 1 : ℕ) : ℤ) + 1 := by
          have hs := hstep (4 * k + 4) (by omega)
          simp only [show 4 * k + 4 - 1 = 4 * k + 3 by omega,
            show 4 * k + 4 - 2 = 4 * k + 2 by omega,
            show 4 * k + 4 - 3 = 4 * k + 1 by omega,
            show 4 * k + 4 - 4 = 4 * k by omega, ih0, ih1, ih2, ih3] at hs
          rw [show 4 * (k + 1) = 4 * k + 4 by ring, hs]
          push_cast
          ring
        have g0' : A047251.P12400982931357912050.a (4 * k + 4) = 6 * (k : ℤ) + 7 := by
          have h := g0
          rw [show 4 * (k + 1) = 4 * k + 4 by ring] at h
          push_cast at h
          rw [h]
          ring
        have g1 : A047251.P12400982931357912050.a (4 * (k + 1) + 1) =
            6 * ((k + 1 : ℕ) : ℤ) + 3 := by
          have hs := hstep (4 * k + 5) (by omega)
          simp only [show 4 * k + 5 - 1 = 4 * k + 4 by omega,
            show 4 * k + 5 - 2 = 4 * k + 3 by omega,
            show 4 * k + 5 - 3 = 4 * k + 2 by omega,
            show 4 * k + 5 - 4 = 4 * k + 1 by omega, g0', ih1, ih2, ih3] at hs
          rw [show 4 * (k + 1) + 1 = 4 * k + 5 by ring, hs]
          push_cast
          ring
        have g1' : A047251.P12400982931357912050.a (4 * k + 5) = 6 * (k : ℤ) + 9 := by
          have h := g1
          rw [show 4 * (k + 1) + 1 = 4 * k + 5 by ring] at h
          push_cast at h
          rw [h]
          ring
        have g2 : A047251.P12400982931357912050.a (4 * (k + 1) + 2) =
            6 * ((k + 1 : ℕ) : ℤ) + 4 := by
          have hs := hstep (4 * k + 6) (by omega)
          simp only [show 4 * k + 6 - 1 = 4 * k + 5 by omega,
            show 4 * k + 6 - 2 = 4 * k + 4 by omega,
            show 4 * k + 6 - 3 = 4 * k + 3 by omega,
            show 4 * k + 6 - 4 = 4 * k + 2 by omega, g0', g1', ih2, ih3] at hs
          rw [show 4 * (k + 1) + 2 = 4 * k + 6 by ring, hs]
          push_cast
          ring
        have g2' : A047251.P12400982931357912050.a (4 * k + 6) = 6 * (k : ℤ) + 10 := by
          have h := g2
          rw [show 4 * (k + 1) + 2 = 4 * k + 6 by ring] at h
          push_cast at h
          rw [h]
          ring
        have g3 : A047251.P12400982931357912050.a (4 * (k + 1) + 3) =
            6 * ((k + 1 : ℕ) : ℤ) + 5 := by
          have hs := hstep (4 * k + 7) (by omega)
          simp only [show 4 * k + 7 - 1 = 4 * k + 6 by omega,
            show 4 * k + 7 - 2 = 4 * k + 5 by omega,
            show 4 * k + 7 - 3 = 4 * k + 4 by omega,
            show 4 * k + 7 - 4 = 4 * k + 3 by omega, g0', g1', g2', ih3] at hs
          rw [show 4 * (k + 1) + 3 = 4 * k + 7 by ring, hs]
          push_cast
          ring
        exact ⟨g0, g1, g2, g3⟩
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k := ⟨n / 4, by omega⟩
    rw [hk]
    have hf := (hfp k).1
    have hr := (hrec k).1
    simp only [A047251, Nat.add_sub_cancel]
    rw [hf, hr]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rw [hk]
    have hf := (hfp k).2.1
    have hr := (hrec k).2.1
    simp only [A047251, Nat.add_sub_cancel]
    rw [hf, hr]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rw [hk]
    have hf := (hfp k).2.2.1
    have hr := (hrec k).2.2.1
    simp only [A047251, Nat.add_sub_cancel]
    rw [hf, hr]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [hk]
    have hf := (hfp k).2.2.2
    have hr := (hrec k).2.2.2
    simp only [A047251, Nat.add_sub_cancel]
    rw [hf, hr]
    push_cast
    ring
