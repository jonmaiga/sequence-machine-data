import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047275(n+1)-2]` -/
theorem A047361.P3174895702201353391.correct : A047361.P3174895702201353391.Spec := by
  intro n
  classical
  have hb0 : A047275.P5945346147382635457.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047275.P5945346147382635457.a] using h
  have hb1 : A047275.P5945346147382635457.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047275.P5945346147382635457.a] using h
  have hb2 : A047275.P5945346147382635457.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047275.P5945346147382635457.a] using h
  have hb3 : A047275.P5945346147382635457.a 3 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047275.P5945346147382635457.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m →
      A047275.P5945346147382635457.a m =
        A047275.P5945346147382635457.a (m - 1) +
          A047275.P5945346147382635457.a (m - 3) -
            A047275.P5945346147382635457.a (m - 4) := by
    intro m hm
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 1, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m (by simpa using hm)
    simpa [A047275.P5945346147382635457.a,
      show m - 1 < m by omega, show m - 3 < m by omega,
      show m - 4 < m by omega] using h
  have hB : ∀ q : ℕ,
      A047275.P5945346147382635457.a (3 * q) = 7 * (q : ℤ) ∧
        A047275.P5945346147382635457.a (3 * q + 1) = 7 * (q : ℤ) + 1 ∧
          A047275.P5945346147382635457.a (3 * q + 2) = 7 * (q : ℤ) + 6 := by
    intro q
    refine Nat.strong_induction_on q ?_
    intro q ih
    by_cases hq : q < 2
    · interval_cases q
      · refine ⟨?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2]
      · have h4 : A047275.P5945346147382635457.a 4 = 8 := by
          have h := hrec 4 (by norm_num)
          simpa [hb0, hb1, hb3] using h
        have h5 : A047275.P5945346147382635457.a 5 = 13 := by
          have h := hrec 5 (by norm_num)
          simpa [h4, hb1, hb2] using h
        refine ⟨?_, ?_, ?_⟩ <;> simp [hb3, h4, h5]
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have h1 : A047275.P5945346147382635457.a (3 * (r + 2)) =
          7 * ((r + 2 : ℕ) : ℤ) := by
        rw [hrec _ (by omega),
          show 3 * (r + 2) - 1 = 3 * (r + 1) + 2 by omega,
          show 3 * (r + 2) - 3 = 3 * (r + 1) by omega,
          show 3 * (r + 2) - 4 = 3 * r + 2 by omega,
          ih1.2.2, ih1.1, ih0.2.2]
        push_cast
        ring
      have h2 : A047275.P5945346147382635457.a (3 * (r + 2) + 1) =
          7 * ((r + 2 : ℕ) : ℤ) + 1 := by
        rw [hrec _ (by omega),
          show 3 * (r + 2) + 1 - 1 = 3 * (r + 2) by omega,
          show 3 * (r + 2) + 1 - 3 = 3 * (r + 1) + 1 by omega,
          show 3 * (r + 2) + 1 - 4 = 3 * (r + 1) by omega,
          h1, ih1.2.1, ih1.1]
        push_cast
        ring
      have h3 : A047275.P5945346147382635457.a (3 * (r + 2) + 2) =
          7 * ((r + 2 : ℕ) : ℤ) + 6 := by
        rw [hrec _ (by omega),
          show 3 * (r + 2) + 2 - 1 = 3 * (r + 2) + 1 by omega,
          show 3 * (r + 2) + 2 - 3 = 3 * (r + 1) + 2 by omega,
          show 3 * (r + 2) + 2 - 4 = 3 * (r + 1) + 1 by omega,
          h2, ih1.2.2, ih1.2.1]
        push_cast
        ring
      exact ⟨h1, h2, h3⟩
  have hf : ∀ j : ℕ, A047361.P3174895702201353391.f1 j =
      A047275.P5945346147382635457.a j - 2 := by
    intro j
    simp [A047361.P3174895702201353391.f1, A047275]
  have hPchar : ∀ x : ℕ,
      (∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) ↔ x % 7 < 4 := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hnot' : 4 ≤ x % 7 := by omega
      have hcases : x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hcases with hx7 | hx7 | hx7
      · obtain ⟨q, rfl⟩ : ∃ q, x = 7 * q + 4 := ⟨x / 7, by omega⟩
        apply hx (3 * q + 2)
        rw [hf, (hB q).2.2]
        push_cast
        ring
      · obtain ⟨q, rfl⟩ : ∃ q, x = 7 * q + 5 := ⟨x / 7, by omega⟩
        apply hx (3 * (q + 1))
        rw [hf, (hB (q + 1)).1]
        push_cast
        ring
      · obtain ⟨q, rfl⟩ : ∃ q, x = 7 * q + 6 := ⟨x / 7, by omega⟩
        apply hx (3 * (q + 1) + 1)
        rw [hf, (hB (q + 1)).2.1]
        push_cast
        ring
    · intro hx j hj
      obtain ⟨q, hjj⟩ : ∃ q, j = 3 * q ∨ j = 3 * q + 1 ∨ j = 3 * q + 2 :=
        ⟨j / 3, by omega⟩
      rcases hjj with rfl | rfl | rfl
      · rw [hf, (hB q).1] at hj
        push_cast at hj
        omega
      · rw [hf, (hB q).2.1] at hj
        push_cast at hj
        omega
      · rw [hf, (hB q).2.2] at hj
        push_cast at hj
        omega
  have hinf : {x : ℕ | ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)}.Infinite := by
    have hinj : Function.Injective (fun q : ℕ => 7 * q) := by
      intro a b h
      dsimp only at h
      omega
    have hsub : Set.range (fun q : ℕ => 7 * q) ⊆
        {x : ℕ | ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)} := by
      rintro x ⟨q, rfl⟩
      apply (hPchar (7 * q)).mpr
      show (7 * q) % 7 < 4
      omega
    exact (Set.infinite_range_of_injective hinj).mono hsub
  have hblock : ∀ s : ℕ,
      Nat.count (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) (s + 7) =
        Nat.count (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) s + 4 := by
    intro s
    simp only [Nat.count_succ, hPchar]
    split_ifs <;> omega
  have hcount_eq : ∀ q r : ℕ, r < 4 →
      Nat.count (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) (7 * q + r) =
        4 * q + r := by
    intro q
    induction q with
    | zero =>
      intro r hr
      interval_cases r <;> simp [Nat.count_succ, hPchar]
    | succ q ih =>
      intro r hr
      rw [show 7 * (q + 1) + r = (7 * q + r) + 7 by ring, hblock, ih r hr]
      omega
  have hnth : Nat.nth
      (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) n =
      n + 3 * (n / 4) := by
    obtain ⟨q, r, hrr, hn⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := by
      refine ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.div_add_mod n 4
      omega
    have ht : n + 3 * (n / 4) = 7 * q + r := by omega
    have hcountn : Nat.count
        (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ))
        (n + 3 * (n / 4)) = n := by
      rw [ht, hcount_eq q r hrr]
      omega
    have hPt : ∀ j, A047361.P3174895702201353391.f1 j ≠
        ((n + 3 * (n / 4) : ℕ) : ℤ) := by
      apply (hPchar _).mpr
      rw [ht]
      omega
    have hnthc : Nat.nth
        (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ))
          (n + 3 * (n / 4))) = n + 3 * (n / 4) :=
      Nat.nth_count hPt
    rwa [hcountn] at hnthc
  have hfloor : ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    have h1 : (n / 4) * 4 ≤ n := by omega
    have h2 : n < (n / 4 + 1) * 4 := by omega
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast, le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast h1
    · rw [Int.cast_natCast, div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast h2
  have ha_eq : A047361.P3174895702201353391.a n =
      Nat.nth (fun x : ℕ => ∀ j, A047361.P3174895702201353391.f1 j ≠ (x : ℤ)) n := by
    simp only [A047361.P3174895702201353391.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [ha_eq, hnth]
  simp only [A047361, A047361.P13751878751282116356.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]; push_cast; ring
