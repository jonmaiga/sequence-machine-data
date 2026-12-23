import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val(n+2, 7)]` -/
theorem A047303.P12341257594926568686.correct : A047303.P12341257594926568686.Spec := by
  intro n
  have hf : ∀ j : ℕ, P12341257594926568686.f1 j =
      (j : ℤ) - (SequenceMachineLib.valuation (j + 2) 7 : ℤ) := by
    intro j
    simp [P12341257594926568686.f1]
  have hval0 : ∀ j : ℕ, ¬ 7 ∣ j + 2 →
      SequenceMachineLib.valuation (j + 2) 7 = 0 := by
    intro j hj
    have hcond : ¬ (2 ≤ 7 ∧ 0 < j + 2 ∧ 7 ∣ j + 2) :=
      fun h => hj h.2.2
    unfold SequenceMachineLib.valuation
    rw [dif_neg hcond]
  have hvalpos : ∀ j : ℕ, 7 ∣ j + 2 →
      1 ≤ SequenceMachineLib.valuation (j + 2) 7 := by
    intro j hj
    have hcond : 2 ≤ 7 ∧ 0 < j + 2 ∧ 7 ∣ j + 2 :=
      ⟨by norm_num, by omega, hj⟩
    unfold SequenceMachineLib.valuation
    rw [dif_pos hcond]
    omega
  have hp_iff : ∀ j : ℕ,
      (∀ l < j, P12341257594926568686.f1 l < P12341257594926568686.f1 j) ↔
        ¬ 7 ∣ j + 2 := by
    intro j
    constructor
    · intro hrec hdvd
      have hj0 : j ≠ 0 := by
        rintro rfl
        norm_num at hdvd
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hndvdprev : ¬ 7 ∣ (j - 1) + 2 := by
        have heq : (j - 1) + 2 = j + 1 := by omega
        rw [heq]
        intro hd
        obtain ⟨a, ha⟩ := hdvd
        obtain ⟨b, hb⟩ := hd
        omega
      have hfprev : P12341257594926568686.f1 (j - 1) = ((j - 1 : ℕ) : ℤ) := by
        rw [hf (j - 1), hval0 (j - 1) hndvdprev]
        simp
      have hlt := hrec (j - 1) (by omega)
      rw [hfprev, hf j] at hlt
      have hv := hvalpos j hdvd
      have hvZ : (1 : ℤ) ≤ (SequenceMachineLib.valuation (j + 2) 7 : ℤ) := by
        exact_mod_cast hv
      have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      omega
    · intro hndvd l hl
      rw [hf j, hf l, hval0 j hndvd]
      simp only [Nat.cast_zero, sub_zero]
      have hvalnn : (0 : ℤ) ≤
          (SequenceMachineLib.valuation (l + 2) 7 : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hlZ : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      omega
  have hB : ∀ k : ℕ, A047303.P14416991591289247689.a k =
      (k : ℤ) + (((k + 1) / 6 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 7
      · interval_cases k
        · have h0 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 0) (by decide)
          simpa [A047303.P14416991591289247689.a] using h0
        · have h1 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 1) (by decide)
          simpa [A047303.P14416991591289247689.a] using h1
        · have h2 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 2) (by decide)
          simpa [A047303.P14416991591289247689.a] using h2
        · have h3 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 3) (by decide)
          simpa [A047303.P14416991591289247689.a] using h3
        · have h4 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 4) (by decide)
          simpa [A047303.P14416991591289247689.a] using h4
        · have h5 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 5) (by decide)
          simpa [A047303.P14416991591289247689.a] using h5
        · have h6 := SequenceMachineLib.rec_of_lt
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := 6) (by decide)
          simpa [A047303.P14416991591289247689.a] using h6
      · have hk7 : 7 ≤ k := by omega
        have hstep : A047303.P14416991591289247689.a k =
            A047303.P14416991591289247689.a (k - 1) +
              A047303.P14416991591289247689.a (k - 6) -
              A047303.P14416991591289247689.a (k - 7) := by
          have hlen : ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length ≤ k := by
            simpa using hk7
          have h := SequenceMachineLib.rec_of_le
            ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) hlen
          have h1 : k - 1 < k := by omega
          have h2 : k - 6 < k := by omega
          have h3 : k - 7 < k := by omega
          simpa [A047303.P14416991591289247689.a, h1, h2, h3] using h
        have hdiv : (k + 1) / 6 =
            (k - 1 + 1) / 6 + (k - 6 + 1) / 6 - (k - 7 + 1) / 6 := by omega
        have hdivZ : (((k + 1) / 6 : ℕ) : ℤ) =
            (((k - 1 + 1) / 6 : ℕ) : ℤ) + (((k - 6 + 1) / 6 : ℕ) : ℤ) -
              (((k - 7 + 1) / 6 : ℕ) : ℤ) := by
          have hcast := congrArg (fun x : ℕ => (x : ℤ)) hdiv
          simp only [Nat.cast_sub
            (by omega : (k - 7 + 1) / 6 ≤ (k - 1 + 1) / 6 + (k - 6 + 1) / 6),
            Nat.cast_add] at hcast
          exact hcast
        have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have e6 : ((k - 6 : ℕ) : ℤ) = (k : ℤ) - 6 := by omega
        have e7 : ((k - 7 : ℕ) : ℤ) = (k : ℤ) - 7 := by omega
        rw [hstep, ih (k - 1) (by omega), ih (k - 6) (by omega),
          ih (k - 7) (by omega), hdivZ, e1, e6, e7]
        ring
  have hcount : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j,
        P12341257594926568686.f1 l < P12341257594926568686.f1 j) m =
        m - (m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hdvd : 7 ∣ m + 2
      · rw [if_neg (fun h => ((hp_iff m).mp h) hdvd)]
        obtain ⟨t, ht⟩ := hdvd
        omega
      · rw [if_pos ((hp_iff m).mpr hdvd)]
        omega
  have hndvd_r : ¬ 7 ∣ n + (n + 1) / 6 + 2 := by omega
  have hpr : ∀ l < n + (n + 1) / 6,
      P12341257594926568686.f1 l <
        P12341257594926568686.f1 (n + (n + 1) / 6) :=
    (hp_iff _).mpr hndvd_r
  have hcnt : Nat.count (fun j => ∀ l < j,
      P12341257594926568686.f1 l < P12341257594926568686.f1 j)
      (n + (n + 1) / 6) = n := by
    rw [hcount]
    omega
  have hnth_eq := Nat.nth_count (p := fun j => ∀ l < j,
    P12341257594926568686.f1 l < P12341257594926568686.f1 j) hpr
  rw [hcnt] at hnth_eq
  have hnth : Nat.nth (fun j => ∀ l < j,
      P12341257594926568686.f1 l < P12341257594926568686.f1 j) n =
      n + (n + 1) / 6 := hnth_eq
  have hrhs : A047303 (n + 1) =
      (n : ℤ) + (((n + 1) / 6 : ℕ) : ℤ) := by
    have h := hB n
    simpa [A047303] using h
  simp only [P12341257594926568686.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  rw [hnth, hf _, hval0 _ hndvd_r, hrhs]
  simp
