import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A005117(a(n-5))]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047363.P12236825302626147456.correct : A047363.P12236825302626147456.Spec := by
  intro N
  have hrf : ∀ j : ℕ, A005117.P8954503998193661401.f1 j =
      ((∏ p ∈ Nat.primeFactors (j + 1), p : ℕ) : ℤ) := by
    intro j
    simp [A005117.P8954503998193661401.f1, A007947,
      A007947.P6860725317735988916.a, A007947.P6860725317735988916.f1]
  have hrad_prime : ∀ q : ℕ, q.Prime → (∏ p ∈ Nat.primeFactors q, p) = q := by
    intro q hq
    rw [hq.primeFactors]
    simp
  have hrf0val : A005117.P8954503998193661401.f1 0 = 1 := by
    rw [hrf 0]
    simp
  have hrf1val : A005117.P8954503998193661401.f1 1 = 2 := by
    rw [hrf 1]
    have hp2 : (∏ p ∈ Nat.primeFactors (1 + 1), p) = 2 := by
      simpa using hrad_prime 2 Nat.prime_two
    rw [hp2]
    norm_num
  have hpred0 : ∀ l < 0, A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 0 := by
    intro l hl
    exact (Nat.not_lt_zero l hl).elim
  have hpred1 : ∀ l < 1, A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 1 := by
    intro l hl
    have hl0 : l = 0 := by omega
    subst hl0
    rw [hrf0val, hrf1val]
    norm_num
  have hcount0 : Nat.count (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) 0 = 0 := by
    simp [Nat.count]
  have hcount1 : Nat.count (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) 1 = 1 := by
    simp [Nat.count, hpred0]
  have hnth0 : SequenceMachineLib.nth (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) 0 = 0 := by
    rw [SequenceMachineLib.nth_eq]
    have h := @Nat.nth_count (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) _ 0 hpred0
    simpa [hcount0] using h
  have hnth1 : SequenceMachineLib.nth (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) 1 = 1 := by
    rw [SequenceMachineLib.nth_eq]
    have h := @Nat.nth_count (fun j : ℕ => ∀ l < j,
      A005117.P8954503998193661401.f1 l <
      A005117.P8954503998193661401.f1 j) _ 1 hpred1
    simpa [hcount1] using h
  have hA1 : A005117 1 = 1 := by
    have e : A005117 1 =
        A005117.P8954503998193661401.f1
          (SequenceMachineLib.nth (fun j : ℕ => ∀ l < j,
            A005117.P8954503998193661401.f1 l <
            A005117.P8954503998193661401.f1 j) 0) := by
      simp [A005117, A005117.P8954503998193661401.a]
    rw [e, hnth0, hrf0val]
  have hA2 : A005117 2 = 2 := by
    have e : A005117 2 =
        A005117.P8954503998193661401.f1
          (SequenceMachineLib.nth (fun j : ℕ => ∀ l < j,
            A005117.P8954503998193661401.f1 l <
            A005117.P8954503998193661401.f1 j) 1) := by
      simp [A005117, A005117.P8954503998193661401.a]
    rw [e, hnth1, hrf1val]
  have hf0 : P12236825302626147456.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 0 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hf1 : P12236825302626147456.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 1 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hf2 : P12236825302626147456.f1 2 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 2 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hf3 : P12236825302626147456.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 3 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hf4 : P12236825302626147456.f1 4 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 4 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hf5 : P12236825302626147456.f1 5 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) 5 (by decide)
    simpa [P12236825302626147456.f1] using h
  have hb0 : P7486090247302327639.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 0 (by decide)
    simpa [P7486090247302327639.a] using h
  have hb1 : P7486090247302327639.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 1 (by decide)
    simpa [P7486090247302327639.a] using h
  have hb2 : P7486090247302327639.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 2 (by decide)
    simpa [P7486090247302327639.a] using h
  have hb3 : P7486090247302327639.a 3 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 3 (by decide)
    simpa [P7486090247302327639.a] using h
  have hb4 : P7486090247302327639.a 4 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 4 (by decide)
    simpa [P7486090247302327639.a] using h
  have hb5 : P7486090247302327639.a 5 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 5 (by decide)
    simpa [P7486090247302327639.a] using h
  have hf_rec : ∀ k : ℕ, 6 ≤ k → P12236825302626147456.f1 k =
      A005117 (P12236825302626147456.f1 (k - 5)).toNat := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 1, 1, 1, 2] : List ℤ)
      (fun n f => A005117 (f (n - 5)).toNat) k (by simpa using hk)
    have hlt : k - 5 < k := by omega
    simpa [P12236825302626147456.f1, hlt] using h
  have hb_rec : ∀ k : ℕ, 6 ≤ k → P7486090247302327639.a k =
      P7486090247302327639.a (k - 1) + P7486090247302327639.a (k - 5) -
      P7486090247302327639.a (k - 6) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h5 : k - 5 < k := by omega
    have h6 : k - 6 < k := by omega
    simpa [P7486090247302327639.a, h1, h5, h6] using h
  have hPa : ∀ k : ℕ, P12236825302626147456.a k =
      ∑ j ∈ Finset.range (k + 1), P12236825302626147456.f1 j := by
    intro k
    simp [P12236825302626147456.a]
  have hPa_succ : ∀ k : ℕ, P12236825302626147456.a (k + 1) =
      P12236825302626147456.a k + P12236825302626147456.f1 (k + 1) := by
    intro k
    rw [hPa (k + 1), hPa k, Finset.sum_range_succ]
  have hPa0 : P12236825302626147456.a 0 = 0 := by
    rw [hPa 0]
    simp [hf0]
  have hPa1 : P12236825302626147456.a 1 = 2 := by
    have h := hPa_succ 0
    simpa [hPa0, hf1] using h
  have hPa2 : P12236825302626147456.a 2 = 3 := by
    have h := hPa_succ 1
    simpa [hPa1, hf2] using h
  have hPa3 : P12236825302626147456.a 3 = 4 := by
    have h := hPa_succ 2
    simpa [hPa2, hf3] using h
  have hPa4 : P12236825302626147456.a 4 = 5 := by
    have h := hPa_succ 3
    simpa [hPa3, hf4] using h
  have hPa5 : P12236825302626147456.a 5 = 7 := by
    have h := hPa_succ 4
    simpa [hPa4, hf5] using h
  have hmain : ∀ n : ℕ, P12236825302626147456.a n = P7486090247302327639.a n ∧
      (1 ≤ n → P12236825302626147456.f1 n = 1 ∨ P12236825302626147456.f1 n = 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : 6 ≤ n
      · have hf5val := (ih (n - 5) (by omega)).2 (by omega)
        have hf_eq : P12236825302626147456.f1 n =
            P12236825302626147456.f1 (n - 5) := by
          rw [hf_rec n hn6]
          rcases hf5val with h | h <;> rw [h] <;> simp [hA1, hA2]
        have hSn : P12236825302626147456.a n =
            P12236825302626147456.a (n - 1) + P12236825302626147456.f1 n := by
          have h := hPa_succ (n - 1)
          rw [show n - 1 + 1 = n by omega] at h
          exact h
        have hS5 : P12236825302626147456.a (n - 5) =
            P12236825302626147456.a (n - 6) + P12236825302626147456.f1 (n - 5) := by
          have h := hPa_succ (n - 6)
          rw [show n - 6 + 1 = n - 5 by omega] at h
          exact h
        have ih1 := (ih (n - 1) (by omega)).1
        have ih5s := (ih (n - 5) (by omega)).1
        have ih6 := (ih (n - 6) (by omega)).1
        have hbr := hb_rec n hn6
        constructor
        · linarith [hSn, hS5, ih1, ih5s, ih6, hbr, hf_eq]
        · intro _
          rw [hf_eq]
          exact hf5val
      · have hnlt : n < 6 := by omega
        interval_cases n <;>
          simp [hPa0, hPa1, hPa2, hPa3, hPa4, hPa5, hb0, hb1, hb2, hb3, hb4, hb5,
            hf0, hf1, hf2, hf3, hf4, hf5]
  have hN := (hmain N).1
  rw [hN]
  simp [A047363]
