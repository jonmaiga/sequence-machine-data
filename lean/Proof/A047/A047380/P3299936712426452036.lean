import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047281(n+1)]` -/
theorem A047380.P3299936712426452036.correct : A047380.P3299936712426452036.Spec := by
  classical
    set Pp : ℕ → Prop := fun x => ∀ j, P3299936712426452036.f1 j ≠ (x : ℤ) with hPp
    set R : ℕ → ℤ := A047380.P303040601324258645.a with hRdef
    have hf : ∀ j, P3299936712426452036.f1 j = 3 * (j : ℤ) - 2 * ((j : ℤ) / 3) := by
      intro j
      have hfloor : ⌊(j : ℚ) / 3⌋ = (j : ℤ) / 3 := by
        rw [Int.floor_eq_iff]
        have h1 : 3 * ((j : ℤ) / 3) ≤ (j : ℤ) := by omega
        have h2 : (j : ℤ) < 3 * ((j : ℤ) / 3 + 1) := by omega
        have h1Q : ((3 * ((j : ℤ) / 3) : ℤ) : ℚ) ≤ ((j : ℤ) : ℚ) := by exact_mod_cast h1
        have h2Q : ((j : ℤ) : ℚ) < ((3 * ((j : ℤ) / 3 + 1) : ℤ) : ℚ) := by exact_mod_cast h2
        push_cast at h1Q h2Q ⊢
        constructor <;> linarith
      have hj1 : j + 1 - 1 = j := by omega
      simp [P3299936712426452036.f1, SequenceMachineLib.memo_apply, A047281,
        A047281.P516580499956932432.a, hj1, hfloor]
    have hrep : ∀ j, ∃ q r : ℕ, r < 3 ∧ j = 3 * q + r ∧
        P3299936712426452036.f1 j = ((7 * q + 3 * r : ℕ) : ℤ) := by
      intro j
      obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 3 ∧ j = 3 * q + r :=
        ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), by omega⟩
      refine ⟨q, r, hr, hj, ?_⟩
      have hjZ : (j : ℤ) = 3 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hj
      have hdiv : (j : ℤ) / 3 = (q : ℤ) := by omega
      rw [hf j, hdiv, hjZ]
      push_cast
      ring
    have hexmod : ∀ x : ℕ, (∃ j, P3299936712426452036.f1 j = (x : ℤ)) ↔
        (x % 7 = 0 ∨ x % 7 = 3 ∨ x % 7 = 6) := by
      intro x
      constructor
      · rintro ⟨j, hj⟩
        obtain ⟨q, r, hr, _, hf_eq⟩ := hrep j
        have hx : 7 * q + 3 * r = x := by
          have hcast : ((7 * q + 3 * r : ℕ) : ℤ) = (x : ℤ) := hf_eq.symm.trans hj
          exact_mod_cast hcast
        interval_cases r <;> omega
      · intro hmod
        rcases hmod with h | h | h
        · obtain ⟨q, hq⟩ : ∃ q, x = 7 * q := ⟨x / 7, by omega⟩
          refine ⟨3 * q, ?_⟩
          have hdiv : (((3 * q : ℕ) : ℤ) / 3) = (q : ℤ) := by push_cast; omega
          rw [hf (3 * q), hdiv, hq]
          push_cast
          ring
        · obtain ⟨q, hq⟩ : ∃ q, x = 7 * q + 3 := ⟨x / 7, by omega⟩
          refine ⟨3 * q + 1, ?_⟩
          have hdiv : (((3 * q + 1 : ℕ) : ℤ) / 3) = (q : ℤ) := by push_cast; omega
          rw [hf (3 * q + 1), hdiv, hq]
          push_cast
          ring
        · obtain ⟨q, hq⟩ : ∃ q, x = 7 * q + 6 := ⟨x / 7, by omega⟩
          refine ⟨3 * q + 2, ?_⟩
          have hdiv : (((3 * q + 2 : ℕ) : ℤ) / 3) = (q : ℤ) := by push_cast; omega
          rw [hf (3 * q + 2), hdiv, hq]
          push_cast
          ring
    have hPQ : ∀ x, Pp x ↔ (x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5) := by
      intro x
      constructor
      · intro hx
        have hnex : ¬ ∃ j, P3299936712426452036.f1 j = (x : ℤ) := by
          rintro ⟨j, hj⟩
          exact hx j hj
        rw [hexmod x] at hnex
        omega
      · intro hxmod j hj
        have hex : ∃ j, P3299936712426452036.f1 j = (x : ℤ) := ⟨j, hj⟩
        rw [hexmod x] at hex
        omega
    have hP0 : ¬ Pp 0 := by rw [hPQ 0]; norm_num
    have hP1 : Pp 1 := by rw [hPQ 1]; norm_num
    have hP2 : Pp 2 := by rw [hPQ 2]; norm_num
    have hP3 : ¬ Pp 3 := by rw [hPQ 3]; norm_num
    have hP4 : Pp 4 := by rw [hPQ 4]; norm_num
    have hP5 : Pp 5 := by rw [hPQ 5]; norm_num
    have hP6 : ¬ Pp 6 := by rw [hPQ 6]; norm_num
    have hP7 : ¬ Pp 7 := by rw [hPQ 7]; norm_num
    have hP8 : Pp 8 := by rw [hPQ 8]; norm_num
    have hcs : ∀ m, Nat.count Pp (m + 1) = Nat.count Pp m + (if Pp m then 1 else 0) := by
      intro m
      exact Nat.count_succ Pp m
    have hc0 : Nat.count Pp 0 = 0 := by simp [Nat.count]
    have hc1 : Nat.count Pp 1 = 0 := by
      have h := hcs 0
      simp [hc0, hP0] at h
      exact h
    have hc2 : Nat.count Pp 2 = 1 := by
      have h := hcs 1
      simp [hc1, hP1] at h
      exact h
    have hc3 : Nat.count Pp 3 = 2 := by
      have h := hcs 2
      simp [hc2, hP2] at h
      exact h
    have hc4 : Nat.count Pp 4 = 2 := by
      have h := hcs 3
      simp [hc3, hP3] at h
      exact h
    have hc5 : Nat.count Pp 5 = 3 := by
      have h := hcs 4
      simp [hc4, hP4] at h
      exact h
    have hc6 : Nat.count Pp 6 = 4 := by
      have h := hcs 5
      simp [hc5, hP5] at h
      exact h
    have hc7 : Nat.count Pp 7 = 4 := by
      have h := hcs 6
      simp [hc6, hP6] at h
      exact h
    have hc8 : Nat.count Pp 8 = 4 := by
      have h := hcs 7
      simp [hc7, hP7] at h
      exact h
    have hshift : ∀ m, Pp (m + 7) ↔ Pp m := by
      intro m
      rw [hPQ (m + 7), hPQ m]
      have hmod : (m + 7) % 7 = m % 7 := by omega
      rw [hmod]
    have hcount7 : ∀ m, Nat.count Pp (m + 7) = Nat.count Pp m + 4 := by
      intro m
      induction m with
      | zero => simp [hc7, hc0]
      | succ m ih =>
        have e : m + 1 + 7 = (m + 7) + 1 := by omega
        rw [e, hcs (m + 7), hcs m, ih]
        by_cases hm : Pp m <;> simp [hm, hshift m] <;> omega
    have hInf : Set.Infinite {x | Pp x} := by
      have hinj : Function.Injective (fun k : ℕ => 7 * k + 1) := by
        intro a b hab
        have hab' : 7 * a + 1 = 7 * b + 1 := hab
        omega
      have hmemk : ∀ k, (fun k : ℕ => 7 * k + 1) k ∈ {x | Pp x} := by
        intro k
        show Pp (7 * k + 1)
        rw [hPQ (7 * k + 1)]
        refine Or.inl ?_
        omega
      exact Set.infinite_of_injective_forall_mem hinj hmemk
    have hcount_nth : ∀ n, Nat.count Pp (Nat.nth Pp n) = n := by
      intro n
      apply Nat.count_nth_of_infinite
      exact hInf
    have hmem : ∀ n, Pp (Nat.nth Pp n) := by
      intro n
      exact Nat.nth_mem_of_infinite hInf n
    have hperiod : ∀ n, Nat.nth Pp (n + 4) = Nat.nth Pp n + 7 := by
      intro n
      have h1 : Nat.nth Pp (Nat.count Pp (Nat.nth Pp n + 7)) = Nat.nth Pp n + 7 :=
        Nat.nth_count ((hshift (Nat.nth Pp n)).mpr (hmem n))
      have h2 : Nat.count Pp (Nat.nth Pp n + 7) = n + 4 := by
        rw [hcount7, hcount_nth n]
      rw [h2] at h1
      exact h1
    have hn0 : Nat.nth Pp 0 = 1 := by
      have h : Nat.nth Pp (Nat.count Pp 1) = 1 := Nat.nth_count hP1
      rw [hc1] at h
      exact h
    have hn1 : Nat.nth Pp 1 = 2 := by
      have h : Nat.nth Pp (Nat.count Pp 2) = 2 := Nat.nth_count hP2
      rw [hc2] at h
      exact h
    have hn2 : Nat.nth Pp 2 = 4 := by
      have h : Nat.nth Pp (Nat.count Pp 4) = 4 := Nat.nth_count hP4
      rw [hc4] at h
      exact h
    have hn3 : Nat.nth Pp 3 = 5 := by
      have h : Nat.nth Pp (Nat.count Pp 5) = 5 := Nat.nth_count hP5
      rw [hc5] at h
      exact h
    have hn4 : Nat.nth Pp 4 = 8 := by
      have h : Nat.nth Pp (Nat.count Pp 8) = 8 := Nat.nth_count hP8
      rw [hc8] at h
      exact h
    have hmain : ∀ n, ((Nat.nth Pp n : ℕ) : ℤ) = R n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn5 : n < 5
        · interval_cases n <;> simp [hn0, hn1, hn2, hn3, hn4, hRdef,
            A047380.P303040601324258645.a, SequenceMachineLib.rec_of_lt]
        · have hn5' : 5 ≤ n := by omega
          have hR : R n = R (n - 1) + R (n - 4) - R (n - 5) := by
            have hlen : ([1, 2, 4, 5, 8] : List ℤ).length ≤ n := by show 5 ≤ n; omega
            simp only [hRdef, A047380.P303040601324258645.a]
            rw [SequenceMachineLib.rec_of_le _ _ hlen]
            simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
          have hper1 : Nat.nth Pp n = Nat.nth Pp (n - 4) + 7 := by
            have h := hperiod (n - 4)
            have e : (n - 4) + 4 = n := by omega
            rw [e] at h
            exact h
          have hper2 : Nat.nth Pp (n - 1) = Nat.nth Pp (n - 5) + 7 := by
            have h := hperiod (n - 5)
            have e : (n - 5) + 4 = n - 1 := by omega
            rw [e] at h
            exact h
          have hcast1 : ((Nat.nth Pp n : ℕ) : ℤ) = ((Nat.nth Pp (n - 4) : ℕ) : ℤ) + 7 := by
            simp [hper1]
          have hcast2 : ((Nat.nth Pp (n - 1) : ℕ) : ℤ) = ((Nat.nth Pp (n - 5) : ℕ) : ℤ) + 7 := by
            simp [hper2]
          rw [hR, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega),
            hcast1, hcast2]
          ring
    intro n
    have hn : n + 1 - 1 = n := by omega
    simp only [P3299936712426452036.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq,
      A047380, hn]
    simp only [← hPp, ← hRdef]
    exact hmain n
