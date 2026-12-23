import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=2` -/
theorem A047373.P517647576949170994.correct : A047373.P517647576949170994.Spec := by
  have hf : ∀ k : ℕ, P517647576949170994.f1 k =
      if k = 0 then 0 else if k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 6
      · interval_cases n
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by decide)
          simpa [P517647576949170994.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by decide)
          simpa [P517647576949170994.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by decide)
          simpa [P517647576949170994.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by decide)
          simpa [P517647576949170994.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by decide)
          simpa [P517647576949170994.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by decide)
          simpa [P517647576949170994.f1] using h
      · have hn6 : 6 ≤ n := by omega
        have hstep : P517647576949170994.f1 n =
            P517647576949170994.f1 (n - 5) ^ P517647576949170994.f1 (n - 2) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 2, 2] (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simpa using hn6)
          have e1 : n - 5 < n := by omega
          have e2 : n - 2 < n := by omega
          simpa [P517647576949170994.f1, e1, e2] using h
        rw [hstep, IH (n - 5) (by omega), IH (n - 2) (by omega)]
        have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        have hn0 : n ≠ 0 := by omega
        have h50 : n - 5 ≠ 0 := by omega
        have h20 : n - 2 ≠ 0 := by omega
        rcases hr with hr | hr | hr | hr | hr
        · have h5m : (n - 5) % 5 = 0 := by omega
          have h2m : (n - 2) % 5 = 3 := by omega
          simp [hn0, h50, h20, h5m, h2m, hr]
        · have h5m : (n - 5) % 5 = 1 := by omega
          have h2m : (n - 2) % 5 = 4 := by omega
          simp [hn0, h50, h20, h5m, h2m, hr]
        · have h5m : (n - 5) % 5 = 2 := by omega
          have h2m : (n - 2) % 5 = 0 := by omega
          simp [hn0, h50, h20, h5m, h2m, hr]
        · have h5m : (n - 5) % 5 = 3 := by omega
          have h2m : (n - 2) % 5 = 1 := by omega
          simp [hn0, h50, h20, h5m, h2m, hr]
        · have h5m : (n - 5) % 5 = 4 := by omega
          have h2m : (n - 2) % 5 = 2 := by omega
          simp [hn0, h50, h20, h5m, h2m, hr]
  have hb : ∀ k : ℕ, A047373.P12421009453321775014.a k =
      (if k % 5 = 0 then 0 else if k % 5 = 1 then 1 else if k % 5 = 2 then 2 else if k % 5 = 3 then 3 else 5) + 7 * (k / 5) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := 0) (by decide)
          simpa [A047373.P12421009453321775014.a] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := 1) (by decide)
          simpa [A047373.P12421009453321775014.a] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := 2) (by decide)
          simpa [A047373.P12421009453321775014.a] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := 3) (by decide)
          simpa [A047373.P12421009453321775014.a] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := 4) (by decide)
          simpa [A047373.P12421009453321775014.a] using h
      · have hn5 : 5 ≤ n := by omega
        have hstep : A047373.P12421009453321775014.a n =
            A047373.P12421009453321775014.a (n - 5) + 7 := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n := n) (by simpa using hn5)
          have e1 : n - 5 < n := by omega
          simpa [A047373.P12421009453321775014.a, e1] using h
        rw [hstep, IH (n - 5) (by omega)]
        have hm : (n - 5) % 5 = n % 5 := by omega
        have hd : n / 5 = (n - 5) / 5 + 1 := by omega
        rw [hm, hd]
        ring
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P517647576949170994.f1 j) =
      A047373.P12421009453321775014.a n := by
    intro n
    induction n with
    | zero =>
      simp [Finset.sum_range_succ, hf 0, hb 0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf (n + 1), hb n, hb (n + 1)]
      have hn1 : n + 1 ≠ 0 := by omega
      have hr : (n + 1) % 5 = 0 ∨ (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 ∨ (n + 1) % 5 = 4 := by omega
      rcases hr with hr | hr | hr | hr | hr
      · have hnmod : n % 5 = 4 := by omega
        have hdiv : (n + 1) / 5 = n / 5 + 1 := by omega
        have e1 : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 then 1 else 2) = 2 := by simp [hn1, hr]
        have e2 : (if n % 5 = 0 then (0 : ℕ) else if n % 5 = 1 then 1 else if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) = 5 := by simp [hnmod]
        have e3 : (if (n + 1) % 5 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 then 1 else if (n + 1) % 5 = 2 then 2 else if (n + 1) % 5 = 3 then 3 else 5) = 0 := by simp [hr]
        rw [e1, e2, e3, hdiv]
        ring
      · have hnmod : n % 5 = 0 := by omega
        have hdiv : (n + 1) / 5 = n / 5 := by omega
        have e1 : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 then 1 else 2) = 1 := by simp [hn1, hr]
        have e2 : (if n % 5 = 0 then (0 : ℕ) else if n % 5 = 1 then 1 else if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) = 0 := by simp [hnmod]
        have e3 : (if (n + 1) % 5 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 then 1 else if (n + 1) % 5 = 2 then 2 else if (n + 1) % 5 = 3 then 3 else 5) = 1 := by simp [hr]
        rw [e1, e2, e3, hdiv]
        ring
      · have hnmod : n % 5 = 1 := by omega
        have hdiv : (n + 1) / 5 = n / 5 := by omega
        have e1 : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 then 1 else 2) = 1 := by simp [hn1, hr]
        have e2 : (if n % 5 = 0 then (0 : ℕ) else if n % 5 = 1 then 1 else if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) = 1 := by simp [hnmod]
        have e3 : (if (n + 1) % 5 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 then 1 else if (n + 1) % 5 = 2 then 2 else if (n + 1) % 5 = 3 then 3 else 5) = 2 := by simp [hr]
        rw [e1, e2, e3, hdiv]
        ring
      · have hnmod : n % 5 = 2 := by omega
        have hdiv : (n + 1) / 5 = n / 5 := by omega
        have e1 : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 then 1 else 2) = 1 := by simp [hn1, hr]
        have e2 : (if n % 5 = 0 then (0 : ℕ) else if n % 5 = 1 then 1 else if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) = 2 := by simp [hnmod]
        have e3 : (if (n + 1) % 5 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 then 1 else if (n + 1) % 5 = 2 then 2 else if (n + 1) % 5 = 3 then 3 else 5) = 3 := by simp [hr]
        rw [e1, e2, e3, hdiv]
        ring
      · have hnmod : n % 5 = 3 := by omega
        have hdiv : (n + 1) / 5 = n / 5 := by omega
        have e1 : (if n + 1 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 ∨ (n + 1) % 5 = 2 ∨ (n + 1) % 5 = 3 then 1 else 2) = 2 := by simp [hn1, hr]
        have e2 : (if n % 5 = 0 then (0 : ℕ) else if n % 5 = 1 then 1 else if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 5) = 3 := by simp [hnmod]
        have e3 : (if (n + 1) % 5 = 0 then (0 : ℕ) else if (n + 1) % 5 = 1 then 1 else if (n + 1) % 5 = 2 then 2 else if (n + 1) % 5 = 3 then 3 else 5) = 5 := by simp [hr]
        rw [e1, e2, e3, hdiv]
        ring
  intro n
  simp only [A047373.P517647576949170994.a, A047373, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hsum n]
