import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, n)+n+n]` -/
theorem A047262.P3042003325229751034.correct : A047262.P3042003325229751034.Spec := by
  classical
  have hlor : ∀ X : ℕ, Nat.lor 1 X = 2 * (X / 2) + 1 := by
    intro X
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ||| X).testBit i = (2 * (X / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (2 * (X / 2) + 1) := ⟨X / 2, by ring⟩
      simp [hodd]
    | succ i =>
      have e2 : (2 * (X / 2) + 1) / 2 = X / 2 := by omega
      have e0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, e2, e0]
      simp
  have hf1 : ∀ j, P3042003325229751034.f1 j = 2 * (j / 2) + 1 + j + j := by
    intro j
    simp only [P3042003325229751034.f1, SequenceMachineLib.memo_apply]
    rw [hlor]
  have hp : ∀ x : ℕ, (∀ j, P3042003325229751034.f1 j ≠ x) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 6))
        rw [hf1]
        have e : (2 * (x / 6)) / 2 = x / 6 := by omega
        rw [e]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf1]
        have e : (2 * (x / 6) + 1) / 2 = x / 6 := by omega
        rw [e]
        omega
    · intro h j hj
      obtain ⟨h1, h3⟩ := h
      rw [hf1] at hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj2 with hj2 | hj2 <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) m =
      m - (m + 4) / 6 - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P3042003325229751034.f1 j ≠ m
      · rw [if_pos hm]
        have hmmod := (hp m).mp hm
        obtain ⟨hm1, hm3⟩ := hmmod
        omega
      · rw [if_neg hm]
        have hmmod : m % 6 = 1 ∨ m % 6 = 3 := by
          by_contra hne
          push_neg at hne
          exact hm ((hp m).mpr hne)
        omega
  have hinf : {x : ℕ | ∀ j, P3042003325229751034.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1), ?_, by omega⟩
    show ∀ j, P3042003325229751034.f1 j ≠ 6 * (a + 1)
    apply (hp _).mpr
    constructor <;> omega
  have hBstep : ∀ n, 4 ≤ n → P17301446676815896594.a n =
      P17301446676815896594.a (n - 4) + 6 := by
    intro n hn
    have hlen : ([0, 2, 4, 5] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) hlen
    simp only [P17301446676815896594.a]
    rw [h]
    show (if n - 4 < n then SequenceMachineLib.rec [0, 2, 4, 5]
        (fun n a => a (n - 4) + 6) (n - 4) else 0) + 6 =
      SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n - 4) + 6
    rw [if_pos (by omega)]
  have hb0 : P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb1 : P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb2 : P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb3 : P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb_aux : ∀ k n, n < k → P17301446676815896594.a n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact (Nat.not_lt_zero n hn).elim
    | succ k ihk =>
      intro n hn
      by_cases hlt : n < 4
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        rw [hBstep n hn4, ihk (n - 4) (by omega)]
        have hmod : (n - 4) % 4 = n % 4 := by omega
        have hdiv : (n - 4) / 4 = n / 4 - 1 := by omega
        rw [hmod, hdiv]
        have hdiv1 : 1 ≤ n / 4 := by omega
        omega
  have hb : ∀ n, P17301446676815896594.a n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) :=
    fun n => hb_aux (n + 1) n (by omega)
  intro n
  have ha : P3042003325229751034.a n =
      Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n := by
    simp only [P3042003325229751034.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hmmod := (hp _).mp hmem
  obtain ⟨hm1, hm3⟩ := hmmod
  have hc := Nat.count_nth_of_infinite hinf n
  rw [hcount] at hc
  have hb_eq := hb n
  have hylt : (Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n) % 6 < 6 :=
    Nat.mod_lt _ (by norm_num)
  have hy_cases : (Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n) % 6 = 0 ∨
      (Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n) % 6 = 2 ∨
      (Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n) % 6 = 4 ∨
      (Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n) % 6 = 5 := by omega
  have hnlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn_cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hy : Nat.nth (fun x => ∀ j, P3042003325229751034.f1 j ≠ x) n =
      P17301446676815896594.a n := by
    rcases hn_cases with hn | hn | hn | hn <;>
      rcases hy_cases with hy6 | hy6 | hy6 | hy6 <;>
      simp [hn] at hb_eq <;> omega
  have hA : A047262 (n + 1) = (P17301446676815896594.a n : ℤ) := by
    simp [A047262]
  rw [ha, hA, hy]
