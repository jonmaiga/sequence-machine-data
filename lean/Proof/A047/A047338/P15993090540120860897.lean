import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047320(n+1)]` -/
theorem A047338.P15993090540120860897.correct : A047338.P15993090540120860897.Spec := by
  classical
  have hB0 : A047320.P2280778315708017815.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hB1 : A047320.P2280778315708017815.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hB2 : A047320.P2280778315708017815.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hB3 : A047320.P2280778315708017815.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047320.P2280778315708017815.a] using h
  have hrec : ∀ n, 4 ≤ n →
      A047320.P2280778315708017815.a n =
        A047320.P2280778315708017815.a (n - 1) +
        A047320.P2280778315708017815.a (n - 3) -
        A047320.P2280778315708017815.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simpa [A047320.P2280778315708017815.a, h1, h2, h3] using h
  have hB4 : A047320.P2280778315708017815.a 4 = 12 := by
    rw [hrec 4 (by omega)]
    norm_num [hB0, hB1, hB3]
  have hB5 : A047320.P2280778315708017815.a 5 = 13 := by
    rw [hrec 5 (by omega)]
    norm_num [hB1, hB2, hB4]
  have hB6 : A047320.P2280778315708017815.a 6 = 14 := by
    rw [hrec 6 (by omega)]
    norm_num [hB2, hB3, hB5]
  have hper : ∀ m, A047320.P2280778315708017815.a (m + 3) =
      A047320.P2280778315708017815.a m + 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;>
          norm_num [hB0, hB1, hB2, hB3, hB4, hB5, hB6]
      · have hm4 : 4 ≤ m := by omega
        have ih' := ih (m - 1) (by omega)
        have hAm := hrec (m + 3) (by omega)
        rw [show m + 3 - 1 = m + 2 by omega,
          show m + 3 - 3 = m by omega,
          show m + 3 - 4 = m - 1 by omega] at hAm
        rw [show m - 1 + 3 = m + 2 by omega] at ih'
        omega
  have hform0 : ∀ q, A047320.P2280778315708017815.a (3 * q) = 7 * (q : ℤ) := by
    intro q
    induction q with
    | zero => simp [hB0]
    | succ q ih =>
      have e : 3 * (q + 1) = 3 * q + 3 := by ring
      rw [e, hper (3 * q), ih]
      push_cast
      ring
  have hform1 : ∀ q, A047320.P2280778315708017815.a (3 * q + 1) = 7 * (q : ℤ) + 5 := by
    intro q
    induction q with
    | zero => simp [hB1]
    | succ q ih =>
      have e : 3 * (q + 1) + 1 = (3 * q + 1) + 3 := by ring
      rw [e, hper (3 * q + 1), ih]
      push_cast
      ring
  have hform2 : ∀ q, A047320.P2280778315708017815.a (3 * q + 2) = 7 * (q : ℤ) + 6 := by
    intro q
    induction q with
    | zero => simp [hB2]
    | succ q ih =>
      have e : 3 * (q + 1) + 2 = (3 * q + 2) + 3 := by ring
      rw [e, hper (3 * q + 2), ih]
      push_cast
      ring
  have hclass : ∀ j,
      (∃ q : ℕ, A047320.P2280778315708017815.a j = 7 * (q : ℤ)) ∨
      (∃ q : ℕ, A047320.P2280778315708017815.a j = 7 * (q : ℤ) + 5) ∨
      (∃ q : ℕ, A047320.P2280778315708017815.a j = 7 * (q : ℤ) + 6) := by
    intro j
    have hcases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
      have hlt := Nat.mod_lt j (show 0 < 3 by norm_num)
      omega
    rcases hcases with hc | hc | hc
    · left
      refine ⟨j / 3, ?_⟩
      have he : A047320.P2280778315708017815.a j =
          A047320.P2280778315708017815.a (3 * (j / 3)) := by
        congr 1
        omega
      rw [he]
      exact hform0 _
    · right
      left
      refine ⟨j / 3, ?_⟩
      have he : A047320.P2280778315708017815.a j =
          A047320.P2280778315708017815.a (3 * (j / 3) + 1) := by
        congr 1
        omega
      rw [he]
      exact hform1 _
    · right
      right
      refine ⟨j / 3, ?_⟩
      have he : A047320.P2280778315708017815.a j =
          A047320.P2280778315708017815.a (3 * (j / 3) + 2) := by
        congr 1
        omega
      rw [he]
      exact hform2 _
  have hf1 : ∀ j, P15993090540120860897.f1 j =
      A047320.P2280778315708017815.a j := by
    intro j
    simp [P15993090540120860897.f1, A047320]
  have hp : ∀ x : ℕ, (∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) ↔
      (x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4) := by
    intro x
    constructor
    · intro h
      have hne0 : x % 7 ≠ 0 := by
        intro hx
        have hxeq : x = 7 * (x / 7) := by omega
        apply h (3 * (x / 7))
        rw [hf1, hform0]
        have hcast : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) := by exact_mod_cast hxeq
        rw [hcast]
      have hne5 : x % 7 ≠ 5 := by
        intro hx
        have hxeq : x = 7 * (x / 7) + 5 := by omega
        apply h (3 * (x / 7) + 1)
        rw [hf1, hform1]
        have hcast : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 5 := by exact_mod_cast hxeq
        rw [hcast]
      have hne6 : x % 7 ≠ 6 := by
        intro hx
        have hxeq : x = 7 * (x / 7) + 6 := by omega
        apply h (3 * (x / 7) + 2)
        rw [hf1, hform2]
        have hcast : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 6 := by exact_mod_cast hxeq
        rw [hcast]
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      omega
    · intro h j hj
      rw [hf1] at hj
      rcases hclass j with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · have hcast : (x : ℤ) = 7 * (q : ℤ) := by rw [← hj, hq]
        have hxnat : x = 7 * q := by exact_mod_cast hcast
        omega
      · have hcast : (x : ℤ) = 7 * (q : ℤ) + 5 := by rw [← hj, hq]
        have hxnat : x = 7 * q + 5 := by exact_mod_cast hcast
        omega
      · have hcast : (x : ℤ) = 7 * (q : ℤ) + 6 := by rw [← hj, hq]
        have hxnat : x = 7 * q + 6 := by exact_mod_cast hcast
        omega
  have hcount : ∀ m, Nat.count (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) m =
      m - ((m + 6) / 7 + (m + 1) / 7 + m / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hm7 : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 := (hp m).mp hm
        omega
      · have hnot : ¬ (m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4) := by
          intro hc
          exact hm ((hp m).mpr hc)
        have hlt : m % 7 < 7 := Nat.mod_lt m (by norm_num)
        have hm7 : m % 7 = 0 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
        omega
  have hinf : {x : ℕ | ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1) + 1, ?_, by omega⟩
    exact (hp _).mpr (Or.inl (by omega))
  have hn_th : ∀ n, Nat.nth (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) n =
      n + 1 + 3 * (n / 4) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    have hmem7 : Nat.nth (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) n % 7 = 1 ∨
        Nat.nth (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) n % 7 = 2 ∨
        Nat.nth (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) n % 7 = 3 ∨
        Nat.nth (fun x => ∀ j, P15993090540120860897.f1 j ≠ (x : ℤ)) n % 7 = 4 :=
      (hp _).mp hmem
    rcases hmem7 with h7 | h7 | h7 | h7 <;> omega
  intro n
  have hfloor : ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    have hle : (n / 4) * 4 ≤ n := by omega
    have hlt : n < (n / 4 + 1) * 4 := by omega
    have hleQ : ((n / 4 : ℕ) : ℚ) * 4 ≤ (n : ℚ) := by exact_mod_cast hle
    have hltQ : (n : ℚ) < (((n / 4 + 1 : ℕ)) : ℚ) * 4 := by exact_mod_cast hlt
    push_cast at hleQ hltQ
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [P15993090540120860897.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, hn_th n]
  simp only [A047338, A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply,
    show n + 1 - 1 = n from rfl, hfloor]
  push_cast
  ring
