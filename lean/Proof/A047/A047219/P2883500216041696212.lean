import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)]+n` -/
theorem A047219.P2883500216041696212.correct : A047219.P2883500216041696212.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P2883500216041696212.f1 j = Nat.lcm 3 j := by
    intro j
    simp only [P2883500216041696212.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P2883500216041696212.f1 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1]
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.dvd_of_mod_eq_zero hx
        · exact dvd_refl x
      · exact Nat.dvd_lcm_right 3 x
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 3 ∣ Nat.lcm 3 j := Nat.dvd_lcm_left 3 j
      rw [hj] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P2883500216041696212.a k =
      Nat.nth (fun x => ∀ j, P2883500216041696212.f1 j ≠ x) k + k := by
    intro k
    simp only [P2883500216041696212.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P2883500216041696212.f1 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 = 0
      · have hpm : ¬ ∀ j, P2883500216041696212.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P2883500216041696212.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P2883500216041696212.f1 j ≠ n + 1 + n / 2 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P2883500216041696212.f1 j ≠ x)
      (n + 1 + n / 2) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P2883500216041696212.f1 j ≠ x) n =
      n + 1 + n / 2 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P2883500216041696212.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hrec2 : ∀ k : ℕ, P1237294872039489274.a (k + 2) =
      P1237294872039489274.a k + 5 := by
    intro k
    have hk : k < k + 2 := by omega
    have hlen : ([1, 3] : List ℕ).length ≤ k + 2 := by
      show 2 ≤ k + 2
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5) hlen
    simp [hk] at h
    simpa [P1237294872039489274.a] using h
  have h0 : P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5)
      (by show 0 < 2; norm_num)
    simpa [P1237294872039489274.a] using h
  have h1 : P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5)
      (by show 1 < 2; norm_num)
    simpa [P1237294872039489274.a] using h
  have hpair : ∀ n : ℕ, P1237294872039489274.a n = 2 * n + 1 + n / 2 ∧
      P1237294872039489274.a (n + 1) = 2 * (n + 1) + 1 + (n + 1) / 2 := by
    intro n
    induction n with
    | zero =>
      constructor <;> simp [h0, h1]
    | succ n IH =>
      refine ⟨IH.2, ?_⟩
      have h2 : P1237294872039489274.a (n + 1 + 1) =
          P1237294872039489274.a n + 5 := hrec2 n
      rw [h2, IH.1]
      omega
  have hrec : ∀ n : ℕ, P1237294872039489274.a n = 2 * n + 1 + n / 2 :=
    fun n => (hpair n).1
  have hA : A047219 (n + 1) = (P1237294872039489274.a n : ℤ) := by
    simp [A047219]
  rw [hA, ha_eq n, hnth, hrec n]
  push_cast
  ring
