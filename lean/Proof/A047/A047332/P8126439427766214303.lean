import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=1, a(1)=4` -/
theorem A047332.P8126439427766214303.correct : A047332.P8126439427766214303.Spec := by
  classical
  intro n
  have hf_rec : ∀ k : ℕ, 2 ≤ k →
      A047332.P8126439427766214303.f1 k =
        7 + A047332.P8126439427766214303.f1 (k - 2) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [1, 4]
      (fun n f1 => 7 + f1 (n - 2)) k (by simpa using hk)
    simpa [A047332.P8126439427766214303.f1, hlt] using h
  have hf0 : A047332.P8126439427766214303.f1 0 = 1 := by
    simp [A047332.P8126439427766214303.f1, SequenceMachineLib.rec_of_lt]
  have hf1v : A047332.P8126439427766214303.f1 1 = 4 := by
    simp [A047332.P8126439427766214303.f1, SequenceMachineLib.rec_of_lt]
  have hf_form : ∀ t : ℕ,
      A047332.P8126439427766214303.f1 (2 * t) = 1 + 7 * t ∧
      A047332.P8126439427766214303.f1 (2 * t + 1) = 4 + 7 * t := by
    intro t
    induction t with
    | zero => simp [hf0, hf1v]
    | succ t ih =>
        constructor
        · have hrec := hf_rec (2 * (t + 1)) (by omega)
          have heq : 2 * (t + 1) - 2 = 2 * t := by omega
          rw [heq, ih.1] at hrec
          rw [hrec]
          ring
        · have hrec := hf_rec (2 * (t + 1) + 1) (by omega)
          have heq : 2 * (t + 1) + 1 - 2 = 2 * t + 1 := by omega
          rw [heq, ih.2] at hrec
          rw [hrec]
          ring
  have hf_mod : ∀ j : ℕ,
      A047332.P8126439427766214303.f1 j % 7 = 1 ∨
      A047332.P8126439427766214303.f1 j % 7 = 4 := by
    intro j
    have hcases : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
    rcases hcases with hj | hj
    · left
      rw [hj, (hf_form (j / 2)).1]
      omega
    · right
      rw [hj, (hf_form (j / 2)).2]
      omega
  have hf_of_mod : ∀ x : ℕ, x % 7 = 1 ∨ x % 7 = 4 →
      ∃ j, A047332.P8126439427766214303.f1 j = x := by
    intro x hx
    rcases hx with hx | hx
    · refine ⟨2 * (x / 7), ?_⟩
      rw [(hf_form (x / 7)).1]
      omega
    · refine ⟨2 * (x / 7) + 1, ?_⟩
      rw [(hf_form (x / 7)).2]
      omega
  have hB_rec : ∀ k : ℕ, 5 ≤ k →
      A047332.P15799004001134296057.a k =
        A047332.P15799004001134296057.a (k - 5) + 7 := by
    intro k hk
    have hlt : k - 5 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 2, 3, 5, 6]
      (fun n a => a (n - 5) + 7) k (by simpa using hk)
    simpa [A047332.P15799004001134296057.a, hlt] using h
  have hB0 : A047332.P15799004001134296057.a 0 = 0 := by
    simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047332.P15799004001134296057.a 1 = 2 := by
    simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hB2 : A047332.P15799004001134296057.a 2 = 3 := by
    simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hB3 : A047332.P15799004001134296057.a 3 = 5 := by
    simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hB4 : A047332.P15799004001134296057.a 4 = 6 := by
    simp [A047332.P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hBq : ∀ q r : ℕ, r < 5 →
      A047332.P15799004001134296057.a (5 * q + r) =
        (if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 3 else
          if r = 3 then 5 else 6) + 7 * q := by
    intro q
    induction q with
    | zero =>
        intro r hr
        interval_cases r <;> simp [hB0, hB1, hB2, hB3, hB4]
    | succ q ih =>
        intro r hr
        have hrec := hB_rec (5 * (q + 1) + r) (by omega)
        have heq : 5 * (q + 1) + r - 5 = 5 * q + r := by omega
        rw [heq, ih r hr] at hrec
        rw [hrec]
        ring
  have hBmod_aux : ∀ q r m : ℕ, r < 5 → m = 5 * q + r →
      A047332.P15799004001134296057.a m % 7 = 0 ∨
      A047332.P15799004001134296057.a m % 7 = 2 ∨
      A047332.P15799004001134296057.a m % 7 = 3 ∨
      A047332.P15799004001134296057.a m % 7 = 5 ∨
      A047332.P15799004001134296057.a m % 7 = 6 := by
    intro q r m hr hm
    have hBm := hBq q r hr
    rw [← hm] at hBm
    interval_cases r <;> simp at hBm <;> omega
  have hBmod : ∀ m : ℕ,
      A047332.P15799004001134296057.a m % 7 = 0 ∨
      A047332.P15799004001134296057.a m % 7 = 2 ∨
      A047332.P15799004001134296057.a m % 7 = 3 ∨
      A047332.P15799004001134296057.a m % 7 = 5 ∨
      A047332.P15799004001134296057.a m % 7 = 6 := by
    intro m
    exact hBmod_aux (m / 5) (m % 5) m (Nat.mod_lt m (by norm_num)) (by omega)
  have hgap_aux : ∀ q r m : ℕ, r < 5 → m = 5 * q + r →
      (A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 1 ∨
       A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 2) ∧
      (A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 2 →
       (A047332.P15799004001134296057.a m + 1) % 7 = 1 ∨
       (A047332.P15799004001134296057.a m + 1) % 7 = 4) := by
    intro q r m hr hm
    have hBm := hBq q r hr
    rw [← hm] at hBm
    interval_cases r
    · have hBm1 := hBq q 1 (by norm_num)
      have e1 : 5 * q + 1 = m + 1 := by omega
      rw [e1] at hBm1
      simp at hBm hBm1
      omega
    · have hBm1 := hBq q 2 (by norm_num)
      have e1 : 5 * q + 2 = m + 1 := by omega
      rw [e1] at hBm1
      simp at hBm hBm1
      omega
    · have hBm1 := hBq q 3 (by norm_num)
      have e1 : 5 * q + 3 = m + 1 := by omega
      rw [e1] at hBm1
      simp at hBm hBm1
      omega
    · have hBm1 := hBq q 4 (by norm_num)
      have e1 : 5 * q + 4 = m + 1 := by omega
      rw [e1] at hBm1
      simp at hBm hBm1
      omega
    · have hBm1 := hBq (q + 1) 0 (by norm_num)
      have e1 : 5 * (q + 1) + 0 = m + 1 := by omega
      rw [e1] at hBm1
      simp at hBm hBm1
      omega
  have hgap : ∀ m : ℕ,
      (A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 1 ∨
       A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 2) ∧
      (A047332.P15799004001134296057.a (m + 1) =
        A047332.P15799004001134296057.a m + 2 →
       (A047332.P15799004001134296057.a m + 1) % 7 = 1 ∨
       (A047332.P15799004001134296057.a m + 1) % 7 = 4) := by
    intro m
    exact hgap_aux (m / 5) (m % 5) m (Nat.mod_lt m (by norm_num)) (by omega)
  have hPg : ∀ m j : ℕ,
      A047332.P8126439427766214303.f1 j ≠
        A047332.P15799004001134296057.a m := by
    intro m j hj
    have hmodF := hf_mod j
    have hmodB := hBmod m
    have heq : A047332.P8126439427766214303.f1 j % 7 =
        A047332.P15799004001134296057.a m % 7 := by rw [hj]
    omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j,
        A047332.P8126439427766214303.f1 j ≠ x)
        (A047332.P15799004001134296057.a m) = m := by
    intro m
    induction m with
    | zero => simp [Nat.count, hB0]
    | succ m ih =>
        obtain ⟨hgap_or, hmid_imp⟩ := hgap m
        rcases hgap_or with hg | hg
        · rw [hg]
          simp [Nat.count_succ, hPg m, ih]
        · have hmidmod := hmid_imp hg
          obtain ⟨j0, hj0⟩ := hf_of_mod
            (A047332.P15799004001134296057.a m + 1) hmidmod
          have hnot : ¬ (∀ j,
              A047332.P8126439427766214303.f1 j ≠
                A047332.P15799004001134296057.a m + 1) := by
            intro hall
            exact hall j0 hj0
          have e : A047332.P15799004001134296057.a (m + 1) =
              (A047332.P15799004001134296057.a m + 1) + 1 := by omega
          rw [e]
          simp [Nat.count_succ, hnot, hPg m, ih]
  have ha_eq : A047332.P8126439427766214303.a n =
      A047332.P15799004001134296057.a n := by
    have h2 : Nat.nth (fun x => ∀ j,
        A047332.P8126439427766214303.f1 j ≠ x)
        (Nat.count (fun x => ∀ j,
          A047332.P8126439427766214303.f1 j ≠ x)
          (A047332.P15799004001134296057.a n)) =
        A047332.P15799004001134296057.a n :=
      Nat.nth_count (hPg n)
    rw [hcount n] at h2
    have h1 : A047332.P8126439427766214303.a n =
        Nat.nth (fun x => ∀ j,
          A047332.P8126439427766214303.f1 j ≠ x) n := by
      simp [A047332.P8126439427766214303.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  rw [ha_eq]
  simp [A047332]
