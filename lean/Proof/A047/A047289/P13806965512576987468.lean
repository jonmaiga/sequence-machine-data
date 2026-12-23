import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A017053(n), A047345(n+1)]` -/
theorem A047289.P13806965512576987468.correct : A047289.P13806965512576987468.Spec := by
  classical
  set F : ℕ → ℕ := fun n => 7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 4 else 6) with hFdef
  set P : ℕ → Prop := fun x => (∃ j, P13806965512576987468.f1 j = (x : ℤ)) ∨ ∃ j, P13806965512576987468.f2 j = (x : ℤ) with hPdef
  set G : ℕ → ℕ := fun m => 3 * (m / 7) + (if m % 7 ≤ 0 then 0 else if m % 7 ≤ 4 then 1 else if m % 7 ≤ 6 then 2 else 3) with hGdef
  set B : ℕ → ℤ := A047289.P5125561655512386469.a with hBdef
  have hf1 : ∀ j, P13806965512576987468.f1 j = 7 * (j : ℤ) + 6 := by
    intro j
    simp [P13806965512576987468.f1, A017053, A017053.P7458143650627556555.a]
  have hf2 : ∀ j, P13806965512576987468.f2 j = ⌈(7 * (j : ℚ)) / 2⌉ := by
    intro j
    simp [P13806965512576987468.f2, A047345, A047345.P6949138983340683766.a]
  have hf2e : ∀ k : ℕ, P13806965512576987468.f2 (2 * k) = 7 * (k : ℤ) := by
    intro k
    rw [hf2, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hf2o : ∀ k : ℕ, P13806965512576987468.f2 (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    rw [hf2, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hp : ∀ x : ℕ, P x ↔ x % 7 = 0 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    simp only [hPdef]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1] at hj
        have hx : 7 * j + 6 = x := by exact_mod_cast hj
        right
        right
        omega
      · obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
        · rw [hf2e] at hj
          have hx : 7 * k = x := by exact_mod_cast hj
          left
          omega
        · rw [hf2o] at hj
          have hx : 7 * k + 4 = x := by exact_mod_cast hj
          right
          left
          omega
    · intro hx
      rcases hx with hx | hx | hx
      · right
        obtain ⟨k, rfl⟩ : ∃ k, x = 7 * k := ⟨x / 7, by omega⟩
        refine ⟨2 * k, ?_⟩
        rw [hf2e]
        push_cast
        ring
      · right
        obtain ⟨k, rfl⟩ : ∃ k, x = 7 * k + 4 := ⟨x / 7, by omega⟩
        refine ⟨2 * k + 1, ?_⟩
        rw [hf2o]
        push_cast
        ring
      · left
        obtain ⟨k, rfl⟩ : ∃ k, x = 7 * k + 6 := ⟨x / 7, by omega⟩
        refine ⟨k, ?_⟩
        rw [hf1]
        push_cast
        ring
  have hFspec : ∀ q, F (3 * q) = 7 * q ∧ F (3 * q + 1) = 7 * q + 4 ∧ F (3 * q + 2) = 7 * q + 6 := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (3 * q) / 3 = q := by omega
      have h2 : (3 * q) % 3 = 0 := by omega
      simp [hFdef, h1, h2]
    · have h1 : (3 * q + 1) / 3 = q := by omega
      have h2 : (3 * q + 1) % 3 = 1 := by omega
      simp [hFdef, h1, h2]
    · have h1 : (3 * q + 2) / 3 = q := by omega
      have h2 : (3 * q + 2) % 3 = 2 := by omega
      simp [hFdef, h1, h2]
  have hpF : ∀ n, P (F n) := by
    intro n
    obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
    · apply (hp _).mpr
      left
      rw [(hFspec q).1]
      omega
    · apply (hp _).mpr
      right
      left
      rw [(hFspec q).2.1]
      omega
    · apply (hp _).mpr
      right
      right
      rw [(hFspec q).2.2]
      omega
  have hB0 : B 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [hBdef, A047289.P5125561655512386469.a] using h
  have hB1 : B 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [hBdef, A047289.P5125561655512386469.a] using h
  have hB2 : B 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [hBdef, A047289.P5125561655512386469.a] using h
  have hB3 : B 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [hBdef, A047289.P5125561655512386469.a] using h
  have hBstep : ∀ n, 4 ≤ n → B n = B (n - 1) + B (n - 3) - B (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simp only [hBdef, A047289.P5125561655512386469.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hFrec : ∀ n, 4 ≤ n → (F n : ℤ) = (F (n - 1) : ℤ) + (F (n - 3) : ℤ) - (F (n - 4) : ℤ) := by
    intro n hn
    obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
    · have hq : 2 ≤ q := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      have e1 : 3 * (q' + 2) - 1 = 3 * (q' + 1) + 2 := by omega
      have e3 : 3 * (q' + 2) - 3 = 3 * (q' + 1) := by omega
      have e4 : 3 * (q' + 2) - 4 = 3 * q' + 2 := by omega
      rw [e1, e3, e4, (hFspec (q' + 2)).1, (hFspec (q' + 1)).2.2, (hFspec (q' + 1)).1, (hFspec q').2.2]
      push_cast
      ring
    · have hq : 1 ≤ q := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e1 : 3 * (q' + 1) + 1 - 1 = 3 * (q' + 1) := by omega
      have e3 : 3 * (q' + 1) + 1 - 3 = 3 * q' + 1 := by omega
      have e4 : 3 * (q' + 1) + 1 - 4 = 3 * q' := by omega
      rw [e1, e3, e4, (hFspec (q' + 1)).2.1, (hFspec (q' + 1)).1, (hFspec q').2.1, (hFspec q').1]
      push_cast
      ring
    · have hq : 1 ≤ q := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e1 : 3 * (q' + 1) + 2 - 1 = 3 * (q' + 1) + 1 := by omega
      have e3 : 3 * (q' + 1) + 2 - 3 = 3 * q' + 2 := by omega
      have e4 : 3 * (q' + 1) + 2 - 4 = 3 * q' + 1 := by omega
      rw [e1, e3, e4, (hFspec (q' + 1)).2.2, (hFspec (q' + 1)).2.1, (hFspec q').2.2, (hFspec q').2.1]
      push_cast
      ring
  have hB : ∀ n, B n = (F n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hB0]
          simp [hFdef]
        · rw [hB1]
          simp [hFdef]
        · rw [hB2]
          simp [hFdef]
        · rw [hB3]
          simp [hFdef]
      · have hn4 : 4 ≤ n := by omega
        rw [hBstep n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega), hFrec n hn4]
  have hcountG : ∀ m, Nat.count P m = G m := by
    intro m
    induction m with
    | zero => simp [Nat.count_zero, hGdef]
    | succ m ih =>
      show Nat.count P (m + 1) = G (m + 1)
      rw [Nat.count_succ, ih]
      have hc : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
        have hlt : m % 7 < 7 := Nat.mod_lt m (by norm_num)
        omega
      rcases hc with hc | hc | hc | hc | hc | hc | hc
      · have h1 : (m + 1) % 7 = 1 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 2 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 3 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 4 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 5 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 6 := by omega
        have h2 : (m + 1) / 7 = m / 7 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
      · have h1 : (m + 1) % 7 = 0 := by omega
        have h2 : (m + 1) / 7 = m / 7 + 1 := by omega
        simp [hGdef, hc, h1, h2, hp] <;> omega
  have hcountF : ∀ n, Nat.count P (F n) = n := by
    intro n
    rw [hcountG]
    obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
    · rw [(hFspec q).1]
      have hd : (7 * q) / 7 = q := by omega
      have hm : (7 * q) % 7 = 0 := by omega
      simp [hGdef, hd, hm]
    · rw [(hFspec q).2.1]
      have hd : (7 * q + 4) / 7 = q := by omega
      have hm : (7 * q + 4) % 7 = 4 := by omega
      simp [hGdef, hd, hm]
    · rw [(hFspec q).2.2]
      have hd : (7 * q + 6) / 7 = q := by omega
      have hm : (7 * q + 6) % 7 = 6 := by omega
      simp [hGdef, hd, hm]
  have hnth : ∀ n, Nat.nth P n = F n := by
    intro n
    have h := Nat.nth_count (hpF n)
    rw [hcountF n] at h
    exact h
  intro n
  have ha : P13806965512576987468.a n = Nat.nth P n := by
    simp [P13806965512576987468.a, SequenceMachineLib.nth_eq, hPdef]
  rw [ha, hnth n]
  have hspec : A047289 (n + 1) = B n := by
    simp [A047289, hBdef]
  rw [hspec, hB n]
