import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[gcd(4, n+2)+2*(n-1)]` -/
theorem A047394.P11680394000626577353.correct : A047394.P11680394000626577353.Spec := by
  have hgcd0 : ∀ n : ℕ, n % 4 = 0 → Nat.gcd 4 (n + 2) = 2 := by
    intro n hn
    have h1 : Nat.gcd 4 (n + 2) ∣ 4 := Nat.gcd_dvd_left 4 (n + 2)
    have h2 : Nat.gcd 4 (n + 2) ∣ n + 2 := Nat.gcd_dvd_right 4 (n + 2)
    have h2dvd : 2 ∣ Nat.gcd 4 (n + 2) := Nat.dvd_gcd (by decide) (by omega)
    have hpos : 0 < Nat.gcd 4 (n + 2) := by
      by_contra hc
      push_neg at hc
      have hz : Nat.gcd 4 (n + 2) = 0 := by omega
      rw [hz] at h1
      simp at h1
    have hle : Nat.gcd 4 (n + 2) ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    set g := Nat.gcd 4 (n + 2) with hgdef
    interval_cases g <;> omega
  have hgcd1 : ∀ n : ℕ, n % 4 = 1 → Nat.gcd 4 (n + 2) = 1 := by
    intro n hn
    have h1 : Nat.gcd 4 (n + 2) ∣ 4 := Nat.gcd_dvd_left 4 (n + 2)
    have h2 : Nat.gcd 4 (n + 2) ∣ n + 2 := Nat.gcd_dvd_right 4 (n + 2)
    have hpos : 0 < Nat.gcd 4 (n + 2) := by
      by_contra hc
      push_neg at hc
      have hz : Nat.gcd 4 (n + 2) = 0 := by omega
      rw [hz] at h1
      simp at h1
    have hle : Nat.gcd 4 (n + 2) ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    set g := Nat.gcd 4 (n + 2) with hgdef
    interval_cases g <;> omega
  have hgcd2 : ∀ n : ℕ, n % 4 = 2 → Nat.gcd 4 (n + 2) = 4 := by
    intro n hn
    have h1 : Nat.gcd 4 (n + 2) ∣ 4 := Nat.gcd_dvd_left 4 (n + 2)
    have h2 : Nat.gcd 4 (n + 2) ∣ n + 2 := Nat.gcd_dvd_right 4 (n + 2)
    have h4dvd : 4 ∣ Nat.gcd 4 (n + 2) := Nat.dvd_gcd (dvd_refl 4) (by omega)
    have hpos : 0 < Nat.gcd 4 (n + 2) := by
      by_contra hc
      push_neg at hc
      have hz : Nat.gcd 4 (n + 2) = 0 := by omega
      rw [hz] at h1
      simp at h1
    have hle : Nat.gcd 4 (n + 2) ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    set g := Nat.gcd 4 (n + 2) with hgdef
    interval_cases g <;> omega
  have hgcd3 : ∀ n : ℕ, n % 4 = 3 → Nat.gcd 4 (n + 2) = 1 := by
    intro n hn
    have h1 : Nat.gcd 4 (n + 2) ∣ 4 := Nat.gcd_dvd_left 4 (n + 2)
    have h2 : Nat.gcd 4 (n + 2) ∣ n + 2 := Nat.gcd_dvd_right 4 (n + 2)
    have hpos : 0 < Nat.gcd 4 (n + 2) := by
      by_contra hc
      push_neg at hc
      have hz : Nat.gcd 4 (n + 2) = 0 := by omega
      rw [hz] at h1
      simp at h1
    have hle : Nat.gcd 4 (n + 2) ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    set g := Nat.gcd 4 (n + 2) with hgdef
    interval_cases g <;> omega
  have hf0 : ∀ n : ℕ, n % 4 = 0 → P11680394000626577353.f1 n = 2 * (n : ℤ) := by
    intro n hn
    simp only [P11680394000626577353.f1, SequenceMachineLib.memo_apply, hgcd0 n hn]
    push_cast
    ring
  have hf1 : ∀ n : ℕ, n % 4 = 1 → P11680394000626577353.f1 n = 2 * (n : ℤ) - 1 := by
    intro n hn
    simp only [P11680394000626577353.f1, SequenceMachineLib.memo_apply, hgcd1 n hn]
    push_cast
    ring
  have hf2 : ∀ n : ℕ, n % 4 = 2 → P11680394000626577353.f1 n = 2 * (n : ℤ) + 2 := by
    intro n hn
    simp only [P11680394000626577353.f1, SequenceMachineLib.memo_apply, hgcd2 n hn]
    push_cast
    ring
  have hf3 : ∀ n : ℕ, n % 4 = 3 → P11680394000626577353.f1 n = 2 * (n : ℤ) - 1 := by
    intro n hn
    simp only [P11680394000626577353.f1, SequenceMachineLib.memo_apply, hgcd3 n hn]
    push_cast
    ring
  have hf_le : ∀ l : ℕ, P11680394000626577353.f1 l ≤ 2 * (l : ℤ) + 2 := by
    intro l
    have hcases : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by
      have hlt : l % 4 < 4 := Nat.mod_lt l (by norm_num)
      omega
    rcases hcases with h | h | h | h
    · rw [hf0 l h]
      omega
    · rw [hf1 l h]
      omega
    · rw [hf2 l h]
    · rw [hf3 l h]
      omega
  have hf_lower : ∀ j : ℕ, j % 4 ≠ 3 → 2 * (j : ℤ) - 1 ≤ P11680394000626577353.f1 j := by
    intro j hj
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 := by
      have hlt : j % 4 < 4 := Nat.mod_lt j (by norm_num)
      omega
    rcases hcases with h | h | h
    · rw [hf0 j h]
      omega
    · rw [hf1 j h]
    · rw [hf2 j h]
      omega
  have hrec_iff : ∀ j, (∀ l < j, P11680394000626577353.f1 l < P11680394000626577353.f1 j) ↔ j % 4 ≠ 3 := by
    intro j
    constructor
    · intro hrec hj3
      have hlt := hrec (j - 1) (by omega)
      have hpremod : (j - 1) % 4 = 2 := by omega
      rw [hf2 (j - 1) hpremod, hf3 j hj3] at hlt
      omega
    · intro hj l hl
      by_cases hj2 : j % 4 = 2
      · have hfl := hf_le l
        have hfj := hf2 j hj2
        omega
      · by_cases hpre : l = j - 1
        · subst hpre
          have hfjlow := hf_lower j hj
          have hj01 : j % 4 = 0 ∨ j % 4 = 1 := by
            have hlt : j % 4 < 4 := Nat.mod_lt j (by norm_num)
            omega
          rcases hj01 with hjc | hjc
          · have hm : (j - 1) % 4 = 3 := by omega
            have hfl := hf3 (j - 1) hm
            omega
          · have hm : (j - 1) % 4 = 0 := by omega
            have hfl := hf0 (j - 1) hm
            omega
        · have hl2 : l < j - 1 := by omega
          have hfl := hf_le l
          have hfjlow := hf_lower j hj
          omega
  have hcount_formula : ∀ m, Nat.count (fun j => j % 4 ≠ 3) m = m - m / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hunb : ∀ a : ℕ, ∃ b, a < b ∧ b % 4 ≠ 3 := by
    intro a
    exact ⟨4 * (a + 1), by omega, by omega⟩
  have hinf : {j : ℕ | j % 4 ≠ 3}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth : ∀ n, Nat.nth (fun j => j % 4 ≠ 3) n = n + n / 3 := by
    intro n
    have hp : (n + n / 3) % 4 ≠ 3 := by omega
    have hc : Nat.count (fun j => j % 4 ≠ 3) (n + n / 3) = n := by
      rw [hcount_formula]
      omega
    have h1 : Nat.nth (fun j => j % 4 ≠ 3) (Nat.count (fun j => j % 4 ≠ 3) (n + n / 3)) = n + n / 3 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hb_formula : ∀ n, A047394.P528486563902415208.a n = 8 * ((n / 3 : ℕ) : ℤ) + 2 * ((n % 3 : ℕ) : ℤ) ^ 2 - ((n % 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : 4 ≤ n
      · have hstep : A047394.P528486563902415208.a n = A047394.P528486563902415208.a (n - 1) + A047394.P528486563902415208.a (n - 3) - A047394.P528486563902415208.a (n - 4) := by
          have hrec := SequenceMachineLib.rec_of_le ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn4)
          simpa [A047394.P528486563902415208.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using hrec
        rw [hstep, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hn3cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
          omega
        rcases hn3cases with h | h | h
        · have h1 : (n - 1) % 3 = 2 := by omega
          have h3 : (n - 3) % 3 = 0 := by omega
          have h4 : (n - 4) % 3 = 2 := by omega
          simp only [h, h1, h3, h4] <;> push_cast <;> omega
        · have h1 : (n - 1) % 3 = 0 := by omega
          have h3 : (n - 3) % 3 = 1 := by omega
          have h4 : (n - 4) % 3 = 0 := by omega
          simp only [h, h1, h3, h4] <;> push_cast <;> omega
        · have h1 : (n - 1) % 3 = 1 := by omega
          have h3 : (n - 3) % 3 = 2 := by omega
          have h4 : (n - 4) % 3 = 1 := by omega
          simp only [h, h1, h3, h4] <;> push_cast <;> omega
      · have hnlt : n < 4 := by omega
        interval_cases n <;> norm_num [A047394.P528486563902415208.a, SequenceMachineLib.rec_of_lt]
  intro n
  have htarget : A047394 (n + 1) = A047394.P528486563902415208.a n := by simp [A047394]
  rw [htarget, hb_formula n]
  have hfun : (fun j => ∀ l < j, P11680394000626577353.f1 l < P11680394000626577353.f1 j) = (fun j => j % 4 ≠ 3) := by
    funext j
    exact propext (hrec_iff j)
  simp only [P11680394000626577353.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth]
  have hn3cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega
  rcases hn3cases with h | h | h
  · have hm : (n + n / 3) % 4 = 0 := by omega
    rw [hf0 _ hm]
    simp only [h] <;> push_cast <;> omega
  · have hm : (n + n / 3) % 4 = 1 := by omega
    rw [hf1 _ hm]
    simp only [h] <;> push_cast <;> omega
  · have hm : (n + n / 3) % 4 = 2 := by omega
    rw [hf2 _ hm]
    simp only [h] <;> push_cast <;> omega
