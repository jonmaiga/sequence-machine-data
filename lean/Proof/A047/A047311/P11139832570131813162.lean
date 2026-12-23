import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[4%gcd(7, n)+n]` -/
theorem A047311.P11139832570131813162.correct : A047311.P11139832570131813162.Spec := by
  unfold P11139832570131813162.Spec
  have hf_le : ∀ n, P11139832570131813162.f1 n ≤ n + 4 := by
    intro n
    simp only [P11139832570131813162.f1, SequenceMachineLib.memo_apply]
    have hmod := Nat.mod_le 4 (Nat.gcd 7 n)
    omega
  have hgcd_mul : ∀ k, Nat.gcd 7 (7 * k) = 7 := by
    intro k
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left 7 (7 * k)
    · exact Nat.dvd_gcd (dvd_refl 7) (dvd_mul_right 7 k)
  have hf_mul : ∀ k, P11139832570131813162.f1 (7 * k) = 7 * k + 4 := by
    intro k
    simp only [P11139832570131813162.f1, SequenceMachineLib.memo_apply, hgcd_mul k]
    omega
  have hgcd_not : ∀ n, ¬ 7 ∣ n → Nat.gcd 7 n = 1 := by
    intro n hn
    have hprime : Nat.Prime 7 := by norm_num
    rcases hprime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 7 n) with h | h
    · exact h
    · exfalso
      apply hn
      have hd := Nat.gcd_dvd_right 7 n
      rwa [h] at hd
  have hf_not : ∀ n, ¬ 7 ∣ n → P11139832570131813162.f1 n = n := by
    intro n hn
    simp only [P11139832570131813162.f1, SequenceMachineLib.memo_apply, hgcd_not n hn]
    simp
  have hf_res : ∀ k r, 0 < r → r < 7 → P11139832570131813162.f1 (7 * k + r) = 7 * k + r := by
    intro k r hr1 hr2
    apply hf_not
    rintro ⟨t, ht⟩
    omega
  have hf5 : ∀ k, P11139832570131813162.f1 (7 * k + 5) = 7 * k + 5 := by
    intro k
    exact hf_res k 5 (by norm_num) (by norm_num)
  have hf6 : ∀ k, P11139832570131813162.f1 (7 * k + 6) = 7 * k + 6 := by
    intro k
    exact hf_res k 6 (by norm_num) (by norm_num)
  have hp0 : ∀ k, ∀ l < 7 * k, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k) := by
    intro k l hl
    rw [hf_mul k]
    have hle := hf_le l
    omega
  have hp5 : ∀ k, ∀ l < 7 * k + 5, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 5) := by
    intro k l hl
    rw [hf5 k]
    by_cases hdiv : 7 ∣ l
    · obtain ⟨t, rfl⟩ := hdiv
      rw [hf_mul t]
      omega
    · rw [hf_not l hdiv]
      omega
  have hp6 : ∀ k, ∀ l < 7 * k + 6, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 6) := by
    intro k l hl
    rw [hf6 k]
    by_cases hdiv : 7 ∣ l
    · obtain ⟨t, rfl⟩ := hdiv
      rw [hf_mul t]
      omega
    · rw [hf_not l hdiv]
      omega
  have hp_not1 : ∀ k, ¬ ∀ l < 7 * k + 1, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 1) := by
    intro k hall
    have hlt := hall (7 * k) (by omega)
    have e1 : P11139832570131813162.f1 (7 * k + 1) = 7 * k + 1 := hf_res k 1 (by norm_num) (by norm_num)
    rw [hf_mul k, e1] at hlt
    omega
  have hp_not2 : ∀ k, ¬ ∀ l < 7 * k + 2, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 2) := by
    intro k hall
    have hlt := hall (7 * k) (by omega)
    have e2 : P11139832570131813162.f1 (7 * k + 2) = 7 * k + 2 := hf_res k 2 (by norm_num) (by norm_num)
    rw [hf_mul k, e2] at hlt
    omega
  have hp_not3 : ∀ k, ¬ ∀ l < 7 * k + 3, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 3) := by
    intro k hall
    have hlt := hall (7 * k) (by omega)
    have e3 : P11139832570131813162.f1 (7 * k + 3) = 7 * k + 3 := hf_res k 3 (by norm_num) (by norm_num)
    rw [hf_mul k, e3] at hlt
    omega
  have hp_not4 : ∀ k, ¬ ∀ l < 7 * k + 4, P11139832570131813162.f1 l < P11139832570131813162.f1 (7 * k + 4) := by
    intro k hall
    have hlt := hall (7 * k) (by omega)
    have e4 : P11139832570131813162.f1 (7 * k + 4) = 7 * k + 4 := hf_res k 4 (by norm_num) (by norm_num)
    rw [hf_mul k, e4] at hlt
    omega
  have hchain : ∀ m, Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 5) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 ∧ Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 6) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 2 ∧ Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 7) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 3 := by
    intro m
    have c1 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 1) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 := by
      rw [Nat.count_succ, if_pos (hp0 m)]
    have c2 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 2) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 := by
      have e : 7 * m + 2 = (7 * m + 1) + 1 := by ring
      rw [e, Nat.count_succ, if_neg (hp_not1 m), c1]
    have c3 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 3) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 := by
      have e : 7 * m + 3 = (7 * m + 2) + 1 := by ring
      rw [e, Nat.count_succ, if_neg (hp_not2 m), c2]
    have c4 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 4) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 := by
      have e : 7 * m + 4 = (7 * m + 3) + 1 := by ring
      rw [e, Nat.count_succ, if_neg (hp_not3 m), c3]
    have c5 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 5) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 1 := by
      have e : 7 * m + 5 = (7 * m + 4) + 1 := by ring
      rw [e, Nat.count_succ, if_neg (hp_not4 m), c4]
    have c6 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 6) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 2 := by
      have e : 7 * m + 6 = (7 * m + 5) + 1 := by ring
      rw [e, Nat.count_succ, if_pos (hp5 m), c5]
    have c7 : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m + 7) = Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) + 3 := by
      have e : 7 * m + 7 = (7 * m + 6) + 1 := by ring
      rw [e, Nat.count_succ, if_pos (hp6 m), c6]
    exact ⟨c5, c6, c7⟩
  have hcount7 : ∀ m, Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * m) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hc := (hchain m).2.2
      have e : 7 * (m + 1) = 7 * m + 7 := by ring
      rw [e, hc, ih]
      ring
  have hn0 : ∀ k, Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (3 * k) = 7 * k := by
    intro k
    have h : Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * k)) = 7 * k := Nat.nth_count (hp0 k)
    rw [hcount7 k] at h
    exact h
  have hn1 : ∀ k, Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (3 * k + 1) = 7 * k + 5 := by
    intro k
    have h : Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * k + 5)) = 7 * k + 5 := Nat.nth_count (hp5 k)
    have hc : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * k + 5) = 3 * k + 1 := by
      rw [(hchain k).1, hcount7 k]
    rw [hc] at h
    exact h
  have hn2 : ∀ k, Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (3 * k + 2) = 7 * k + 6 := by
    intro k
    have h : Nat.nth (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * k + 6)) = 7 * k + 6 := Nat.nth_count (hp6 k)
    have hc : Nat.count (fun j => ∀ l < j, P11139832570131813162.f1 l < P11139832570131813162.f1 j) (7 * k + 6) = 3 * k + 2 := by
      rw [(hchain k).2.1, hcount7 k]
    rw [hc] at h
    exact h
  have hb0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hb1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hb2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hb3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hstep : ∀ n, 4 ≤ n → A047311.P14346593823484831739.a n = A047311.P14346593823484831739.a (n - 1) + A047311.P14346593823484831739.a (n - 3) - A047311.P14346593823484831739.a (n - 4) := by
    intro n hn
    have hle : ([4, 5, 6, 11] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hle
    simpa [A047311.P14346593823484831739.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hB : ∀ n, A047311.P14346593823484831739.a n = 7 * (((n / 3 : ℕ) : ℤ)) + 4 + (((n % 3 : ℕ) : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3]
      · have hn4' : 4 ≤ n := by omega
        rw [hstep n hn4', ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        omega
  intro n
  have ht : A047311 (n + 1) = A047311.P14346593823484831739.a n := by simp [A047311]
  rw [ht, hB n]
  have hcases : (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ (∃ k, n = 3 * k + 2) := by
    by_cases h0mod : n % 3 = 0
    · left
      exact ⟨n / 3, by omega⟩
    · by_cases h1mod : n % 3 = 1
      · right
        left
        exact ⟨n / 3, by omega⟩
      · right
        right
        exact ⟨n / 3, by omega⟩
  rcases hcases with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have haeq : P11139832570131813162.a (3 * k) = 7 * k + 4 := by
      simp only [P11139832570131813162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hn0 k, hf_mul k]
    rw [haeq]
    have hd : (3 * k) / 3 = k := by omega
    have hm : (3 * k) % 3 = 0 := by omega
    rw [hd, hm]
    push_cast; ring
  · have haeq : P11139832570131813162.a (3 * k + 1) = 7 * k + 5 := by
      simp only [P11139832570131813162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hn1 k, hf5 k]
    rw [haeq]
    have hd : (3 * k + 1) / 3 = k := by omega
    have hm : (3 * k + 1) % 3 = 1 := by omega
    rw [hd, hm]
    push_cast; ring
  · have haeq : P11139832570131813162.a (3 * k + 2) = 7 * k + 6 := by
      simp only [P11139832570131813162.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hn2 k, hf6 k]
    rw [haeq]
    have hd : (3 * k + 2) / 3 = k := by omega
    have hm : (3 * k + 2) % 3 = 2 := by omega
    rw [hd, hm]
    push_cast; ring
