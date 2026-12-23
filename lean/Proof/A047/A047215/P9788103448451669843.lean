import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{d}[n, floor(2/#)]]` -/
theorem A047215.P9788103448451669843.correct : A047215.P9788103448451669843.Spec := by
  intro n
  have hterm : ∀ d : ℕ, ⌊2 / (d : ℚ)⌋ =
      (if d = 1 then (2 : ℤ) else if d = 2 then (1 : ℤ) else 0) := by
    intro d
    by_cases h0 : d = 0
    · subst d; norm_num
    by_cases h1 : d = 1
    · subst d; norm_num
    by_cases h2 : d = 2
    · subst d; norm_num
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    have hlt : (2 : ℚ) / d < 1 := by
      rw [div_lt_one hdpos]
      exact_mod_cast (show 2 < d by omega)
    have hge : (0 : ℚ) ≤ 2 / d := by positivity
    rw [if_neg h1, if_neg h2, Int.floor_eq_iff]
    exact ⟨by simpa using hge, by simpa using hlt⟩
  have hsumj : ∀ j : ℕ, P9788103448451669843.f1 j =
      ∑ d ∈ Nat.divisors j, ((if d = 1 then (2 : ℤ) else 0) +
        (if d = 2 then (1 : ℤ) else 0)) := by
    intro j
    simp only [P9788103448451669843.f1, P9788103448451669843.f2,
      SequenceMachineLib.memo_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [hterm d]
    by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;> simp [h1, h2]
  have hf : ∀ j : ℕ, P9788103448451669843.f1 j =
      if j = 0 then 0 else if Even j then 3 else 2 := by
    intro j
    by_cases hj0 : j = 0
    · subst j
      simp [P9788103448451669843.f1, P9788103448451669843.f2]
    · have hm1 : (1 : ℕ) ∈ Nat.divisors j := by
        simp [Nat.mem_divisors, hj0]
      by_cases hev : Even j
      · have hdvd : 2 ∣ j := by
          obtain ⟨r, hr⟩ := hev
          exact ⟨r, by omega⟩
        have hm2 : (2 : ℕ) ∈ Nat.divisors j := by
          simp [Nat.mem_divisors, hj0, hdvd]
        rw [hsumj j, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq, hm1, hm2, hj0, hev]
      · have hndvd : ¬ 2 ∣ j := by
          rintro ⟨r, hr⟩
          apply hev
          exact ⟨r, by omega⟩
        have hm2 : (2 : ℕ) ∉ Nat.divisors j := by
          simp [Nat.mem_divisors, hj0, hndvd]
        rw [hsumj j, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq, hm1, hm2, hj0, hev]
  have hrec : ∀ k : ℕ, P9788103448451669843.a (k + 1) =
      P9788103448451669843.a k + P9788103448451669843.f1 (k + 1) := by
    intro k
    simp only [P9788103448451669843.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha : ∀ k : ℕ, P9788103448451669843.a k =
      2 * (k : ℤ) + ((k / 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [P9788103448451669843.a, P9788103448451669843.f1,
        P9788103448451669843.f2]
    | succ k ih =>
      rw [hrec k, ih, hf (k + 1)]
      have hne : k + 1 ≠ 0 := by omega
      by_cases hev : Even (k + 1)
      · have hmod0 : (k + 1) % 2 = 0 := Nat.even_iff.mp hev
        simp [hne, hev]
        omega
      · have hmod1 : (k + 1) % 2 = 1 := by
          have hlt := Nat.mod_lt (k + 1) (show 0 < 2 by norm_num)
          have hdec := Nat.div_add_mod (k + 1) 2
          by_contra hne1
          apply hev
          exact ⟨(k + 1) / 2, by omega⟩
        simp [hne, hev]
        omega
  have hfloor : ⌊(5 * (n : ℚ)) / 2⌋ = 2 * (n : ℤ) + ((n / 2 : ℕ) : ℤ) := by
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hdiv : (q + q) / 2 = q := by omega
      rw [hdiv, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · have hdiv : (2 * q + 1) / 2 = q := by omega
      rw [hdiv, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  rw [ha n]
  simp only [A047215, A047215.P13086733239284223739.a,
    SequenceMachineLib.memo_apply]
  rw [hfloor]
