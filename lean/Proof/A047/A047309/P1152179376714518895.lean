import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047356(n+1)-1]` -/
theorem A047309.P1152179376714518895.correct : A047309.P1152179376714518895.Spec := by
  classical
  have hB0 : A047356.P11937709800670156664.a 0 = 1 := by
    simp [A047356.P11937709800670156664.a, SequenceMachineLib.rec_of_lt]
  have hC0 : A047309.P17026201279636722837.a 0 = 1 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hC1 : A047309.P17026201279636722837.a 1 = 3 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hC2 : A047309.P17026201279636722837.a 2 = 4 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hC3 : A047309.P17026201279636722837.a 3 = 5 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hC4 : A047309.P17026201279636722837.a 4 = 6 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hC5 : A047309.P17026201279636722837.a 5 = 8 := by
    simp [A047309.P17026201279636722837.a, SequenceMachineLib.rec_of_lt]
  have hBstep : ∀ k : ℕ, 1 ≤ k →
      A047356.P11937709800670156664.a k =
        7 * ((k : ℤ) + 1) - A047356.P11937709800670156664.a (k - 1) - 10 := by
    intro k hk
    have hlen : ([1] : List ℤ).length ≤ k := by simpa using hk
    have hrec := SequenceMachineLib.rec_of_le ([1] : List ℤ)
      (fun n a => (7 * ((n : ℤ) + 1)) - a (n - 1) - 10) hlen
    have hlt : k - 1 < k := by omega
    simp [A047356.P11937709800670156664.a, hrec, hlt]
  have hCstep : ∀ k : ℕ, 6 ≤ k →
      A047309.P17026201279636722837.a k =
        A047309.P17026201279636722837.a (k - 1) +
          A047309.P17026201279636722837.a (k - 5) -
            A047309.P17026201279636722837.a (k - 6) := by
    intro k hk
    have hlen : ([1, 3, 4, 5, 6, 8] : List ℤ).length ≤ k := by simpa using hk
    have hrec := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlen
    have hlt1 : k - 1 < k := by omega
    have hlt5 : k - 5 < k := by omega
    have hlt6 : k - 6 < k := by omega
    simp [A047309.P17026201279636722837.a, hrec, hlt1, hlt5, hlt6]
  have hC6 : A047309.P17026201279636722837.a 6 = 10 := by
    rw [hCstep 6 (by norm_num)]
    norm_num [hC5, hC1, hC0]
  have hC7 : A047309.P17026201279636722837.a 7 = 11 := by
    rw [hCstep 7 (by norm_num)]
    norm_num [hC6, hC2, hC1]
  have hC8 : A047309.P17026201279636722837.a 8 = 12 := by
    rw [hCstep 8 (by norm_num)]
    norm_num [hC7, hC3, hC2]
  have hC9 : A047309.P17026201279636722837.a 9 = 13 := by
    rw [hCstep 9 (by norm_num)]
    norm_num [hC8, hC4, hC3]
  have hBblock : ∀ m : ℕ,
      A047356.P11937709800670156664.a (2 * m) = 7 * (m : ℤ) + 1 ∧
        A047356.P11937709800670156664.a (2 * m + 1) = 7 * (m : ℤ) + 3 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [hB0]
      · have h1 := hBstep 1 (by norm_num)
        norm_num [hB0] at h1
        simpa using h1
    | succ m ih =>
      have heven : A047356.P11937709800670156664.a (2 * (m + 1)) =
          7 * ((m + 1 : ℕ) : ℤ) + 1 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring,
          hBstep (2 * m + 2) (by omega),
          show 2 * m + 2 - 1 = 2 * m + 1 by omega, ih.2]
        push_cast
        ring
      have hodd : A047356.P11937709800670156664.a (2 * (m + 1) + 1) =
          7 * ((m + 1 : ℕ) : ℤ) + 3 := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
          hBstep (2 * m + 3) (by omega),
          show 2 * m + 3 - 1 = 2 * m + 2 by omega,
          show 2 * m + 2 = 2 * (m + 1) by ring, heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hf1 : ∀ j : ℕ, P1152179376714518895.f1 j =
      A047356.P11937709800670156664.a j - 1 := by
    intro j
    have h : j + 1 - 1 = j := by omega
    simp [P1152179376714518895.f1, A047356, h]
  have hp_iff : ∀ x : ℕ,
      (∀ j, P1152179376714518895.f1 j ≠ (x : ℤ)) ↔
        (x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro hp
      have h0 : x % 7 ≠ 0 := by
        intro hx0
        apply hp (2 * (x / 7))
        rw [hf1, (hBblock (x / 7)).1]
        have hx : x = 7 * (x / 7) := by omega
        omega
      have h2 : x % 7 ≠ 2 := by
        intro hx2
        apply hp (2 * (x / 7) + 1)
        rw [hf1, (hBblock (x / 7)).2]
        have hx : x = 7 * (x / 7) + 2 := by omega
        omega
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      omega
    · intro hx j hj
      rw [hf1] at hj
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hj2 : j = 2 * m := by omega
        rw [hj2, (hBblock m).1] at hj
        omega
      · rw [hm, (hBblock m).2] at hj
        omega
  have hCpair : ∀ m : ℕ,
      (A047309.P17026201279636722837.a (5 * m) = 7 * (m : ℤ) + 1 ∧
        A047309.P17026201279636722837.a (5 * m + 1) = 7 * (m : ℤ) + 3 ∧
        A047309.P17026201279636722837.a (5 * m + 2) = 7 * (m : ℤ) + 4 ∧
        A047309.P17026201279636722837.a (5 * m + 3) = 7 * (m : ℤ) + 5 ∧
        A047309.P17026201279636722837.a (5 * m + 4) = 7 * (m : ℤ) + 6) ∧
      (A047309.P17026201279636722837.a (5 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) + 1 ∧
        A047309.P17026201279636722837.a (5 * (m + 1) + 1) =
          7 * ((m + 1 : ℕ) : ℤ) + 3 ∧
        A047309.P17026201279636722837.a (5 * (m + 1) + 2) =
          7 * ((m + 1 : ℕ) : ℤ) + 4 ∧
        A047309.P17026201279636722837.a (5 * (m + 1) + 3) =
          7 * ((m + 1 : ℕ) : ℤ) + 5 ∧
        A047309.P17026201279636722837.a (5 * (m + 1) + 4) =
          7 * ((m + 1 : ℕ) : ℤ) + 6) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa using hC0
        · simpa using hC1
        · simpa using hC2
        · simpa using hC3
        · simpa using hC4
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa using hC5
        · simpa using hC6
        · simpa using hC7
        · simpa using hC8
        · simpa using hC9
    | succ m ih =>
      obtain ⟨hm0, hm1, hm2, hm3, hm4⟩ := ih.1
      obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := ih.2
      have e0 : A047309.P17026201279636722837.a (5 * ((m + 1) + 1)) =
          7 * (((m + 1) + 1 : ℕ) : ℤ) + 1 := by
        rw [show 5 * ((m + 1) + 1) = 5 * m + 10 by ring,
          hCstep (5 * m + 10) (by omega),
          show 5 * m + 10 - 1 = 5 * (m + 1) + 4 by omega,
          show 5 * m + 10 - 5 = 5 * (m + 1) by omega,
          show 5 * m + 10 - 6 = 5 * m + 4 by omega,
          hn4, hn0, hm4]
        push_cast
        ring
      have e1 : A047309.P17026201279636722837.a (5 * ((m + 1) + 1) + 1) =
          7 * (((m + 1) + 1 : ℕ) : ℤ) + 3 := by
        rw [show 5 * ((m + 1) + 1) + 1 = 5 * m + 11 by ring,
          hCstep (5 * m + 11) (by omega),
          show 5 * m + 11 - 1 = 5 * ((m + 1) + 1) by omega,
          show 5 * m + 11 - 5 = 5 * (m + 1) + 1 by omega,
          show 5 * m + 11 - 6 = 5 * (m + 1) by omega,
          e0, hn1, hn0]
        push_cast
        ring
      have e2 : A047309.P17026201279636722837.a (5 * ((m + 1) + 1) + 2) =
          7 * (((m + 1) + 1 : ℕ) : ℤ) + 4 := by
        rw [show 5 * ((m + 1) + 1) + 2 = 5 * m + 12 by ring,
          hCstep (5 * m + 12) (by omega),
          show 5 * m + 12 - 1 = 5 * ((m + 1) + 1) + 1 by omega,
          show 5 * m + 12 - 5 = 5 * (m + 1) + 2 by omega,
          show 5 * m + 12 - 6 = 5 * (m + 1) + 1 by omega,
          e1, hn2, hn1]
        push_cast
        ring
      have e3 : A047309.P17026201279636722837.a (5 * ((m + 1) + 1) + 3) =
          7 * (((m + 1) + 1 : ℕ) : ℤ) + 5 := by
        rw [show 5 * ((m + 1) + 1) + 3 = 5 * m + 13 by ring,
          hCstep (5 * m + 13) (by omega),
          show 5 * m + 13 - 1 = 5 * ((m + 1) + 1) + 2 by omega,
          show 5 * m + 13 - 5 = 5 * (m + 1) + 3 by omega,
          show 5 * m + 13 - 6 = 5 * (m + 1) + 2 by omega,
          e2, hn3, hn2]
        push_cast
        ring
      have e4 : A047309.P17026201279636722837.a (5 * ((m + 1) + 1) + 4) =
          7 * (((m + 1) + 1 : ℕ) : ℤ) + 6 := by
        rw [show 5 * ((m + 1) + 1) + 4 = 5 * m + 14 by ring,
          hCstep (5 * m + 14) (by omega),
          show 5 * m + 14 - 1 = 5 * ((m + 1) + 1) + 3 by omega,
          show 5 * m + 14 - 5 = 5 * (m + 1) + 4 by omega,
          show 5 * m + 14 - 6 = 5 * (m + 1) + 3 by omega,
          e3, hn4, hn3]
        push_cast
        ring
      exact ⟨ih.2, e0, e1, e2, e3, e4⟩
  have hCblock : ∀ m : ℕ,
      A047309.P17026201279636722837.a (5 * m) = 7 * (m : ℤ) + 1 ∧
        A047309.P17026201279636722837.a (5 * m + 1) = 7 * (m : ℤ) + 3 ∧
        A047309.P17026201279636722837.a (5 * m + 2) = 7 * (m : ℤ) + 4 ∧
        A047309.P17026201279636722837.a (5 * m + 3) = 7 * (m : ℤ) + 5 ∧
        A047309.P17026201279636722837.a (5 * m + 4) = 7 * (m : ℤ) + 6 :=
    fun m => (hCpair m).1
  have hCform : ∀ n : ℕ, A047309.P17026201279636722837.a n =
      ((7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) : ℕ) : ℤ) := by
    intro n
    obtain ⟨m, r, hr, hn⟩ : ∃ m r, r < 5 ∧ n = 5 * m + r :=
      ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
    have hd : n / 5 = m := by omega
    have hm : n % 5 = r := by omega
    rw [hd, hm, hn]
    interval_cases r
    · simpa using (hCblock m).1
    · simpa using (hCblock m).2.1
    · simpa using (hCblock m).2.2.1
    · simpa using (hCblock m).2.2.2.1
    · simpa using (hCblock m).2.2.2.2
  have hEstrict : StrictMono (fun n : ℕ =>
      7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) := by
    intro a b hab
    obtain ⟨ma, ra, hra, ha⟩ : ∃ ma ra, ra < 5 ∧ a = 5 * ma + ra :=
      ⟨a / 5, a % 5, Nat.mod_lt a (by norm_num), by omega⟩
    obtain ⟨mb, rb, hrb, hb⟩ : ∃ mb rb, rb < 5 ∧ b = 5 * mb + rb :=
      ⟨b / 5, b % 5, Nat.mod_lt b (by norm_num), by omega⟩
    have hda : a / 5 = ma := by omega
    have hra5 : a % 5 = ra := by omega
    have hdb : b / 5 = mb := by omega
    have hrb5 : b % 5 = rb := by omega
    dsimp only
    rw [hda, hra5, hdb, hrb5]
    interval_cases ra <;> interval_cases rb <;> simp <;> omega
  have hEmem : ∀ n : ℕ,
      (∀ j, P1152179376714518895.f1 j ≠
        ((7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) : ℕ) : ℤ)) := by
    intro n
    obtain ⟨m, r, hr, hn⟩ : ∃ m r, r < 5 ∧ n = 5 * m + r :=
      ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
    have hd : n / 5 = m := by omega
    have hm : n % 5 = r := by omega
    rw [hp_iff, hd, hm]
    interval_cases r <;> simp <;> omega
  have hEsurj : ∀ x : ℕ,
      (∀ j, P1152179376714518895.f1 j ≠ (x : ℤ)) →
      ∃ n : ℕ, 7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) = x := by
    intro x hx
    rw [hp_iff] at hx
    obtain ⟨q, r, hr, hxeq⟩ : ∃ q r, r < 7 ∧ x = 7 * q + r :=
      ⟨x / 7, x % 7, Nat.mod_lt x (by norm_num), by omega⟩
    have hmod : x % 7 = r := by omega
    rw [hmod] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨5 * q, ?_⟩
      rw [(by omega : (5 * q) / 5 = q), (by omega : (5 * q) % 5 = 0)]
      simp
      omega
    · refine ⟨5 * q + 1, ?_⟩
      rw [(by omega : (5 * q + 1) / 5 = q), (by omega : (5 * q + 1) % 5 = 1)]
      simp
      omega
    · refine ⟨5 * q + 2, ?_⟩
      rw [(by omega : (5 * q + 2) / 5 = q), (by omega : (5 * q + 2) % 5 = 2)]
      simp
      omega
    · refine ⟨5 * q + 3, ?_⟩
      rw [(by omega : (5 * q + 3) / 5 = q), (by omega : (5 * q + 3) % 5 = 3)]
      simp
      omega
    · refine ⟨5 * q + 4, ?_⟩
      rw [(by omega : (5 * q + 4) / 5 = q), (by omega : (5 * q + 4) % 5 = 4)]
      simp
      omega
  have hcount : ∀ N : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ))
        (7 * (N / 5) + (if N % 5 = 0 then 1 else if N % 5 = 1 then 3 else
          if N % 5 = 2 then 4 else if N % 5 = 3 then 5 else 6)) = N := by
    intro N
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter
          (fun x : ℕ => ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ))
          (Finset.range (7 * (N / 5) + (if N % 5 = 0 then 1 else
            if N % 5 = 1 then 3 else if N % 5 = 2 then 4 else
              if N % 5 = 3 then 5 else 6))) =
        Finset.image (fun n : ℕ =>
          7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
            if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6))
          (Finset.range N) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hpx⟩
        obtain ⟨i, hi⟩ := hEsurj x hpx
        refine ⟨i, ?_, hi⟩
        by_contra hnot
        have hnot' : N ≤ i := by omega
        have hle : 7 * (N / 5) + (if N % 5 = 0 then 1 else if N % 5 = 1 then 3 else
            if N % 5 = 2 then 4 else if N % 5 = 3 then 5 else 6) ≤
          7 * (i / 5) + (if i % 5 = 0 then 1 else if i % 5 = 1 then 3 else
            if i % 5 = 2 then 4 else if i % 5 = 3 then 5 else 6) :=
          hEstrict.monotone hnot'
        omega
      · rintro ⟨i, hiN, rfl⟩
        exact ⟨hEstrict hiN, hEmem i⟩
    rw [hfilter, Finset.card_image_of_injective _ hEstrict.injective,
      Finset.card_range]
  have hinfinite :
      {x : ℕ | ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * a + 1, (hp_iff _).mpr ?_, by omega⟩
    omega
  have hnth : ∀ n : ℕ,
      Nat.nth (fun x : ℕ => ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ)) n =
        7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) := by
    intro n
    have hnc : Nat.nth (fun x : ℕ => ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, P1152179376714518895.f1 j ≠ (x : ℤ))
          (7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
            if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6))) =
        7 * (n / 5) + (if n % 5 = 0 then 1 else if n % 5 = 1 then 3 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) := by
      first
        | exact Nat.nth_count_of_infinite hinfinite (hEmem n)
        | exact Nat.nth_count_of_infinite (hEmem n) hinfinite
        | exact Nat.nth_count hinfinite (hEmem n)
        | exact Nat.nth_count (hEmem n) hinfinite
        | exact Nat.nth_count_of_infinite (hEmem n)
        | exact Nat.nth_count (hEmem n)
    rw [hcount n] at hnc
    exact hnc
  intro n
  have hR : A047309 (n + 1) =
      A047309.P17026201279636722837.a n := by
    simp [A047309]
  simp only [P1152179376714518895.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, hnth n, hR, hCform n]
