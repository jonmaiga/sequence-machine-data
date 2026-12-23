import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A008589(n), A047329(n+1)]` -/
theorem A047330.P1259172297008542213.correct : A047330.P1259172297008542213.Spec := by
  classical
  intro n
  set b : ℕ → ℤ := A047329.P9670378678923019251.a with hbdef
  set c : ℕ → ℤ := A047330.P14598785486968771483.a with hcdef
  set p : ℕ → Prop := fun x => (∃ j, P1259172297008542213.f1 j = (x : ℤ)) ∨
    ∃ j, P1259172297008542213.f2 j = (x : ℤ) with hpdef
  set g : ℕ → ℕ := fun m => 7 * (m / 5) +
    (if m % 5 = 0 then 0 else if m % 5 = 1 then 1 else if m % 5 = 2 then 3 else
      if m % 5 = 3 then 5 else 6) with hgdef
  have hf1 : ∀ j, P1259172297008542213.f1 j = ((7 * j : ℕ) : ℤ) := by
    intro j
    simp [P1259172297008542213.f1, A008589, A008589.P8963889148823201939.a]
  have hf2 : ∀ j, P1259172297008542213.f2 j = b j := by
    intro j
    simp [P1259172297008542213.f2, A047329, hbdef]
  have hb_rec : ∀ m, 5 ≤ m → b m = b (m - 1) + b (m - 4) - b (m - 5) := by
    intro m hm
    have hlen : ([1, 3, 5, 6, 8] : List ℤ).length ≤ m := by
      have h5 : ([1, 3, 5, 6, 8] : List ℤ).length = 5 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) hlen
    simp only [hbdef, A047329.P9670378678923019251.a, SequenceMachineLib.memo_apply]
    rw [h]
    simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
  have hb0 : b 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [hbdef, A047329.P9670378678923019251.a] using h
  have hb1 : b 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [hbdef, A047329.P9670378678923019251.a] using h
  have hb2 : b 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [hbdef, A047329.P9670378678923019251.a] using h
  have hb3 : b 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [hbdef, A047329.P9670378678923019251.a] using h
  have hb4 : b 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [hbdef, A047329.P9670378678923019251.a] using h
  have hb_per : ∀ n, b (n + 4) = b n + 7 := by
    intro n
    induction n with
    | zero =>
      norm_num [hb0, hb4]
    | succ n ih =>
      have hrec := hb_rec (n + 5) (by omega)
      have e1 : n + 5 - 1 = n + 4 := by omega
      have e2 : n + 5 - 4 = n + 1 := by omega
      have e3 : n + 5 - 5 = n := by omega
      rw [e1, e2, e3] at hrec
      show b (n + 5) = b (n + 1) + 7
      linarith [hrec, ih]
  have hb_block : ∀ k r, r < 4 → b (4 * k + r) =
      7 * (k : ℤ) + (if r = 0 then 1 else if r = 1 then 3 else if r = 2 then 5 else 6) := by
    intro k r hr
    induction k with
    | zero =>
      interval_cases r <;> simp [hb0, hb1, hb2, hb3]
    | succ k ih =>
      have e : 4 * (k + 1) + r = (4 * k + r) + 4 := by ring
      rw [e, hb_per, ih]
      push_cast
      ring
  have hc_eq : ∀ m, c m =
      SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] m := by
    intro m
    simp [hcdef, A047330.P14598785486968771483.a]
  have hn0 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hn1 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hn2 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 2 0 = 2 := rfl
  have hn3 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 3 0 = 2 := rfl
  have hn4 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hn5 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hd0 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 0 0 = 1 := rfl
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hc0 : c 0 = 0 := by
    rw [hc_eq, SequenceMachineLib.ogf_zero]
    exact hn0
  have hc1 : c 1 = 1 := by
    rw [hc_eq, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc_eq, hc0, hn1, hd0, hd1]
  have hc2 : c 2 = 3 := by
    rw [hc_eq, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc_eq, hc0, hc1, hn2, hd0, hd1, hd2]
  have hc3 : c 3 = 5 := by
    rw [hc_eq, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc_eq, hc0, hc1, hc2, hn3, hd0, hd1, hd2, hd3]
  have hc4 : c 4 = 6 := by
    rw [hc_eq, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc_eq, hc0, hc1, hc2, hc3, hn4, hd0, hd1, hd2, hd3, hd4]
  have hc5 : c 5 = 7 := by
    rw [hc_eq, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hc_eq, hc0, hc1, hc2, hc3, hc4, hn5, hd0, hd1, hd2, hd3, hd4, hd5]
  have hc_rec : ∀ m, 6 ≤ m → c m = c (m - 1) + c (m - 5) - c (m - 6) := by
    intro m hm
    have hlen1 : ([0, 1, 2, 2, 1, 1] : List ℤ).length ≤ m := by
      have h6 : ([0, 1, 2, 2, 1, 1] : List ℤ).length = 6 := rfl
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ m + 1 := by
      have h7 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] m hlen1 hlen2
    have hdenlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := rfl
    rw [hc_eq m, h, hc_eq (m - 1), hc_eq (m - 5), hc_eq (m - 6)]
    simp [hdenlen, Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] <;> ring
  have hc_per : ∀ n, c (n + 5) = c n + 7 := by
    intro n
    induction n with
    | zero =>
      norm_num [hc0, hc5]
    | succ n ih =>
      have hrec := hc_rec (n + 6) (by omega)
      have e1 : n + 6 - 1 = n + 5 := by omega
      have e2 : n + 6 - 5 = n + 1 := by omega
      have e3 : n + 6 - 6 = n := by omega
      rw [e1, e2, e3] at hrec
      show c (n + 6) = c (n + 1) + 7
      linarith [hrec, ih]
  have hc_block : ∀ k r, r < 5 → c (5 * k + r) =
      7 * (k : ℤ) + (if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 3 else
        if r = 3 then 5 else 6) := by
    intro k r hr
    induction k with
    | zero =>
      interval_cases r <;> simp [hc0, hc1, hc2, hc3, hc4]
    | succ k ih =>
      have e : 5 * (k + 1) + r = (5 * k + r) + 5 := by ring
      rw [e, hc_per, ih]
      push_cast
      ring
  have hg_block : ∀ k r, r < 5 → g (5 * k + r) =
      7 * k + (if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 3 else
        if r = 3 then 5 else 6) := by
    intro k r hr
    have hdiv : (5 * k + r) / 5 = k := by omega
    have hmod : (5 * k + r) % 5 = r := by omega
    simp [hgdef, hdiv, hmod]
  have hg_cast : ∀ m, ((g m : ℕ) : ℤ) = c m := by
    intro m
    have hm_eq : m = 5 * (m / 5) + m % 5 := by omega
    have hr : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hcm : c m = 7 * ((m / 5 : ℕ) : ℤ) +
        (if m % 5 = 0 then 0 else if m % 5 = 1 then 1 else if m % 5 = 2 then 3 else
          if m % 5 = 3 then 5 else 6) := by
      conv_lhs => rw [hm_eq]
      exact hc_block (m / 5) (m % 5) hr
    have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hcases with h | h | h | h | h <;> simp [hgdef, hcm, h]
  have hg_strict : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r :=
      ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have e : 5 * k + 0 + 1 = 5 * k + 1 := by ring
      rw [e, hg_block k 0 (by norm_num), hg_block k 1 (by norm_num)]
      simp <;> omega
    · have e : 5 * k + 1 + 1 = 5 * k + 2 := by ring
      rw [e, hg_block k 1 (by norm_num), hg_block k 2 (by norm_num)]
      simp <;> omega
    · have e : 5 * k + 2 + 1 = 5 * k + 3 := by ring
      rw [e, hg_block k 2 (by norm_num), hg_block k 3 (by norm_num)]
      simp <;> omega
    · have e : 5 * k + 3 + 1 = 5 * k + 4 := by ring
      rw [e, hg_block k 3 (by norm_num), hg_block k 4 (by norm_num)]
      simp <;> omega
    · have e : 5 * k + 4 + 1 = 5 * (k + 1) + 0 := by ring
      rw [e, hg_block k 4 (by norm_num), hg_block (k + 1) 0 (by norm_num)]
      simp <;> omega
  have hp_iff : ∀ x, p x ↔ ∃ m, g m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hnat : x = 7 * j := by omega
        refine ⟨5 * j + 0, ?_⟩
        rw [hg_block j 0 (by norm_num)]
        simp [hnat]
      · obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ j = 4 * k + r :=
          ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), by omega⟩
        interval_cases r
        · rw [hf2 (4 * k + 0), hb_block k 0 (by norm_num)] at hj
          simp at hj
          have hnat : x = 7 * k + 1 := by omega
          refine ⟨5 * k + 1, ?_⟩
          rw [hg_block k 1 (by norm_num)]
          simp [hnat]
        · rw [hf2 (4 * k + 1), hb_block k 1 (by norm_num)] at hj
          simp at hj
          have hnat : x = 7 * k + 3 := by omega
          refine ⟨5 * k + 2, ?_⟩
          rw [hg_block k 2 (by norm_num)]
          simp [hnat]
        · rw [hf2 (4 * k + 2), hb_block k 2 (by norm_num)] at hj
          simp at hj
          have hnat : x = 7 * k + 5 := by omega
          refine ⟨5 * k + 3, ?_⟩
          rw [hg_block k 3 (by norm_num)]
          simp [hnat]
        · rw [hf2 (4 * k + 3), hb_block k 3 (by norm_num)] at hj
          simp at hj
          have hnat : x = 7 * k + 6 := by omega
          refine ⟨5 * k + 4, ?_⟩
          rw [hg_block k 4 (by norm_num)]
          simp [hnat]
    · rintro ⟨m, rfl⟩
      obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ m = 5 * k + r :=
        ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num), by omega⟩
      interval_cases r
      · rw [hg_block k 0 (by norm_num)]
        simp only [hpdef]
        left
        refine ⟨k, ?_⟩
        rw [hf1 k]
        simp
      · rw [hg_block k 1 (by norm_num)]
        simp only [hpdef]
        right
        refine ⟨4 * k + 0, ?_⟩
        rw [hf2 (4 * k + 0), hb_block k 0 (by norm_num)]
        simp
      · rw [hg_block k 2 (by norm_num)]
        simp only [hpdef]
        right
        refine ⟨4 * k + 1, ?_⟩
        rw [hf2 (4 * k + 1), hb_block k 1 (by norm_num)]
        simp
      · rw [hg_block k 3 (by norm_num)]
        simp only [hpdef]
        right
        refine ⟨4 * k + 2, ?_⟩
        rw [hf2 (4 * k + 2), hb_block k 2 (by norm_num)]
        simp
      · rw [hg_block k 4 (by norm_num)]
        simp only [hpdef]
        right
        refine ⟨4 * k + 3, ?_⟩
        rw [hf2 (4 * k + 3), hb_block k 3 (by norm_num)]
        simp
  have hcount : Nat.count p (g n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (g n)) =
        (Finset.range n).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : g n ≤ g m := hg_strict.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hg_strict hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hg_strict.injective, Finset.card_range]
  have hpgn : p (g n) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = g n := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  have ha_eq : P1259172297008542213.a n = Nat.nth p n := by
    simp only [P1259172297008542213.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, ← hpdef]
  have htarget : A047330 (n + 1) = c n := by
    simp [A047330, ← hcdef]
  rw [ha_eq, hnth, hg_cast n, htarget]
