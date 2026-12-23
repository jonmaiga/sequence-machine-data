import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[2*n, 3*n+2]` -/
theorem A047262.P15454585433417009095.correct : A047262.P15454585433417009095.Spec := by
  classical
  set p : ℕ → Prop := fun x => (∃ j, P15454585433417009095.f1 j = x) ∨ ∃ j, P15454585433417009095.f2 j = x with hpdef
  set g : ℕ → ℕ := fun n => 6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 5) with hgdef
  have hg0 : ∀ k, g (4 * k) = 6 * k := by
    intro k
    have h1 : (4 * k) / 4 = k := by omega
    have h2 : (4 * k) % 4 = 0 := by omega
    simp only [hgdef]
    rw [h1, h2]
    simp
  have hg1 : ∀ k, g (4 * k + 1) = 6 * k + 2 := by
    intro k
    have h1 : (4 * k + 1) / 4 = k := by omega
    have h2 : (4 * k + 1) % 4 = 1 := by omega
    simp only [hgdef]
    rw [h1, h2]
    simp
  have hg2 : ∀ k, g (4 * k + 2) = 6 * k + 4 := by
    intro k
    have h1 : (4 * k + 2) / 4 = k := by omega
    have h2 : (4 * k + 2) % 4 = 2 := by omega
    simp only [hgdef]
    rw [h1, h2]
    simp
  have hg3 : ∀ k, g (4 * k + 3) = 6 * k + 5 := by
    intro k
    have h1 : (4 * k + 3) / 4 = k := by omega
    have h2 : (4 * k + 3) % 4 = 3 := by omega
    simp only [hgdef]
    rw [h1, h2]
    simp
  have hf1 : ∀ j, P15454585433417009095.f1 j = 2 * j := by
    intro j
    simp only [P15454585433417009095.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j, P15454585433417009095.f2 j = 3 * j + 2 := by
    intro j
    simp only [P15454585433417009095.f2, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x, p x ↔ ∃ m, g m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := ⟨j / 3, by omega⟩
        · refine ⟨4 * k, ?_⟩
          rw [hg0 k]
          omega
        · refine ⟨4 * k + 1, ?_⟩
          rw [hg1 k]
          omega
        · refine ⟨4 * k + 2, ?_⟩
          rw [hg2 k]
          omega
      · rw [hf2 j] at hj
        obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
        · refine ⟨4 * k + 1, ?_⟩
          rw [hg1 k]
          omega
        · refine ⟨4 * k + 3, ?_⟩
          rw [hg3 k]
          omega
    · rintro ⟨m, rfl⟩
      obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 := ⟨m / 4, by omega⟩
      · simp only [hpdef]
        left
        refine ⟨3 * k, ?_⟩
        rw [hf1 (3 * k), hg0 k]
        ring
      · simp only [hpdef]
        left
        refine ⟨3 * k + 1, ?_⟩
        rw [hf1 (3 * k + 1), hg1 k]
        ring
      · simp only [hpdef]
        left
        refine ⟨3 * k + 2, ?_⟩
        rw [hf1 (3 * k + 2), hg2 k]
        ring
      · simp only [hpdef]
        right
        refine ⟨2 * k + 1, ?_⟩
        rw [hf2 (2 * k + 1), hg3 k]
        ring
  have hsucc : ∀ n, g n < g (n + 1) := by
    intro n
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
    · rw [hg0 k, hg1 k]
      omega
    · have e : 4 * k + 1 + 1 = 4 * k + 2 := by ring
      rw [e, hg1 k, hg2 k]
      omega
    · have e : 4 * k + 2 + 1 = 4 * k + 3 := by ring
      rw [e, hg2 k, hg3 k]
      omega
    · have e : 4 * k + 3 + 1 = 4 * (k + 1) := by ring
      rw [e, hg3 k, hg0 (k + 1)]
      omega
  have hgmono : StrictMono g := strictMono_nat_of_lt_succ hsucc
  have hnth_all : ∀ n, Nat.nth p n = g n := by
    intro n
    have hcount : Nat.count p (g n) = n := by
      rw [Nat.count_eq_card_filter_range]
      have hfilter : Finset.filter p (Finset.range (g n)) = (Finset.range n).image g := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hxlt, hxP⟩
          obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
          refine ⟨m, ?_, hm⟩
          by_contra hge
          have hnm : n ≤ m := by omega
          have hle : g n ≤ g m := hgmono.monotone hnm
          rw [hm] at hle
          omega
        · rintro ⟨m, hmn, rfl⟩
          exact ⟨hgmono hmn, (hp_iff _).mpr ⟨m, rfl⟩⟩
      rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
    have hpgn : p (g n) := (hp_iff _).mpr ⟨n, rfl⟩
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  have hb0 : A047262.P17301446676815896594.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) hlt
    simp only [A047262.P17301446676815896594.a]
    simpa using h
  have hb1 : A047262.P17301446676815896594.a 1 = 2 := by
    have hlt : (1 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) hlt
    simp only [A047262.P17301446676815896594.a]
    simpa using h
  have hb2 : A047262.P17301446676815896594.a 2 = 4 := by
    have hlt : (2 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) hlt
    simp only [A047262.P17301446676815896594.a]
    simpa using h
  have hb3 : A047262.P17301446676815896594.a 3 = 5 := by
    have hlt : (3 : ℕ) < ([0, 2, 4, 5] : List ℕ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) hlt
    simp only [A047262.P17301446676815896594.a]
    simpa using h
  have hstep : ∀ N, 4 ≤ N → A047262.P17301446676815896594.a N = A047262.P17301446676815896594.a (N - 4) + 6 := by
    intro N hN
    have hlen : ([0, 2, 4, 5] : List ℕ).length ≤ N := by simpa using hN
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) hlen
    have hlt : N - 4 < N := by omega
    simp [hlt] at h
    simp only [A047262.P17301446676815896594.a]
    exact h
  have hb4 : ∀ k r, r < 4 → A047262.P17301446676815896594.a (4 * k + r) = g (4 * k + r) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      interval_cases r
      · show A047262.P17301446676815896594.a 0 = g 0
        rw [hb0]
        simpa using (hg0 0).symm
      · show A047262.P17301446676815896594.a 1 = g 1
        rw [hb1]
        simpa using (hg1 0).symm
      · show A047262.P17301446676815896594.a 2 = g 2
        rw [hb2]
        simpa using (hg2 0).symm
      · show A047262.P17301446676815896594.a 3 = g 3
        rw [hb3]
        simpa using (hg3 0).symm
    | succ k ih =>
      intro r hr
      have hih := ih r hr
      have hs := hstep (4 * (k + 1) + r) (by omega)
      have e1 : 4 * (k + 1) + r - 4 = 4 * k + r := by omega
      rw [e1] at hs
      rw [hs, hih]
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 from by omega) with rfl | rfl | rfl | rfl
      · simp only [add_zero]
        rw [hg0 k, hg0 (k + 1)]
        ring
      · rw [hg1 k, hg1 (k + 1)]
        ring
      · rw [hg2 k, hg2 (k + 1)]
        ring
      · rw [hg3 k, hg3 (k + 1)]
        ring
  have hb_all : ∀ n, A047262.P17301446676815896594.a n = g n := by
    intro n
    have h := hb4 (n / 4) (n % 4) (by omega)
    have e : 4 * (n / 4) + n % 4 = n := by omega
    rw [e] at h
    exact h
  intro n
  simp only [P15454585433417009095.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047262, ← hpdef]
  rw [show n + 1 - 1 = n by omega, hnth_all n, hb_all n]
