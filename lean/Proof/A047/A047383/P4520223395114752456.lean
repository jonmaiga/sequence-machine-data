import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n-1+n)/7]` -/
theorem A047383.P4520223395114752456.correct : A047383.P4520223395114752456.Spec := by
  intro n
  have hp : ∀ j, ((n : ℚ) < P4520223395114752456.f1 j) ↔ (7 * n + 3) / 2 ≤ j := by
    intro j
    show ((n : ℚ) < (((j : ℤ) - 1 + (j : ℤ) : ℚ) / 7)) ↔ (7 * n + 3) / 2 ≤ j
    push_cast
    constructor
    · intro h
      have h' : (7 * (n : ℚ) + 1) < 2 * (j : ℚ) := by linarith
      have h'' : 7 * n + 1 < 2 * j := by exact_mod_cast h'
      omega
    · intro h
      have h' : 7 * n + 1 < 2 * j := by omega
      have h'' : (7 * (n : ℚ) + 1) < 2 * (j : ℚ) := by exact_mod_cast h'
      linarith
  have hpe : (n : ℚ) < P4520223395114752456.f1 ((7 * n + 3) / 2) := (hp _).mpr le_rfl
  have hfilter : (Finset.range ((7 * n + 3) / 2)).filter (fun j => (n : ℚ) < P4520223395114752456.f1 j) = ∅ := by
    ext j
    constructor
    · intro hj
      exfalso
      have hj' := Finset.mem_filter.mp hj
      have hjlt : j < (7 * n + 3) / 2 := Finset.mem_range.mp hj'.1
      have hjge := (hp j).mp hj'.2
      omega
    · intro hj
      simp at hj
  have hcount0 : Nat.count (fun j => (n : ℚ) < P4520223395114752456.f1 j) ((7 * n + 3) / 2) = 0 := by
    first
    | exact (by show ((Finset.range ((7 * n + 3) / 2)).filter (fun j => (n : ℚ) < P4520223395114752456.f1 j)).card = 0; simp [hfilter])
    | exact (by rw [Nat.count_eq_card_filter_range]; simp [hfilter])
  have hinf : {j | (n : ℚ) < P4520223395114752456.f1 j}.Infinite := by
    first
    | exact Set.infinite_of_forall_exists_gt fun N => ⟨N + (7 * n + 3) / 2 + 1, (hp _).mpr (by omega), by omega⟩
    | exact Set.infinite_of_forall_exists_gt fun N => ⟨N + (7 * n + 3) / 2 + 1, by omega, (hp _).mpr (by omega)⟩
    | exact Set.Infinite.mono (fun j hj => (hp j).mpr hj) Set.infinite_Ici
    | exact Set.infinite_Ici.mono (fun j hj => (hp j).mpr hj)
    | exact Set.Infinite.mono (fun j hj => (hp j).mpr hj) Set.Ici_infinite
  have hmceil : (((7 * n + 3) / 2 : ℕ) : ℤ) = ⌈(7 * (n : ℚ) + 2) / 2⌉ := by
    symm
    rw [Int.ceil_eq_iff]
    have h1 : 2 * ((7 * n + 3) / 2) ≤ 7 * n + 3 := by omega
    have h3 : 7 * n + 2 ≤ 2 * ((7 * n + 3) / 2) := by omega
    have h1q : (2 : ℚ) * (((7 * n + 3) / 2 : ℕ) : ℚ) ≤ 7 * (n : ℚ) + 3 := by
      have hh : ((2 * ((7 * n + 3) / 2) : ℕ) : ℚ) ≤ ((7 * n + 3 : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at hh
      linarith
    have h3q : 7 * (n : ℚ) + 2 ≤ (2 : ℚ) * (((7 * n + 3) / 2 : ℕ) : ℚ) := by
      have hh : ((7 * n + 2 : ℕ) : ℚ) ≤ ((2 * ((7 * n + 3) / 2) : ℕ) : ℚ) := by exact_mod_cast h3
      push_cast at hh
      linarith
    have hcast : ((((7 * n + 3) / 2 : ℕ) : ℤ) : ℚ) = (((7 * n + 3) / 2 : ℕ) : ℚ) := by
      first
      | exact Int.cast_natCast _
      | simp only [Int.cast_natCast]
      | push_cast
    rw [hcast]
    constructor <;> linarith
  have hn_eq : SequenceMachineLib.nth (fun j => (n : ℚ) < P4520223395114752456.f1 j) 0 = (7 * n + 3) / 2 := by
    rw [SequenceMachineLib.nth_eq]
    first
    | exact (by rw [← hcount0]; exact Nat.nth_count_eq hpe)
    | exact (by rw [← hcount0]; exact Nat.nth_count hpe)
    | exact Nat.nth_eq_iff.mpr (Or.inl ⟨hpe, hcount0⟩)
    | exact le_antisymm (by
        by_contra hnot
        have hlt : (7 * n + 3) / 2 < Nat.nth (fun j => (n : ℚ) < P4520223395114752456.f1 j) 0 := by omega
        have hc := Nat.count_nth_of_infinite hinf 0
        have hpos : 0 < Nat.count (fun j => (n : ℚ) < P4520223395114752456.f1 j) (Nat.nth (fun j => (n : ℚ) < P4520223395114752456.f1 j) 0) := by
          show 0 < ((Finset.range (Nat.nth (fun j => (n : ℚ) < P4520223395114752456.f1 j) 0)).filter (fun j => (n : ℚ) < P4520223395114752456.f1 j)).card
          exact Finset.card_pos.mpr ⟨(7 * n + 3) / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpe⟩⟩
        omega) ((hp _).mp (Nat.nth_mem_of_infinite hinf 0))
  simp only [P4520223395114752456.a, SequenceMachineLib.memo_apply, A047383, A047383.P13166064916328592741.a, Nat.add_sub_cancel]
  rw [hn_eq, hmceil]
