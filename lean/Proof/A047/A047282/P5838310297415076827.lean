import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(2*n+n-1)/7]` -/
theorem A047282.P5838310297415076827.correct : A047282.P5838310297415076827.Spec := by
  intro n
  have hf : ∀ j : ℕ, P5838310297415076827.f1 j = (3 * (j : ℚ) - 1) / 7 := by
    intro j
    simp only [P5838310297415076827.f1, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hiff : ∀ j : ℕ, ((n : ℚ) < P5838310297415076827.f1 j) ↔ 7 * n + 1 < 3 * j := by
    intro j
    rw [hf j]
    constructor
    · intro h
      have h2 : ((7 * n + 1 : ℕ) : ℚ) < ((3 * j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h2 : ((7 * n + 1 : ℕ) : ℚ) < ((3 * j : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h2
      linarith
  have hge : ∀ j : ℕ, (n : ℚ) < P5838310297415076827.f1 j → 2 * n + 1 + (n + 1) / 3 ≤ j := by
    intro j hj
    have h := (hiff j).mp hj
    omega
  have hpj : (n : ℚ) < P5838310297415076827.f1 (2 * n + 1 + (n + 1) / 3) := (hiff _).mpr (by omega)
  have hinj : Function.Injective (fun k : ℕ => 2 * n + 1 + (n + 1) / 3 + k) := by
    intro a b h
    have h2 : 2 * n + 1 + (n + 1) / 3 + a = 2 * n + 1 + (n + 1) / 3 + b := h
    omega
  have hrange : (Set.range fun k : ℕ => 2 * n + 1 + (n + 1) / 3 + k).Infinite :=
    Set.infinite_range_of_injective hinj
  have hIci : (Set.Ici (2 * n + 1 + (n + 1) / 3)).Infinite := by
    apply Set.Infinite.mono _ hrange
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    simp only [Set.mem_Ici]
    omega
  have hinf : Set.Infinite {j : ℕ | (n : ℚ) < P5838310297415076827.f1 j} := by
    apply Set.Infinite.mono _ hIci
    intro x hx
    simp only [Set.mem_Ici] at hx
    exact (hiff x).mpr (by omega)
  have hcount : Nat.count (fun j => (n : ℚ) < P5838310297415076827.f1 j) (2 * n + 1 + (n + 1) / 3) = 0 := by
    have hgen : ∀ m : ℕ, m ≤ 2 * n + 1 + (n + 1) / 3 →
        Nat.count (fun j => (n : ℚ) < P5838310297415076827.f1 j) m = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ 2 * n + 1 + (n + 1) / 3 := by omega
        have hnot : ¬ ((n : ℚ) < P5838310297415076827.f1 m) := by
          intro hj
          have hh := hge m hj
          omega
        rw [Nat.count_succ, ih hm']
        simp [hnot]
    exact hgen _ le_rfl
  have hnthcount : Nat.nth (fun j => (n : ℚ) < P5838310297415076827.f1 j) (Nat.count (fun j => (n : ℚ) < P5838310297415076827.f1 j) (2 * n + 1 + (n + 1) / 3)) = 2 * n + 1 + (n + 1) / 3 := by
    first
      | exact Nat.nth_count hpj
      | exact Nat.nth_count_of_infinite hinf hpj
      | exact Nat.nth_count_of_infinite hpj hinf
      | exact Nat.nth_count hinf hpj
  have hnth : P5838310297415076827.a n = 2 * n + 1 + (n + 1) / 3 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P5838310297415076827.f1 j) 0 = 2 * n + 1 + (n + 1) / 3
    rw [SequenceMachineLib.nth_eq, ← hnthcount, hcount]
  have hfloor : ⌊((n : ℚ) + 1) / 3⌋ = (((n + 1) / 3 : ℕ) : ℤ) := by
    have hlo : (((n + 1) / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) + 1 := by
      have h : (n + 1) / 3 * 3 ≤ n + 1 := by omega
      exact_mod_cast h
    have hhi : (n : ℚ) + 1 < ((((n + 1) / 3 : ℕ) : ℚ) + 1) * 3 := by
      have h : n + 1 < ((n + 1) / 3 + 1) * 3 := by omega
      exact_mod_cast h
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [hnth]
  simp only [A047282, A047282.P12566216436458773350.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring
