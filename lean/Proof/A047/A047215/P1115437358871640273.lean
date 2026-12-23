import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-2)+5` with `a(0)=0, a(1)=2` -/
theorem A047215.P1115437358871640273.correct : A047215.P1115437358871640273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · have hb0 : P1115437358871640273.a 0 = 0 :=
          SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ) (fun n a => a (n - 2) + 5) (by norm_num)
        norm_num [hb0, A047215, P13086733239284223739.a]
      · have hb1 : P1115437358871640273.a 1 = 2 :=
          SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ) (fun n a => a (n - 2) + 5) (by norm_num)
        norm_num [hb1, A047215, P13086733239284223739.a]
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hlen : ([0, 2] : List ℕ).length ≤ m + 2 := by
        show (2 : ℕ) ≤ m + 2
        omega
      have hb : P1115437358871640273.a (m + 2) = P1115437358871640273.a m + 5 := by
        have h := SequenceMachineLib.rec_of_le ([0, 2] : List ℕ) (fun n a => a (n - 2) + 5) hlen
        have hlt : m < m + 2 := by omega
        simpa [P1115437358871640273.a, hlt] using h
      have hih := ih m (by omega)
      simp [hb, hih, A047215, P13086733239284223739.a]
      have hr : (5 * ((m : ℚ) + 2)) / 2 = (5 * (m : ℚ)) / 2 + 5 := by ring
      rw [hr]
      simpa using (Int.floor_add_int ((5 * (m : ℚ)) / 2) 5).symm
