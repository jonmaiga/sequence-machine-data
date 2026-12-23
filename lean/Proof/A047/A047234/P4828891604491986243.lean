import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[1, gcd(n+2, (n+2)%3)]` -/
theorem A047234.P4828891604491986243.correct : A047234.P4828891604491986243.Spec := by
  set p : ℕ → Prop := fun j => 1 < Nat.gcd (j + 2) ((j + 2) % 3) with hpdef
  set g : ℕ → ℕ := fun n => if n % 3 = 1 then 2 * n - 1 else 2 * n with hgdef
  have hp_g : ∀ n, p (g n) := by
    intro n
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hn | hn | hn
    · have hg_eq : g n = 2 * n := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 2 * n
        split_ifs <;> omega
      have hm3 : (g n + 2) % 3 = 2 := by
        rw [hg_eq]; omega
      have hdvd : 2 ∣ g n + 2 := by
        rw [hg_eq]; exact ⟨n + 1, by ring⟩
      have hgcd : Nat.gcd (g n + 2) 2 = 2 := by
        apply Nat.dvd_antisymm
        · exact Nat.gcd_dvd_right _ _
        · exact Nat.dvd_gcd hdvd dvd_rfl
      show 1 < Nat.gcd (g n + 2) ((g n + 2) % 3)
      rw [hm3, hgcd]
      norm_num
    · have hg_eq : g n = 2 * n - 1 := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 2 * n - 1
        split_ifs <;> omega
      have hm_eq : g n + 2 = 2 * n + 1 := by
        rw [hg_eq]; omega
      have hm3 : (g n + 2) % 3 = 0 := by omega
      show 1 < Nat.gcd (g n + 2) ((g n + 2) % 3)
      rw [hm3, Nat.gcd_zero_right, hm_eq]; omega
    · have hg_eq : g n = 2 * n := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 2 * n
        split_ifs <;> omega
      have hm_eq : g n + 2 = 2 * n + 2 := by
        rw [hg_eq]
      have hm3 : (g n + 2) % 3 = 0 := by omega
      show 1 < Nat.gcd (g n + 2) ((g n + 2) % 3)
      rw [hm3, Nat.gcd_zero_right, hm_eq]; omega
  have hp0 : ∀ q, p (6 * q) := by
    intro q
    have hg_eq : g (3 * q) = 6 * q := by
      show (if (3 * q) % 3 = 1 then 2 * (3 * q) - 1 else 2 * (3 * q)) = 6 * q
      split_ifs <;> omega
    have h := hp_g (3 * q)
    rw [hg_eq] at h
    exact h
  have hp1 : ∀ q, p (6 * q + 1) := by
    intro q
    have hg_eq : g (3 * q + 1) = 6 * q + 1 := by
      show (if (3 * q + 1) % 3 = 1 then 2 * (3 * q + 1) - 1 else 2 * (3 * q + 1)) = 6 * q + 1
      split_ifs <;> omega
    have h := hp_g (3 * q + 1)
    rw [hg_eq] at h
    exact h
  have hp4 : ∀ q, p (6 * q + 4) := by
    intro q
    have hg_eq : g (3 * q + 2) = 6 * q + 4 := by
      show (if (3 * q + 2) % 3 = 1 then 2 * (3 * q + 2) - 1 else 2 * (3 * q + 2)) = 6 * q + 4
      split_ifs <;> omega
    have h := hp_g (3 * q + 2)
    rw [hg_eq] at h
    exact h
  have hnp2 : ∀ q, ¬ p (6 * q + 2) := by
    intro q
    show ¬ (1 < Nat.gcd (6 * q + 2 + 2) ((6 * q + 2 + 2) % 3))
    have hm3 : (6 * q + 2 + 2) % 3 = 1 := by omega
    rw [hm3]; simp
  have hnp3 : ∀ q, ¬ p (6 * q + 3) := by
    intro q
    show ¬ (1 < Nat.gcd (6 * q + 3 + 2) ((6 * q + 3 + 2) % 3))
    have hm3 : (6 * q + 3 + 2) % 3 = 2 := by omega
    have hm2 : (6 * q + 3 + 2) % 2 = 1 := by omega
    have hgcd : Nat.gcd (6 * q + 3 + 2) 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hm2] <;> simp
    rw [hm3, hgcd]
    norm_num
  have hnp5 : ∀ q, ¬ p (6 * q + 5) := by
    intro q
    show ¬ (1 < Nat.gcd (6 * q + 5 + 2) ((6 * q + 5 + 2) % 3))
    have hm3 : (6 * q + 5 + 2) % 3 = 1 := by omega
    rw [hm3]; simp
  have cs : ∀ m, Nat.count p (m + 1) = Nat.count p m + (if p m then 1 else 0) := by
    intro m
    rw [Nat.count_succ]
  have hcount6 : ∀ q, Nat.count p (6 * q) = 3 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : 6 * (q + 1) = 6 * q + 6 := by ring
      rw [e, show 6 * q + 6 = (6 * q + 5) + 1 by ring, cs, if_neg (hnp5 q), add_zero,
        show 6 * q + 5 = (6 * q + 4) + 1 by ring, cs, if_pos (hp4 q),
        show 6 * q + 4 = (6 * q + 3) + 1 by ring, cs, if_neg (hnp3 q), add_zero,
        show 6 * q + 3 = (6 * q + 2) + 1 by ring, cs, if_neg (hnp2 q), add_zero,
        show 6 * q + 2 = (6 * q + 1) + 1 by ring, cs, if_pos (hp1 q),
        show 6 * q + 1 = (6 * q) + 1 by ring, cs, if_pos (hp0 q), ih]
      omega
  have hcount : ∀ n, Nat.count p (g n) = n := by
    intro n
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr
    · have hg_eq : g n = 6 * (n / 3) := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 6 * (n / 3)
        split_ifs <;> omega
      rw [hg_eq, hcount6]; omega
    · have hg_eq : g n = 6 * (n / 3) + 1 := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 6 * (n / 3) + 1
        split_ifs <;> omega
      rw [hg_eq, show 6 * (n / 3) + 1 = (6 * (n / 3)) + 1 by ring, cs, if_pos (hp0 (n / 3)), hcount6]
      omega
    · have hg_eq : g n = 6 * (n / 3) + 4 := by
        show (if n % 3 = 1 then 2 * n - 1 else 2 * n) = 6 * (n / 3) + 4
        split_ifs <;> omega
      rw [hg_eq,
        show 6 * (n / 3) + 4 = (6 * (n / 3) + 3) + 1 by ring, cs, if_neg (hnp3 (n / 3)), add_zero,
        show 6 * (n / 3) + 3 = (6 * (n / 3) + 2) + 1 by ring, cs, if_neg (hnp2 (n / 3)), add_zero,
        show 6 * (n / 3) + 2 = (6 * (n / 3) + 1) + 1 by ring, cs, if_pos (hp1 (n / 3)),
        show 6 * (n / 3) + 1 = (6 * (n / 3)) + 1 by ring, cs, if_pos (hp0 (n / 3)), hcount6]
      omega
  have hlt : ∀ a, a < g (a + 1) := by
    intro a
    show a < (if (a + 1) % 3 = 1 then 2 * (a + 1) - 1 else 2 * (a + 1))
    split_ifs <;> omega
  have h_inf : ({x | p x} : Set ℕ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    exact ⟨g (a + 1), hp_g (a + 1), hlt a⟩
  have h_nth : ∀ n, Nat.nth p n = g n := by
    intro n
    have key : Nat.nth p (Nat.count p (g n)) = g n := by
      first
        | exact Nat.nth_count_of_infinite h_inf (hp_g n)
        | exact Nat.nth_count_of_infinite (hp_g n) h_inf
        | exact Nat.nth_count h_inf (hp_g n)
        | exact Nat.nth_count (hp_g n) h_inf
        | exact Nat.nth_count (hp_g n)
        | exact Nat.nth_eq_of_count_eq_of_infinite h_inf (hp_g n) (hcount n)
        | exact Nat.nth_eq_of_count_eq_of_infinite (hp_g n) (hcount n) h_inf
        | exact Nat.nth_eq_of_count_eq h_inf (hp_g n) (hcount n)
        | exact Nat.nth_eq_of_count_eq (hp_g n) (hcount n)
    rw [hcount n] at key
    exact key
  have h_rec : ∀ n, (g n : ℤ) =
      SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn4 : n < 4
      · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
        · have hr : SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0 := by
            simpa using SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
              (show (0 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
          rw [hr]
          norm_num [hgdef]
        · have hr : SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 1 := by
            simpa using SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
              (show (1 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
          rw [hr]
          norm_num [hgdef]
        · have hr : SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 4 := by
            simpa using SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
              (show (2 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
          rw [hr]
          norm_num [hgdef]
        · have hr : SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 6 := by
            simpa using SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
              (show (3 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
          rw [hr]
          norm_num [hgdef]
      · have hn4' : 4 ≤ n := by omega
        have e1 : n - 1 < n := by omega
        have e3 : n - 3 < n := by omega
        have e4 : n - 4 < n := by omega
        have hstep :
            SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
                (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
              SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
                  (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
                SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
                  (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
                SequenceMachineLib.rec ([0, 1, 4, 6] : List ℤ)
                  (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := by
          simpa [e1, e3, e4] using
            SequenceMachineLib.rec_of_le ([0, 1, 4, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
              (show ([0, 1, 4, 6] : List ℤ).length ≤ n from hn4')
        rw [hstep, ← IH (n - 1) (by omega), ← IH (n - 3) (by omega), ← IH (n - 4) (by omega)]
        have hnat : g n + g (n - 4) = g (n - 1) + g (n - 3) := by
          simp only [hgdef]
          split_ifs <;> omega
        have hInt : (g n : ℤ) + (g (n - 4) : ℤ) = (g (n - 1) : ℤ) + (g (n - 3) : ℤ) := by
          exact_mod_cast hnat
        linarith
  show ∀ n, (P4828891604491986243.a n : ℤ) = A047234 (n + 1)
  intro n
  have hL : P4828891604491986243.a n = g n := by
    simp only [P4828891604491986243.a, P4828891604491986243.f1, P4828891604491986243.f2,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    show Nat.nth p n = g n
    exact h_nth n
  have hR : A047234 (n + 1) = (g n : ℤ) := by
    simpa only [A047234, A047234.P14533108991925136628.a, Nat.add_sub_cancel]
      using (h_rec n).symm
  rw [hL]
  exact hR.symm
