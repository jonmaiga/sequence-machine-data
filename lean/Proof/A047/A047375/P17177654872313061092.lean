import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A004772(A092200(n))+n` -/
theorem A047375.P17177654872313061092.correct : A047375.P17177654872313061092.Spec := by
  intro n
  have gd1 : ([1, -1, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd2 : ([1, -1, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have gd3 : ([1, -1, 0, -1, 1] : List ℤ).getD 3 0 = -1 := by decide
  have gd4 : ([1, -1, 0, -1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have gn0 : ([1, 2] : List ℤ).getD 0 0 = 1 := by decide
  have gn1 : ([1, 2] : List ℤ).getD 1 0 = 2 := by decide
  have gn2 : ([1, 2] : List ℤ).getD 2 0 = 0 := by decide
  have gn3 : ([1, 2] : List ℤ).getD 3 0 = 0 := by decide
  have hOg0 : SequenceMachineLib.ogf [1, 2] [1, -1, 0, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    exact gn0
  have hOg1 : SequenceMachineLib.ogf [1, 2] [1, -1, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gn1, gd1, hOg0]
  have hOg2 : SequenceMachineLib.ogf [1, 2] [1, -1, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gn2, gd1, gd2, hOg0, hOg1]
  have hOg3 : SequenceMachineLib.ogf [1, 2] [1, -1, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gn3, gd1, gd2, gd3, hOg0, hOg1, hOg2]
  have hA0 : A092200 0 = 1 := by
    simp only [A092200, A092200.P10169269576706140299.a, SequenceMachineLib.memo_apply]
    exact hOg0
  have hA1 : A092200 1 = 3 := by
    simp only [A092200, A092200.P10169269576706140299.a, SequenceMachineLib.memo_apply]
    exact hOg1
  have hA2 : A092200 2 = 3 := by
    simp only [A092200, A092200.P10169269576706140299.a, SequenceMachineLib.memo_apply]
    exact hOg2
  have hA3 : A092200 3 = 4 := by
    simp only [A092200, A092200.P10169269576706140299.a, SequenceMachineLib.memo_apply]
    exact hOg3
  have harec : ∀ k, 4 ≤ k → A092200 k = A092200 (k - 1) + A092200 (k - 3) - A092200 (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.ogf_eq_lags [1, 2] [1, -1, 0, -1, 1] k
      (by show 2 ≤ k; omega) (by show 5 ≤ k + 1; omega)
    simp only [A092200, A092200.P10169269576706140299.a, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, gd1, gd2, gd3, gd4] at h
    linarith [h]
  have hbrec : ∀ k, 3 ≤ k →
      A004772.P16278329364499378186.a k = 4 + A004772.P16278329364499378186.a (k - 3) := by
    intro k hk
    simp only [A004772.P16278329364499378186.a]
    rw [SequenceMachineLib.rec_of_le [0, 2, 3] _ hk]
    simp [show k - 3 < k by omega]
  have hcrec : ∀ k, 4 ≤ k → A047375.P15012479228159849092.a k =
      A047375.P15012479228159849092.a (k - 1) + A047375.P15012479228159849092.a (k - 3) -
      A047375.P15012479228159849092.a (k - 4) := by
    intro k hk
    simp only [A047375.P15012479228159849092.a]
    rw [SequenceMachineLib.rec_of_le [0, 4, 5, 7] _ hk]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hb0 : A004772.P16278329364499378186.a 0 = 0 := by
    norm_num [A004772.P16278329364499378186.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A004772.P16278329364499378186.a 1 = 2 := by
    norm_num [A004772.P16278329364499378186.a, SequenceMachineLib.rec_of_lt]
  have hb2 : A004772.P16278329364499378186.a 2 = 3 := by
    norm_num [A004772.P16278329364499378186.a, SequenceMachineLib.rec_of_lt]
  have hb3 : A004772.P16278329364499378186.a 3 = 4 := by
    norm_num [hbrec 3 (by norm_num), hb0]
  have hc0 : A047375.P15012479228159849092.a 0 = 0 := by
    norm_num [A047375.P15012479228159849092.a, SequenceMachineLib.rec_of_lt]
  have hc1 : A047375.P15012479228159849092.a 1 = 4 := by
    norm_num [A047375.P15012479228159849092.a, SequenceMachineLib.rec_of_lt]
  have hc2 : A047375.P15012479228159849092.a 2 = 5 := by
    norm_num [A047375.P15012479228159849092.a, SequenceMachineLib.rec_of_lt]
  have hc3 : A047375.P15012479228159849092.a 3 = 7 := by
    norm_num [A047375.P15012479228159849092.a, SequenceMachineLib.rec_of_lt]
  have hAprop : ∀ k, 1 ≤ A092200 k ∧ A092200 k % 3 = (if k % 3 = 0 then 1 else 0) ∧
      (0 < k → A092200 (k - 1) ≤ A092200 k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [hA0, hA1, hA2, hA3]
      · have hk4 : 4 ≤ k := by omega
        have p1 := ih (k - 1) (by omega)
        have p3 := ih (k - 3) (by omega)
        have p4 := ih (k - 4) (by omega)
        have hmono3 : A092200 (k - 4) ≤ A092200 (k - 3) := by
          have h := p3.2.2 (by omega)
          rwa [show k - 3 - 1 = k - 4 by omega] at h
        have hAk := harec k hk4
        refine ⟨by linarith [p1.1, hmono3, hAk], ?_, ?_⟩
        · have h13 := p1.2.1
          have h33 := p3.2.1
          have h43 := p4.2.1
          have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hr with hr | hr | hr
          · have e1 : (k - 1) % 3 = 2 := by omega
            have e3 : (k - 3) % 3 = 0 := by omega
            have e4 : (k - 4) % 3 = 2 := by omega
            simp [e1] at h13
            simp [e3] at h33
            simp [e4] at h43
            rw [if_pos hr]
            omega
          · have e1 : (k - 1) % 3 = 0 := by omega
            have e3 : (k - 3) % 3 = 1 := by omega
            have e4 : (k - 4) % 3 = 0 := by omega
            simp [e1] at h13
            simp [e3] at h33
            simp [e4] at h43
            rw [if_neg (by omega : ¬ k % 3 = 0)]
            omega
          · have e1 : (k - 1) % 3 = 1 := by omega
            have e3 : (k - 3) % 3 = 2 := by omega
            have e4 : (k - 4) % 3 = 1 := by omega
            simp [e1] at h13
            simp [e3] at h33
            simp [e4] at h43
            rw [if_neg (by omega : ¬ k % 3 = 0)]
            omega
        · intro _
          linarith [hAk, hmono3]
  have hbform : ∀ q r, r < 3 →
      A004772.P16278329364499378186.a (3 * q + r) = 4 * q + A004772.P16278329364499378186.a r := by
    intro q
    induction q with
    | zero =>
      intro r _
      simp
    | succ q ih =>
      intro r hr
      have h := hbrec (3 * q + r + 3) (by omega)
      rw [show 3 * q + r + 3 - 3 = 3 * q + r by omega, ih r hr] at h
      have hidx : 3 * (q + 1) + r = 3 * q + r + 3 := by ring
      rw [hidx]
      omega
  have hbadd : ∀ x y z : ℕ, x % 3 = z % 3 → z ≤ x + y →
      (A004772.P16278329364499378186.a (x + y - z) : ℤ) =
      (A004772.P16278329364499378186.a x : ℤ) + (A004772.P16278329364499378186.a y : ℤ) -
      (A004772.P16278329364499378186.a z : ℤ) := by
    intro x y z hmod hz
    have hx3 := hbform (x / 3) (x % 3) (Nat.mod_lt x (by decide))
    have hy3 := hbform (y / 3) (y % 3) (Nat.mod_lt y (by decide))
    have hz3 := hbform (z / 3) (z % 3) (Nat.mod_lt z (by decide))
    rw [Nat.div_add_mod] at hx3 hy3 hz3
    rw [← hmod] at hz3
    have hidx : x + y - z = 3 * ((x / 3) + (y / 3) - (z / 3)) + y % 3 := by omega
    have hdivle : z / 3 ≤ x / 3 + y / 3 := by omega
    rw [hidx, hbform ((x / 3) + (y / 3) - (z / 3)) (y % 3) (Nat.mod_lt y (by decide)), hx3, hy3, hz3]
    push_cast [Nat.cast_sub hdivle]
    ring
  have h7721 : A004772 1 = 0 := by simp [A004772, hb0]
  have h7723 : A004772 3 = 3 := by simp [A004772, hb2]
  have h7724 : A004772 4 = 4 := by simp [A004772, hb3]
  have key : ∀ k, A004772 (A092200 k).toNat + (k : ℤ) =
      A047375.P15012479228159849092.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;>
          norm_num [hA0, hA1, hA2, hA3, h7721, h7723, h7724, hc0, hc1, hc2, hc3]
      · have hk4 : 4 ≤ k := by omega
        have p1 := hAprop (k - 1)
        have p3 := hAprop (k - 3)
        have p4 := hAprop (k - 4)
        have pk := hAprop k
        have pos1 : 1 ≤ A092200 (k - 1) := p1.1
        have pos3 : 1 ≤ A092200 (k - 3) := p3.1
        have pos4 : 1 ≤ A092200 (k - 4) := p4.1
        have posk : 1 ≤ A092200 k := pk.1
        have hmkcast : ((A092200 k).toNat : ℤ) = A092200 k := by omega
        have hm1cast : ((A092200 (k - 1)).toNat : ℤ) = A092200 (k - 1) := by omega
        have hm3cast : ((A092200 (k - 3)).toNat : ℤ) = A092200 (k - 3) := by omega
        have hm4cast : ((A092200 (k - 4)).toNat : ℤ) = A092200 (k - 4) := by omega
        have hAk := harec k hk4
        have hAmod13 : A092200 (k - 1) % 3 = A092200 (k - 4) % 3 := by
          have e1 := p1.2.1
          have e4 := p4.2.1
          have hidxmod : (k - 1) % 3 = (k - 4) % 3 := by omega
          rw [e1, e4, hidxmod]
        have hmodm : (A092200 (k - 1)).toNat % 3 = (A092200 (k - 4)).toNat % 3 := by omega
        have hxmod : ((A092200 (k - 1)).toNat - 1) % 3 = ((A092200 (k - 4)).toNat - 1) % 3 := by omega
        have hidx : (A092200 k).toNat - 1 =
            ((A092200 (k - 1)).toNat - 1) + ((A092200 (k - 3)).toNat - 1) -
            ((A092200 (k - 4)).toNat - 1) := by omega
        have hzle : (A092200 (k - 4)).toNat - 1 ≤
            ((A092200 (k - 1)).toNat - 1) + ((A092200 (k - 3)).toNat - 1) := by omega
        have hBkey := hbadd ((A092200 (k - 1)).toNat - 1) ((A092200 (k - 3)).toNat - 1)
          ((A092200 (k - 4)).toNat - 1) hxmod hzle
        rw [← hidx] at hBkey
        have e1 := ih (k - 1) (by omega)
        have e3 := ih (k - 3) (by omega)
        have e4 := ih (k - 4) (by omega)
        have hck := hcrec k hk4
        have ccast1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
        have ccast3 : (((k - 3 : ℕ)) : ℤ) = (k : ℤ) - 3 := by omega
        have ccast4 : (((k - 4 : ℕ)) : ℤ) = (k : ℤ) - 4 := by omega
        simp only [A004772] at e1 e3 e4 ⊢
        linarith [e1, e3, e4, hBkey, hck, ccast1, ccast3, ccast4]
  have hkmain := key n
  simp only [P17177654872313061092.a, SequenceMachineLib.memo_apply, A047375, Nat.add_sub_cancel]
  exact hkmain
