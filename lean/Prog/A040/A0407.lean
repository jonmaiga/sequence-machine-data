import SequenceMachineLib.Basic
import Seq.B000.C008

/-!
# A040702: Continued fraction for sqrt(730).

The programs for A040702, the canonical program `A040702.P8476168801545196745` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040702 has offset 0).

The definition of A040702 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040702.anchor (n : ℕ) : (A040702 n : ℝ) = if n = 0 then (GenContFract.of (√730 : ℝ)).h else ((GenContFract.of (√730 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040702`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040702.P8476168801545196745

`ogf((27+27x)/(1-x))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040702

/-- `ogf((27+27x)/(1-x))` -/
def P8476168801545196745.Spec : Prop :=
  ∀ n, P8476168801545196745.a n = A040702 n

theorem P8476168801545196745.correct : P8476168801545196745.Spec := by
  intro n
  simp only [A040702]

end A040702

/-!
# A040707: Continued fraction for sqrt(735).

The programs for A040707, the canonical program `A040707.P9787896029975799978` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040707 has offset 0).

The definition of A040707 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040707.anchor (n : ℕ) : (A040707 n : ℝ) = if n = 0 then (GenContFract.of (√735 : ℝ)).h else ((GenContFract.of (√735 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040707`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040707.P9787896029975799978

`a(n-2)` with `a(0)=27, a(1)=9, a(2)=54`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040707

/-- `a(n-2)` -/
def P9787896029975799978.Spec : Prop :=
  ∀ n, (P9787896029975799978.a n : ℤ) = A040707 n

theorem P9787896029975799978.correct : P9787896029975799978.Spec := by
  intro n
  simp only [A040707]

end A040707

/-!
# A040726: Continued fraction for sqrt(754).

The programs for A040726, the canonical program `A040726.P599056237116543134` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040726 has offset 0).

The definition of A040726 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040726.anchor (n : ℕ) : (A040726 n : ℝ) = if n = 0 then (GenContFract.of (√754 : ℝ)).h else ((GenContFract.of (√754 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040726`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040726.P599056237116543134

`a(n-9)` with `a(0)=27, a(1)=2, a(2)=5, a(3)=1, a(4)=1, a(5)=1, a(6)=1, a(7)=5, a(8)=2, a(9)=54`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040726

/-- `a(n-9)` -/
def P599056237116543134.Spec : Prop :=
  ∀ n, (P599056237116543134.a n : ℤ) = A040726 n

theorem P599056237116543134.correct : P599056237116543134.Spec := by
  intro n
  simp only [A040726]

end A040726

/-!
# A040733: Continued fraction for sqrt(761).

The programs for A040733, the canonical program `A040733.P3476283301075435350` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040733 has offset 0).

The definition of A040733 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040733.anchor (n : ℕ) : (A040733 n : ℝ) = if n = 0 then (GenContFract.of (√761 : ℝ)).h else ((GenContFract.of (√761 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040733`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040733.P3476283301075435350

`ogf((27+x+x^2+2x^3+2x^4+x^5+x^6+27x^7)/(1-x^7))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040733

/-- `ogf((27+x+x^2+2x^3+2x^4+x^5+x^6+27x^7)/(1-x^7))` -/
def P3476283301075435350.Spec : Prop :=
  ∀ n, P3476283301075435350.a n = A040733 n

theorem P3476283301075435350.correct : P3476283301075435350.Spec := by
  intro n
  simp only [A040733]

end A040733

/-!
# A040756: Continued fraction for sqrt(785).

The programs for A040756, the canonical program `A040756.P9798956702347298540` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040756 has offset 0).

The definition of A040756 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040756.anchor (n : ℕ) : (A040756 n : ℝ) = if n = 0 then (GenContFract.of (√785 : ℝ)).h else ((GenContFract.of (√785 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040756`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040756.P9798956702347298540

`ogf((28+28x)/(1-x))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040756

/-- `ogf((28+28x)/(1-x))` -/
def P9798956702347298540.Spec : Prop :=
  ∀ n, P9798956702347298540.a n = A040756 n

theorem P9798956702347298540.correct : P9798956702347298540.Spec := by
  intro n
  simp only [A040756]

end A040756

/-!
# A040766: Continued fraction for sqrt(795).

The programs for A040766, the canonical program `A040766.P6164536257403532282` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040766 has offset 0).

The definition of A040766 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040766.anchor (n : ℕ) : (A040766 n : ℝ) = if n = 0 then (GenContFract.of (√795 : ℝ)).h else ((GenContFract.of (√795 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040766`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040766.P6164536257403532282

`a(n-4)` with `a(0)=28, a(1)=5, a(2)=9, a(3)=5, a(4)=56`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040766

/-- `a(n-4)` -/
def P6164536257403532282.Spec : Prop :=
  ∀ n, (P6164536257403532282.a n : ℤ) = A040766 n

theorem P6164536257403532282.correct : P6164536257403532282.Spec := by
  intro n
  simp only [A040766]

end A040766

/-!
# A040768: Continued fraction for sqrt(797).

The programs for A040768, the canonical program `A040768.P16433854780117093533` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040768 has offset 0).

The definition of A040768 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040768.anchor (n : ℕ) : (A040768 n : ℝ) = if n = 0 then (GenContFract.of (√797 : ℝ)).h else ((GenContFract.of (√797 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040768`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040768.P16433854780117093533

`ogf((28+4x+3x^2+13x^3+x^4+4x^5+4x^6+x^7+13x^8+3x^9+4x^10+28x^11)/(1-x^11))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040768

/-- `ogf((28+4x+3x^2+13x^3+x^4+4x^5+4x^6+x^7+13x^8+3x^9+4x^10+28x^11)/(1-x^11))` -/
def P16433854780117093533.Spec : Prop :=
  ∀ n, P16433854780117093533.a n = A040768 n

theorem P16433854780117093533.correct : P16433854780117093533.Spec := by
  intro n
  simp only [A040768]

end A040768

/-!
# A040769: Continued fraction for sqrt(798).

The programs for A040769, the canonical program `A040769.P1551329016444785163` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040769 has offset 0).

The definition of A040769 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040769.anchor (n : ℕ) : (A040769 n : ℝ) = if n = 0 then (GenContFract.of (√798 : ℝ)).h else ((GenContFract.of (√798 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040769`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040769.P1551329016444785163

`a(n-2)` with `a(0)=28, a(1)=4, a(2)=56`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040769

/-- `a(n-2)` -/
def P1551329016444785163.Spec : Prop :=
  ∀ n, (P1551329016444785163.a n : ℤ) = A040769 n

theorem P1551329016444785163.correct : P1551329016444785163.Spec := by
  intro n
  simp only [A040769]

end A040769

/-!
# A040783: Continued fraction for sqrt(812).

The programs for A040783, the canonical program `A040783.P11089680977228908855` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040783 has offset 0).

The definition of A040783 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040783.anchor (n : ℕ) : (A040783 n : ℝ) = if n = 0 then (GenContFract.of (√812 : ℝ)).h else ((GenContFract.of (√812 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040783`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040783.P11089680977228908855

`a(n-2)` with `a(0)=28, a(1)=2, a(2)=56`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040783

/-- `a(n-2)` -/
def P11089680977228908855.Spec : Prop :=
  ∀ n, (P11089680977228908855.a n : ℤ) = A040783 n

theorem P11089680977228908855.correct : P11089680977228908855.Spec := by
  intro n
  simp only [A040783]

end A040783

/-!
# A040799: Continued fraction for sqrt(828).

The programs for A040799, the canonical program `A040799.P4848548327283226473` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040799 has offset 0).

The definition of A040799 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040799.anchor (n : ℕ) : (A040799 n : ℝ) = if n = 0 then (GenContFract.of (√828 : ℝ)).h else ((GenContFract.of (√828 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040799`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040799.P4848548327283226473

`a(n-6)` with `a(0)=28, a(1)=1, a(2)=3, a(3)=2, a(4)=3, a(5)=1, a(6)=56`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040799

/-- `a(n-6)` -/
def P4848548327283226473.Spec : Prop :=
  ∀ n, (P4848548327283226473.a n : ℤ) = A040799 n

theorem P4848548327283226473.correct : P4848548327283226473.Spec := by
  intro n
  simp only [A040799]

end A040799

