import SequenceMachineLib.Basic
import Seq.B000.C008

/-!
# A040306: Continued fraction for sqrt(325).

The programs for A040306, the canonical program `A040306.P14326971931633997586` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040306 has offset 0).

The definition of A040306 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040306.anchor (n : ℕ) : (A040306 n : ℝ) = if n = 0 then (GenContFract.of (√325 : ℝ)).h else ((GenContFract.of (√325 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040306`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040306.P14326971931633997586

`ogf((18+18x)/(1-x))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040306

/-- `ogf((18+18x)/(1-x))` -/
def P14326971931633997586.Spec : Prop :=
  ∀ n, P14326971931633997586.a n = A040306 n

theorem P14326971931633997586.correct : P14326971931633997586.Spec := by
  intro n
  simp only [A040306]

end A040306

/-!
# A040308: Continued fraction for sqrt(327).

The programs for A040308, the canonical program `A040308.P7459999029361507840` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040308 has offset 0).

The definition of A040308 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040308.anchor (n : ℕ) : (A040308 n : ℝ) = if n = 0 then (GenContFract.of (√327 : ℝ)).h else ((GenContFract.of (√327 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040308`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040308.P7459999029361507840

`a(n-2)` with `a(0)=18, a(1)=12, a(2)=36`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040308

/-- `a(n-2)` -/
def P7459999029361507840.Spec : Prop :=
  ∀ n, (P7459999029361507840.a n : ℤ) = A040308 n

theorem P7459999029361507840.correct : P7459999029361507840.Spec := by
  intro n
  simp only [A040308]

end A040308

/-!
# A040317: Continued fraction for sqrt(336).

The programs for A040317, the canonical program `A040317.P12919923740715466486` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040317 has offset 0).

The definition of A040317 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040317.anchor (n : ℕ) : (A040317 n : ℝ) = if n = 0 then (GenContFract.of (√336 : ℝ)).h else ((GenContFract.of (√336 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040317`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040317.P12919923740715466486

`a(n-2)` with `a(0)=18, a(1)=3, a(2)=36`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040317

/-- `a(n-2)` -/
def P12919923740715466486.Spec : Prop :=
  ∀ n, (P12919923740715466486.a n : ℤ) = A040317 n

theorem P12919923740715466486.correct : P12919923740715466486.Spec := by
  intro n
  simp only [A040317]

end A040317

/-!
# A040341: Continued fraction for sqrt(360).

The programs for A040341, the canonical program `A040341.P204286412123160672` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040341 has offset 0).

The definition of A040341 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040341.anchor (n : ℕ) : (A040341 n : ℝ) = if n = 0 then (GenContFract.of (√360 : ℝ)).h else ((GenContFract.of (√360 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040341`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040341.P204286412123160672

`a(n-2)` with `a(0)=18, a(1)=1, a(2)=36`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040341

/-- `a(n-2)` -/
def P204286412123160672.Spec : Prop :=
  ∀ n, (P204286412123160672.a n : ℤ) = A040341 n

theorem P204286412123160672.correct : P204286412123160672.Spec := by
  intro n
  simp only [A040341]

end A040341

/-!
# A040342: Continued fraction for sqrt(362).

The programs for A040342, the canonical program `A040342.P13321225114372012088` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040342 has offset 0).

The definition of A040342 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040342.anchor (n : ℕ) : (A040342 n : ℝ) = if n = 0 then (GenContFract.of (√362 : ℝ)).h else ((GenContFract.of (√362 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040342`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040342.P13321225114372012088

`ogf((19+19x)/(1-x))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040342

/-- `ogf((19+19x)/(1-x))` -/
def P13321225114372012088.Spec : Prop :=
  ∀ n, P13321225114372012088.a n = A040342 n

theorem P13321225114372012088.correct : P13321225114372012088.Spec := by
  intro n
  simp only [A040342]

end A040342

/-!
# A040351: Continued fraction for sqrt(371).

The programs for A040351, the canonical program `A040351.P5914724553776994039` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040351 has offset 0).

The definition of A040351 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040351.anchor (n : ℕ) : (A040351 n : ℝ) = if n = 0 then (GenContFract.of (√371 : ℝ)).h else ((GenContFract.of (√371 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040351`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040351.P5914724553776994039

`a(n-6)` with `a(0)=19, a(1)=3, a(2)=1, a(3)=4, a(4)=1, a(5)=3, a(6)=38`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040351

/-- `a(n-6)` -/
def P5914724553776994039.Spec : Prop :=
  ∀ n, (P5914724553776994039.a n : ℤ) = A040351 n

theorem P5914724553776994039.correct : P5914724553776994039.Spec := by
  intro n
  simp only [A040351]

end A040351

/-!
# A040380: Continued fraction for sqrt(401).

The programs for A040380, the canonical program `A040380.P9055577335964762850` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040380 has offset 0).

The definition of A040380 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040380.anchor (n : ℕ) : (A040380 n : ℝ) = if n = 0 then (GenContFract.of (√401 : ℝ)).h else ((GenContFract.of (√401 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040380`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040380.P9055577335964762850

`ogf((20+20x)/(1-x))`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040380

/-- `ogf((20+20x)/(1-x))` -/
def P9055577335964762850.Spec : Prop :=
  ∀ n, P9055577335964762850.a n = A040380 n

theorem P9055577335964762850.correct : P9055577335964762850.Spec := by
  intro n
  simp only [A040380]

end A040380

/-!
# A040381: Continued fraction for sqrt(402).

The programs for A040381, the canonical program `A040381.P1841401139086004428` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040381 has offset 0).

The definition of A040381 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040381.anchor (n : ℕ) : (A040381 n : ℝ) = if n = 0 then (GenContFract.of (√402 : ℝ)).h else ((GenContFract.of (√402 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040381`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040381.P1841401139086004428

`a(n-2)` with `a(0)=20, a(1)=20, a(2)=40`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040381

/-- `a(n-2)` -/
def P1841401139086004428.Spec : Prop :=
  ∀ n, (P1841401139086004428.a n : ℤ) = A040381 n

theorem P1841401139086004428.correct : P1841401139086004428.Spec := by
  intro n
  simp only [A040381]

end A040381

/-!
# A040387: Continued fraction for sqrt(408).

The programs for A040387, the canonical program `A040387.P17366250078760701348` is in `Seq.B000.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A040387 has offset 0).

The definition of A040387 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A040387.anchor (n : ℕ) : (A040387 n : ℝ) = if n = 0 then (GenContFract.of (√408 : ℝ)).h else ((GenContFract.of (√408 : ℝ)).partDens.get? (n - 1)).getD 0` in `Proof.A040.A040387`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A040387.P17366250078760701348

`a(n-2)` with `a(0)=20, a(1)=5, a(2)=40`

The canonical program, it is in `Seq.B000.C008`.
-/

namespace A040387

/-- `a(n-2)` -/
def P17366250078760701348.Spec : Prop :=
  ∀ n, (P17366250078760701348.a n : ℤ) = A040387 n

theorem P17366250078760701348.correct : P17366250078760701348.Spec := by
  intro n
  simp only [A040387]

end A040387

