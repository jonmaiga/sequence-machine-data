import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A365400: a(n) = 64 + A000720(n) - A365339(n).

The programs for A365400, there is no canonical definition to state claims against.
-/

/-! ## A365400.P7228112164380146027

`64+A000720(n+1)-A365339(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365400.P7228112164380146027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 + A000720 (n + 1) - A365339 (n + 1)

end

end A365400.P7228112164380146027

/-! ## A365400.P18305880475324689529

`A365397(n+1)+A365398(n+1)-A365339(n+1)`
-/

namespace A365400.P18305880475324689529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365397 (n + 1) + (A365398 (n + 1) - A365339 (n + 1))

end

end A365400.P18305880475324689529

/-! ## A365400.P16675177143251493767

`63-A287170(A004148(n))`
-/

namespace A365400.P16675177143251493767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  63 - A287170 (A004148 n).toNat

end

end A365400.P16675177143251493767

/-! ## A365400.P7279144974077410468

`A365397(A153669(2*n+1)%A391575(n+1))`
-/

namespace A365400.P7279144974077410468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365397 (Int.tmod (A153669 (2 * n + 1)) (A391575 (n + 1))).toNat

end

end A365400.P7279144974077410468

/-! ## A365400.P10443096238349247412

`64-A374209(A322924(n))`
-/

namespace A365400.P10443096238349247412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 - A374209 (A322924 n).toNat

end

end A365400.P10443096238349247412

/-!
# A365401: The number of divisors of the largest unitary divisor of n that is a square.

The programs for A365401, the canonical program `A365401.P6488308132055047037` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365401 has offset 1).

The definition of A365401 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A365402, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365401.P10173890974625854470

`A000005(A350388(n+1))`
-/

namespace A365401.P10173890974625854470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A350388 (n + 1)).toNat

end

end A365401.P10173890974625854470

namespace A365401

/-- `A000005(A350388(n+1))` -/
def P10173890974625854470.Spec : Prop :=
  ∀ n, P10173890974625854470.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P6488308132055047037

`A000005(n+1)/A365402(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A365401

/-- `A000005(n+1)/A365402(n+1)` -/
def P6488308132055047037.Spec : Prop :=
  ∀ n, P6488308132055047037.a n = (A365401 (n + 1) : ℚ)

end A365401

/-! ## A365401.P8465017085702552190

`∏{e}[1+n, gcd(#+1, #%2)]`
-/

namespace A365401.P8465017085702552190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.gcd (Nat.factorization (f1 n) p + 1) (Nat.factorization (f1 n) p % 2)

end

end A365401.P8465017085702552190

namespace A365401

/-- `∏{e}[1+n, gcd(#+1, #%2)]` -/
def P8465017085702552190.Spec : Prop :=
  ∀ n, (P8465017085702552190.a n : ℤ) = A365401 (n + 1)

end A365401

/-! ## A365401.P3434785087285823714

`∏{e}[A350388(n+1), #+1]`
-/

namespace A365401.P3434785087285823714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350388 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365401.P3434785087285823714

namespace A365401

/-- `∏{e}[A350388(n+1), #+1]` -/
def P3434785087285823714.Spec : Prop :=
  ∀ n, (P3434785087285823714.a n : ℤ) = A365401 (n + 1)

end A365401

/-! ## A365401.P7986237735741315639

`∏{e}[n+1, #+1]/A365402(n+1)`
-/

namespace A365401.P7986237735741315639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / (A365402 (n + 1) : ℚ)

end

end A365401.P7986237735741315639

namespace A365401

/-- `∏{e}[n+1, #+1]/A365402(n+1)` -/
def P7986237735741315639.Spec : Prop :=
  ∀ n, P7986237735741315639.a n = (A365401 (n + 1) : ℚ)

end A365401

/-! ## A365401.P17847157034623914200

`A048691(A071974(1+n))`
-/

namespace A365401.P17847157034623914200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048691 (A071974 (1 + n)).toNat

end

end A365401.P17847157034623914200

namespace A365401

/-- `A048691(A071974(1+n))` -/
def P17847157034623914200.Spec : Prop :=
  ∀ n, P17847157034623914200.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P184199704306003658

`A320111(2*A350388(n+1))`
-/

namespace A365401.P184199704306003658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A350388 (n + 1)).toNat

end

end A365401.P184199704306003658

namespace A365401

/-- `A320111(2*A350388(n+1))` -/
def P184199704306003658.Spec : Prop :=
  ∀ n, P184199704306003658.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P13255631349853115123

`A357669(n+1)/A368169(n+1)`
-/

namespace A365401.P13255631349853115123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357669 (n + 1) : ℚ) / (A368169 (n + 1) : ℚ)

end

end A365401.P13255631349853115123

namespace A365401

/-- `A357669(n+1)/A368169(n+1)` -/
def P13255631349853115123.Spec : Prop :=
  ∀ n, P13255631349853115123.a n = (A365401 (n + 1) : ℚ)

end A365401

/-! ## A365401.P17662885901987529752

`A365331(n+1)/A370079(n+1)`
-/

namespace A365401.P17662885901987529752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365331 (n + 1) : ℚ) / (A370079 (n + 1) : ℚ)

end

end A365401.P17662885901987529752

namespace A365401

/-- `A365331(n+1)/A370079(n+1)` -/
def P17662885901987529752.Spec : Prop :=
  ∀ n, P17662885901987529752.a n = (A365401 (n + 1) : ℚ)

end A365401

/-! ## A365401.P11770188514984461746

`A212181(A350388(2*n+1-n))`
-/

namespace A365401.P11770188514984461746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212181 (A350388 (2 * n + 1 - n)).toNat

end

end A365401.P11770188514984461746

namespace A365401

/-- `A212181(A350388(2*n+1-n))` -/
def P11770188514984461746.Spec : Prop :=
  ∀ n, P11770188514984461746.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P455599446066680154

`∑{d}[n+1, A008836(#)*A365348((n+1)/#)]`
-/

namespace A365401.P455599446066680154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A365348 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365401.P455599446066680154

namespace A365401

/-- `∑{d}[n+1, A008836(#)*A365348((n+1)/#)]` -/
def P455599446066680154.Spec : Prop :=
  ∀ n, P455599446066680154.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P15480408696601296983

`∑{d}[n+1, A189022(#)*A369308((n+1)/#)]`
-/

namespace A365401.P15480408696601296983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A189022 d * A369308 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365401.P15480408696601296983

namespace A365401

/-- `∑{d}[n+1, A189022(#)*A369308((n+1)/#)]` -/
def P15480408696601296983.Spec : Prop :=
  ∀ n, P15480408696601296983.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P15688191814590339196

`A000005(n+1)/A000005(A350389(n+1))`
-/

namespace A365401.P15688191814590339196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A000005 (A350389 (n + 1)).toNat : ℚ)

end

end A365401.P15688191814590339196

namespace A365401

/-- `A000005(n+1)/A000005(A350389(n+1))` -/
def P15688191814590339196.Spec : Prop :=
  ∀ n, P15688191814590339196.a n = (A365401 (n + 1) : ℚ)

end A365401

/-! ## A365401.P18272285011680103049

`∏{e}[(n+1)*∏{p}[n+1, #], A327514(#)]`
-/

namespace A365401.P18272285011680103049
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A327514 (Nat.factorization (f1 n) p)

end

end A365401.P18272285011680103049

namespace A365401

/-- `∏{e}[(n+1)*∏{p}[n+1, #], A327514(#)]` -/
def P18272285011680103049.Spec : Prop :=
  ∀ n, P18272285011680103049.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P17040422465882321687

`A046951(A350388(n+1)²)`
-/

namespace A365401.P17040422465882321687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A350388 (n + 1) ^ 2).toNat

end

end A365401.P17040422465882321687

namespace A365401

/-- `A046951(A350388(n+1)²)` -/
def P17040422465882321687.Spec : Prop :=
  ∀ n, P17040422465882321687.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P11409925024714667680

`A367987(A350388(n+1)²)`
-/

namespace A365401.P11409925024714667680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367987 (A350388 (n + 1) ^ 2).toNat

end

end A365401.P11409925024714667680

namespace A365401

/-- `A367987(A350388(n+1)²)` -/
def P11409925024714667680.Spec : Prop :=
  ∀ n, P11409925024714667680.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P13015782671658193207

`A370079(A064549(n+1))`
-/

namespace A365401.P13015782671658193207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370079 (A064549 (n + 1)).toNat

end

end A365401.P13015782671658193207

namespace A365401

/-- `A370079(A064549(n+1))` -/
def P13015782671658193207.Spec : Prop :=
  ∀ n, P13015782671658193207.a n = A365401 (n + 1)

end A365401

/-! ## A365401.P10772417751764081793

`A368470((n+1)*A350390(n+1))`
-/

namespace A365401.P10772417751764081793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368470 ((n + 1 : ℤ) * A350390 (n + 1)).toNat

end

end A365401.P10772417751764081793

namespace A365401

/-- `A368470((n+1)*A350390(n+1))` -/
def P10772417751764081793.Spec : Prop :=
  ∀ n, P10772417751764081793.a n = A365401 (n + 1)

end A365401

/-!
# A365402: The number of divisors of the largest unitary divisor of n that is an exponentially odd number.

The programs for A365402, the canonical program `A365402.P6850757992274722782` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365402 has offset 1).

The definition of A365402 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350389, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365402.P6850757992274722782

`A000005(A350389(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365402

/-- `A000005(A350389(n+1))` -/
def P6850757992274722782.Spec : Prop :=
  ∀ n, P6850757992274722782.a n = A365402 (n + 1)

theorem P6850757992274722782.correct : P6850757992274722782.Spec := by
  intro n
  simp only [A365402, Nat.add_sub_cancel]

end A365402

/-! ## A365402.P6298750132823990525

`A000005(n+1)/A365401(n+1)`
-/

namespace A365402.P6298750132823990525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A365401 (n + 1) : ℚ)

end

end A365402.P6298750132823990525

namespace A365402

/-- `A000005(n+1)/A365401(n+1)` -/
def P6298750132823990525.Spec : Prop :=
  ∀ n, P6298750132823990525.a n = (A365402 (n + 1) : ℚ)

end A365402

/-! ## A365402.P4452067423601054845

`∏{e}[n+1, (#^5)%16+1]`
-/

namespace A365402.P4452067423601054845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p ^ 5 % 16 + 1)

end

end A365402.P4452067423601054845

namespace A365402

/-- `∏{e}[n+1, (#^5)%16+1]` -/
def P4452067423601054845.Spec : Prop :=
  ∀ n, (P4452067423601054845.a n : ℤ) = A365402 (n + 1)

end A365402

/-! ## A365402.P12664070277249495177

`∏{e}[1+n, A327512(#+1)]`
-/

namespace A365402.P12664070277249495177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A327512 (Nat.factorization (f1 n) p + 1)

end

end A365402.P12664070277249495177

namespace A365402

/-- `∏{e}[1+n, A327512(#+1)]` -/
def P12664070277249495177.Spec : Prop :=
  ∀ n, P12664070277249495177.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P8881655115046090174

`∏{e}[A071975(n+1), 2*#]`
-/

namespace A365402.P8881655115046090174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, 2 * Nat.factorization (f1 n).natAbs p

end

end A365402.P8881655115046090174

namespace A365402

/-- `∏{e}[A071975(n+1), 2*#]` -/
def P8881655115046090174.Spec : Prop :=
  ∀ n, (P8881655115046090174.a n : ℤ) = A365402 (n + 1)

end A365402

/-! ## A365402.P15488388602268885602

`∑{d}[A350389(n+1), A054977(#)]`
-/

namespace A365402.P15488388602268885602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A054977 d

end

end A365402.P15488388602268885602

namespace A365402

/-- `∑{d}[A350389(n+1), A054977(#)]` -/
def P15488388602268885602.Spec : Prop :=
  ∀ n, P15488388602268885602.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P12729228454882194048

`A056671(n+1)*A368169(n+1)`
-/

namespace A365402.P12729228454882194048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056671 (n + 1) * A368169 (n + 1)

end

end A365402.P12729228454882194048

namespace A365402

/-- `A056671(n+1)*A368169(n+1)` -/
def P12729228454882194048.Spec : Prop :=
  ∀ n, P12729228454882194048.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P8528432142444941380

`A055076(n+1)*A401088(n+1)`
-/

namespace A365402.P8528432142444941380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055076 (n + 1) * A401088 (n + 1)

end

end A365402.P8528432142444941380

namespace A365402

/-- `A055076(n+1)*A401088(n+1)` -/
def P8528432142444941380.Spec : Prop :=
  ∀ n, P8528432142444941380.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P6289252367380914888

`A286324((n+1)/A350388(n+1))`
-/

namespace A365402.P6289252367380914888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A350388 (n + 1) : ℚ))).toNat

end

end A365402.P6289252367380914888

namespace A365402

/-- `A286324((n+1)/A350388(n+1))` -/
def P6289252367380914888.Spec : Prop :=
  ∀ n, P6289252367380914888.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P7739031585318006950

`A286324(n+1)/A370080(n+1)`
-/

namespace A365402.P7739031585318006950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286324 (n + 1) : ℚ) / (A370080 (n + 1) : ℚ)

end

end A365402.P7739031585318006950

namespace A365402

/-- `A286324(n+1)/A370080(n+1)` -/
def P7739031585318006950.Spec : Prop :=
  ∀ n, P7739031585318006950.a n = (A365402 (n + 1) : ℚ)

end A365402

/-! ## A365402.P4101112770795795421

`A400140(n+1)/A367987(n+1)`
-/

namespace A365402.P4101112770795795421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A400140 (n + 1) : ℚ) / (A367987 (n + 1) : ℚ)

end

end A365402.P4101112770795795421

namespace A365402

/-- `A400140(n+1)/A367987(n+1)` -/
def P4101112770795795421.Spec : Prop :=
  ∀ n, P4101112770795795421.a n = (A365402 (n + 1) : ℚ)

end A365402

/-! ## A365402.P5996889018051800907

`∑{d}[n+1, A008836(#)*A365345((n+1)/#)]`
-/

namespace A365402.P5996889018051800907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A365345 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365402.P5996889018051800907

namespace A365402

/-- `∑{d}[n+1, A008836(#)*A365345((n+1)/#)]` -/
def P5996889018051800907.Spec : Prop :=
  ∀ n, P5996889018051800907.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P1404467597005774340

`A055076(n+1)*A325837(A368167(n+1))`
-/

namespace A365402.P1404467597005774340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055076 (n + 1) * A325837 (A368167 (n + 1)).toNat

end

end A365402.P1404467597005774340

namespace A365402

/-- `A055076(n+1)*A325837(A368167(n+1))` -/
def P1404467597005774340.Spec : Prop :=
  ∀ n, P1404467597005774340.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P15831681109069253033

`A000005(n+1)/A000005(A071974(n+1)²)`
-/

namespace A365402.P15831681109069253033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A000005 (A071974 (n + 1) ^ 2).toNat : ℚ)

end

end A365402.P15831681109069253033

namespace A365402

/-- `A000005(n+1)/A000005(A071974(n+1)²)` -/
def P15831681109069253033.Spec : Prop :=
  ∀ n, P15831681109069253033.a n = (A365402 (n + 1) : ℚ)

end A365402

/-! ## A365402.P13076865926396767756

`A286324(n+1)/A005361(n+1)*A370079(n+1)`
-/

namespace A365402.P13076865926396767756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286324 (n + 1) : ℚ) / (A005361 (n + 1) : ℚ) * (A370079 (n + 1) : ℚ)

end

end A365402.P13076865926396767756

namespace A365402

/-- `A286324(n+1)/A005361(n+1)*A370079(n+1)` -/
def P13076865926396767756.Spec : Prop :=
  ∀ n, P13076865926396767756.a n = (A365402 (n + 1) : ℚ)

end A365402

/-! ## A365402.P16867685530196359511

`∏{e}[A071975(n+1)², #]`
-/

namespace A365402.P16867685530196359511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A365402.P16867685530196359511

namespace A365402

/-- `∏{e}[A071975(n+1)², #]` -/
def P16867685530196359511.Spec : Prop :=
  ∀ n, (P16867685530196359511.a n : ℤ) = A365402 (n + 1)

end A365402

/-! ## A365402.P18270367281819402372

`A370080(A011262(n+1))`
-/

namespace A365402.P18270367281819402372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370080 (A011262 (n + 1)).toNat

end

end A365402.P18270367281819402372

namespace A365402

/-- `A370080(A011262(n+1))` -/
def P18270367281819402372.Spec : Prop :=
  ∀ n, P18270367281819402372.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P3333386706956847816

`A365173(A350390(A350389(n+1)²))`
-/

namespace A365402.P3333386706956847816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365173 (A350390 (A350389 (n + 1) ^ 2).toNat).toNat

end

end A365402.P3333386706956847816

namespace A365402

/-- `A365173(A350390(A350389(n+1)²))` -/
def P3333386706956847816.Spec : Prop :=
  ∀ n, P3333386706956847816.a n = A365402 (n + 1)

end A365402

/-! ## A365402.P8134596243678235362

`A366991(A386469(A383764((n+1)²)))`
-/

namespace A365402.P8134596243678235362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366991 (A386469 (A383764 ((n + 1) ^ 2)).toNat).toNat

end

end A365402.P8134596243678235362

namespace A365402

/-- `A366991(A386469(A383764((n+1)²)))` -/
def P8134596243678235362.Spec : Prop :=
  ∀ n, P8134596243678235362.a n = A365402 (n + 1)

end A365402

/-!
# A365403: The sum of the unitary divisors of the largest square dividing n.

The programs for A365403, the canonical program `A365403.P12086530719845818001` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365403 has offset 1).

The definition of A365403 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365403.P12086530719845818001

`A034448(A008833(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365403

/-- `A034448(A008833(n+1))` -/
def P12086530719845818001.Spec : Prop :=
  ∀ n, P12086530719845818001.a n = A365403 (n + 1)

theorem P12086530719845818001.correct : P12086530719845818001.Spec := by
  intro n
  simp only [A365403, Nat.add_sub_cancel]

end A365403

/-! ## A365403.P4163472325592520914

`A034448(∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A365403.P4163472325592520914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)

end

end A365403.P4163472325592520914

namespace A365403

/-- `A034448(∏{p}[n+1, #^val(n+1, #²)]²)` -/
def P4163472325592520914.Spec : Prop :=
  ∀ n, P4163472325592520914.a n = A365403 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4163472325592520914.correct : P4163472325592520914.Spec := by
  sequence_tactic Tactics.offset_window_closers [A365403] [A365403.P4163472325592520914.f1, A365403.P4163472325592520914.a, A365403.P12086530719845818001.a] []

end A365403

/-! ## A365403.P2417873163503012406

`A399733(∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A365403.P2417873163503012406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399733 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)

end

end A365403.P2417873163503012406

namespace A365403

/-- `A399733(∏{p}[n+1, #^val(n+1, #²)]²)` -/
def P2417873163503012406.Spec : Prop :=
  ∀ n, P2417873163503012406.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P4161306304716460349

`A399735(∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A365403.P4161306304716460349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399735 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)

end

end A365403.P4161306304716460349

namespace A365403

/-- `A399735(∏{p}[n+1, #^val(n+1, #²)]²)` -/
def P4161306304716460349.Spec : Prop :=
  ∀ n, P4161306304716460349.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P8232460301116507803

`A399740(∏{p}[n+1, #^val(n+1, #²)]²)`
-/

namespace A365403.P8232460301116507803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399740 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)

end

end A365403.P8232460301116507803

namespace A365403

/-- `A399740(∏{p}[n+1, #^val(n+1, #²)]²)` -/
def P8232460301116507803.Spec : Prop :=
  ∀ n, P8232460301116507803.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P708629563674242891

`A034676(A000188(n+1))`
-/

namespace A365403.P708629563674242891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034676 (A000188 (n + 1)).toNat

end

end A365403.P708629563674242891

namespace A365403

/-- `A034676(A000188(n+1))` -/
def P708629563674242891.Spec : Prop :=
  ∀ n, P708629563674242891.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P16268000425207713660

`A365479(A003557(n+1))`
-/

namespace A365403.P16268000425207713660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365479 (A003557 (n + 1)).toNat

end

end A365403.P16268000425207713660

namespace A365403

/-- `A365479(A003557(n+1))` -/
def P16268000425207713660.Spec : Prop :=
  ∀ n, P16268000425207713660.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P6331617327679555351

`A360720(A008833(2*n+1-n))`
-/

namespace A365403.P6331617327679555351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360720 (A008833 (2 * n + 1 - n)).toNat

end

end A365403.P6331617327679555351

namespace A365403

/-- `A360720(A008833(2*n+1-n))` -/
def P6331617327679555351.Spec : Prop :=
  ∀ n, P6331617327679555351.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P29590040086240152

`∑{d}[n+1, A061019(#)*A365170((n+1)/#)]`
-/

namespace A365403.P29590040086240152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A061019 d * A365170 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365403.P29590040086240152

namespace A365403

/-- `∑{d}[n+1, A061019(#)*A365170((n+1)/#)]` -/
def P29590040086240152.Spec : Prop :=
  ∀ n, P29590040086240152.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P16550629466902929646

`A305461(A008833(n+1)²)`
-/

namespace A365403.P16550629466902929646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305461 (A008833 (n + 1) ^ 2).toNat

end

end A365403.P16550629466902929646

namespace A365403

/-- `A305461(A008833(n+1)²)` -/
def P16550629466902929646.Spec : Prop :=
  ∀ n, P16550629466902929646.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P18319442128936075535

`A365404(A008833(n+1)²)`
-/

namespace A365403.P18319442128936075535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365404 (A008833 (n + 1) ^ 2).toNat

end

end A365403.P18319442128936075535

namespace A365403

/-- `A365404(A008833(n+1)²)` -/
def P18319442128936075535.Spec : Prop :=
  ∀ n, P18319442128936075535.a n = A365403 (n + 1)

end A365403

/-! ## A365403.P17190580317002853973

`A365481(A000188(n+1)²²)`
-/

namespace A365403.P17190580317002853973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365481 ((A000188 (n + 1) ^ 2) ^ 2).toNat

end

end A365403.P17190580317002853973

namespace A365403

/-- `A365481(A000188(n+1)²²)` -/
def P17190580317002853973.Spec : Prop :=
  ∀ n, P17190580317002853973.a n = A365403 (n + 1)

end A365403

/-!
# A365404: The sum of the unitary divisors of the square root of the largest square dividing n.

The programs for A365404, the canonical program `A365404.P8504261663982695233` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365404 has offset 1).

The definition of A365404 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365404.P8504261663982695233

`A034448(A000188(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365404

/-- `A034448(A000188(n+1))` -/
def P8504261663982695233.Spec : Prop :=
  ∀ n, P8504261663982695233.a n = A365404 (n + 1)

theorem P8504261663982695233.correct : P8504261663982695233.Spec := by
  intro n
  simp only [A365404, Nat.add_sub_cancel]

end A365404

/-! ## A365404.P6313752072432724951

`A034448(∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A365404.P6313752072432724951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2))

end

end A365404.P6313752072432724951

namespace A365404

/-- `A034448(∏{p}[n+1, #^val(n+1, #²)])` -/
def P6313752072432724951.Spec : Prop :=
  ∀ n, P6313752072432724951.a n = A365404 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6313752072432724951.correct : P6313752072432724951.Spec := by
  sequence_tactic Tactics.offset_window_closers [A365404] [A365404.P6313752072432724951.f1, A365404.P6313752072432724951.a, A365404.P8504261663982695233.a] []

end A365404

/-! ## A365404.P11944544747194116509

`A305461(A008833(n+1))`
-/

namespace A365404.P11944544747194116509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305461 (A008833 (n + 1)).toNat

end

end A365404.P11944544747194116509

namespace A365404

/-- `A305461(A008833(n+1))` -/
def P11944544747194116509.Spec : Prop :=
  ∀ n, P11944544747194116509.a n = A365404 (n + 1)

end A365404

/-! ## A365404.P17834107798748408501

`A365481(A003557(n+1))`
-/

namespace A365404.P17834107798748408501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365481 (A003557 (n + 1)).toNat

end

end A365404.P17834107798748408501

namespace A365404

/-- `A365481(A003557(n+1))` -/
def P17834107798748408501.Spec : Prop :=
  ∀ n, P17834107798748408501.a n = A365404 (n + 1)

end A365404

/-! ## A365404.P17969958440717841023

`A305461(n+1)/A056671(n+1)`
-/

namespace A365404.P17969958440717841023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305461 (n + 1) : ℚ) / (A056671 (n + 1) : ℚ)

end

end A365404.P17969958440717841023

namespace A365404

/-- `A305461(n+1)/A056671(n+1)` -/
def P17969958440717841023.Spec : Prop :=
  ∀ n, P17969958440717841023.a n = (A365404 (n + 1) : ℚ)

end A365404

/-!
# A365406: Numbers j whose largest divisor <= sqrt(j) is a power of 2.

The programs for A365406, there is no canonical definition to state claims against.
-/

/-! ## A365406.P13212621354787737153

`lt[0, A365716(n+1)]+1`
-/

namespace A365406.P13212621354787737153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365406.P13212621354787737153

/-! ## A365406.P15499173549910889899

`eq[1, A365716(1+n)]+1`
-/

namespace A365406.P15499173549910889899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365716 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365406.P15499173549910889899

/-! ## A365406.P8030152703109384028

`filter[A265999(1+n), A365716(#)]`
-/

namespace A365406.P8030152703109384028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265999 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A365406.P8030152703109384028

/-! ## A365406.P5629740728480861650

`record[lcm(2^val(n+1, 2), A033677(n+1))]`
-/

namespace A365406.P5629740728480861650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A033677 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365406.P5629740728480861650

/-! ## A365406.P4113907603486419278

`filter[A249817(1+n), A365716(#)]`
-/

namespace A365406.P4113907603486419278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A365406.P4113907603486419278

/-! ## A365406.P17122910997158637079

`eq[2, A051664(A033676(n+1))]+1`
-/

namespace A365406.P17122910997158637079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051664 (A033676 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365406.P17122910997158637079

/-! ## A365406.P2093999802427001071

`record[lcm(A006519(n+1), A033677(n+1))]`
-/

namespace A365406.P2093999802427001071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006519 (n + 1)) (A033677 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365406.P2093999802427001071

/-! ## A365406.P2049956363279118875

`filter[A038459(n+1), A365716(#)]`
-/

namespace A365406.P2049956363279118875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A365406.P2049956363279118875

/-! ## A365406.P3988394353707809456

`filter[A249818(n+1), A365716(#)]`
-/

namespace A365406.P3988394353707809456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A365406.P3988394353707809456

/-! ## A365406.P17368153630354484119

`filter[A118759(n+1), A365716(#)]`
-/

namespace A365406.P17368153630354484119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A365406.P17368153630354484119

/-!
# A365408: Numbers j whose largest divisor <= sqrt(j) is not a power of 2.

The programs for A365408, there is no canonical definition to state claims against.
-/

/-! ## A365408.P16784586318127800456

`eq[0, A365716(n+1)]+1`
-/

namespace A365408.P16784586318127800456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365716 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365408.P16784586318127800456

/-! ## A365408.P15637180748091966932

`comp[A365406(1+n)-1]+1`
-/

namespace A365408.P15637180748091966932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365406 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A365408.P15637180748091966932

/-! ## A365408.P1168044404120877391

`A181569(lt[A365716(n+1), 1])`
-/

namespace A365408.P1168044404120877391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365716 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181569 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A365408.P1168044404120877391

/-! ## A365408.P1271652132270229530

`lt[1, A000120(A033676(1+n))]+1`
-/

namespace A365408.P1271652132270229530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A033676 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365408.P1271652132270229530

/-! ## A365408.P9178902461482976566

`eq[0, A365605(A033676(n+1)²)]+1`
-/

namespace A365408.P9178902461482976566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365605 (A033676 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365408.P9178902461482976566

/-! ## A365408.P5115434969705657705

`lt[2, A006530(A033676(n+1)²)]+1`
-/

namespace A365408.P5115434969705657705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A033676 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A365408.P5115434969705657705

/-! ## A365408.P12892105559730867395

`eq[0, A036987(A033676(n+1)-1)]+1`
-/

namespace A365408.P12892105559730867395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A033676 (n + 1) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365408.P12892105559730867395

/-! ## A365408.P13020820666910126759

`lt[A062402(A033676(n+1)²)%2, 1]+1`
-/

namespace A365408.P13020820666910126759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062402 (A033676 (n + 1) ^ 2).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A365408.P13020820666910126759

/-!
# A365409: a(n) = Sum_{k=1..n} binomial(floor(n/k)+3,4).

The programs for A365409, the canonical program `A365409.P5897423596426120910` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365409 has offset 1).

The definition of A365409 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/(#+1))+3, 4)]` (program `A365409.P5897423596426120910`, by `A365409.P5897423596426120910.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A365409.P15440935900468717618

`(A064603(n+1)+3*A064602(n+1)+2*A024916(n+1))/6`
-/

namespace A365409.P15440935900468717618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064603 (n + 1) + 3 * A064602 (n + 1) + 2 * A024916 (n + 1) : ℚ) / 6

end

end A365409.P15440935900468717618

namespace A365409

/-- `(A064603(n+1)+3*A064602(n+1)+2*A024916(n+1))/6` -/
def P15440935900468717618.Spec : Prop :=
  ∀ n, P15440935900468717618.a n = (A365409 (n + 1) : ℚ)

end A365409

/-! ## A365409.P5897423596426120910

`∑{#}[n, C(floor((n+1)/(#+1))+3, 4)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365409

/-- `∑{#}[n, C(floor((n+1)/(#+1))+3, 4)]` -/
def P5897423596426120910.Spec : Prop :=
  ∀ n, (P5897423596426120910.a n : ℤ) = A365409 (n + 1)

theorem P5897423596426120910.correct : P5897423596426120910.Spec := by
  intro n
  simp only [A365409, Nat.add_sub_cancel]

end A365409

/-! ## A365409.P12719150080268499595

`∑[∑{d}[n+1, C(#+2, 3)]]`
-/

namespace A365409.P12719150080268499595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.choose (d + 2) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P12719150080268499595

namespace A365409

/-- `∑[∑{d}[n+1, C(#+2, 3)]]` -/
def P12719150080268499595.Spec : Prop :=
  ∀ n, (P12719150080268499595.a n : ℤ) = A365409 (n + 1)

end A365409

/-! ## A365409.P15172611650264223087

`∑[∑{d}[n+1, A000292(#)]]`
-/

namespace A365409.P15172611650264223087
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000292 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P15172611650264223087

namespace A365409

/-- `∑[∑{d}[n+1, A000292(#)]]` -/
def P15172611650264223087.Spec : Prop :=
  ∀ n, P15172611650264223087.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P3015538454743077594

`A366971(n+1)+A064602(n+1)`
-/

namespace A365409.P3015538454743077594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366971 (n + 1) + A064602 (n + 1)

end

end A365409.P3015538454743077594

namespace A365409

/-- `A366971(n+1)+A064602(n+1)` -/
def P3015538454743077594.Spec : Prop :=
  ∀ n, P3015538454743077594.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P4108376591830603651

`A366985(n+1)-A366984(n+1)`
-/

namespace A365409.P4108376591830603651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366985 (n + 1) - A366984 (n + 1)

end

end A365409.P4108376591830603651

namespace A365409

/-- `A366985(n+1)-A366984(n+1)` -/
def P4108376591830603651.Spec : Prop :=
  ∀ n, P4108376591830603651.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P1045620550030799691

`∑[A363604(n+1)+A007437(n+1)]`
-/

namespace A365409.P1045620550030799691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363604 (n + 1) + A007437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P1045620550030799691

namespace A365409

/-- `∑[A363604(n+1)+A007437(n+1)]` -/
def P1045620550030799691.Spec : Prop :=
  ∀ n, P1045620550030799691.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P16460513534378820054

`A064602(n+1)+∑[A363607(n+1)]`
-/

namespace A365409.P16460513534378820054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363607 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064602 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P16460513534378820054

namespace A365409

/-- `A064602(n+1)+∑[A363607(n+1)]` -/
def P16460513534378820054.Spec : Prop :=
  ∀ n, P16460513534378820054.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P11467206300894019963

`∑[A116963(n+1)]-(A366983(n+1)+A364970(n+1))`
-/

namespace A365409.P11467206300894019963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A366983 (n + 1) + A364970 (n + 1))

end

end A365409.P11467206300894019963

namespace A365409

/-- `∑[A116963(n+1)]-(A366983(n+1)+A364970(n+1))` -/
def P11467206300894019963.Spec : Prop :=
  ∀ n, P11467206300894019963.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P985118713894531916

`∑[4/(n+1)*A343545(n+1)]-(A366983(n+1)+A364970(n+1))`
-/

namespace A365409.P985118713894531916
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (n + 1 : ℚ) * (A343545 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A366983 (n + 1) + A364970 (n + 1) : ℚ)

end

end A365409.P985118713894531916

namespace A365409

/-- `∑[4/(n+1)*A343545(n+1)]-(A366983(n+1)+A364970(n+1))` -/
def P985118713894531916.Spec : Prop :=
  ∀ n, P985118713894531916.a n = (A365409 (n + 1) : ℚ)

end A365409

/-! ## A365409.P13314339785970280205

`∑[A059358(1+n)]`
-/

namespace A365409.P13314339785970280205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059358 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P13314339785970280205

namespace A365409

/-- `∑[A059358(1+n)]` -/
def P13314339785970280205.Spec : Prop :=
  ∀ n, P13314339785970280205.a n = A365409 (n + 1)

end A365409

/-! ## A365409.P10967028103163405354

`∑[∑{d}[n+1, (#+1)*(#+2)*(#+3)/6]-∑{d}[n+1, A253145(#)]]`
-/

namespace A365409.P10967028103163405354
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ((d + 1) * (d + 2) * (d + 3) : ℚ) / 6 - ((∑ d ∈ Nat.divisors (f3 n), A253145 d : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365409.P10967028103163405354

namespace A365409

/-- `∑[∑{d}[n+1, (#+1)*(#+2)*(#+3)/6]-∑{d}[n+1, A253145(#)]]` -/
def P10967028103163405354.Spec : Prop :=
  ∀ n, P10967028103163405354.a n = (A365409 (n + 1) : ℚ)

end A365409

/-!
# A365410: Parity of A000070.

The programs for A365410, there is no canonical definition to state claims against.
-/

/-! ## A365410.P10764850737686292451

`A000035(A000070(n))`
-/

namespace A365410.P10764850737686292451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000070 n).toNat

end

end A365410.P10764850737686292451

/-! ## A365410.P10467760186345985355

`A071754(n)%2`
-/

namespace A365410.P10467760186345985355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071754 n) 2

end

end A365410.P10467760186345985355

/-! ## A365410.P11569136396160332991

`A101417(n)%2`
-/

namespace A365410.P11569136396160332991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101417 n) 2

end

end A365410.P11569136396160332991

/-! ## A365410.P13521306487860703717

`A304631(n)%2`
-/

namespace A365410.P13521306487860703717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A304631 n) 2

end

end A365410.P13521306487860703717

/-! ## A365410.P7153841404267440567

`and(1, ∑[A000700(n)])`
-/

namespace A365410.P7153841404267440567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P7153841404267440567

/-! ## A365410.P8588598057952391231

`and(1, ∑[A081362(n)])`
-/

namespace A365410.P8588598057952391231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081362 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P8588598057952391231

/-! ## A365410.P3425163502248036964

`and(1, ∑[A178743(n)])`
-/

namespace A365410.P3425163502248036964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178743 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P3425163502248036964

/-! ## A365410.P11431348059142262261

`and(1, ∑[A260221(n)])`
-/

namespace A365410.P11431348059142262261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P11431348059142262261

/-! ## A365410.P4039316427139029195

`(a(n-1)-A040051(n))²` with `a(0)=1`
-/

namespace A365410.P4039316427139029195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) - A040051 n) ^ 2

end

end A365410.P4039316427139029195

/-! ## A365410.P6821746625287448211

`and(A060576(n), A071754(n))`
-/

namespace A365410.P6821746625287448211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060576 n) (A071754 n)

end

end A365410.P6821746625287448211

/-! ## A365410.P10745275094753971890

`A087787(n)%2`
-/

namespace A365410.P10745275094753971890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087787 n) 2

end

end A365410.P10745275094753971890

/-! ## A365410.P18317080901621326295

`A092306(n)%2`
-/

namespace A365410.P18317080901621326295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092306 n) 2

end

end A365410.P18317080901621326295

/-! ## A365410.P9389058823754559697

`A182712(n+2)%2`
-/

namespace A365410.P9389058823754559697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182712 (n + 2)) 2

end

end A365410.P9389058823754559697

/-! ## A365410.P11257896185556000526

`A090794(n+1)%2`
-/

namespace A365410.P11257896185556000526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090794 (n + 1)) 2

end

end A365410.P11257896185556000526

/-! ## A365410.P8929999853524967469

`A331165(n)%2`
-/

namespace A365410.P8929999853524967469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A331165 n) 2

end

end A365410.P8929999853524967469

/-! ## A365410.P13162179916757694212

`and(1, A058884(n))`
-/

namespace A365410.P13162179916757694212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A058884 n)

end

end A365410.P13162179916757694212

/-! ## A365410.P2680949386919894538

`A000070(n)%2`
-/

namespace A365410.P2680949386919894538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000070 n) 2

end

end A365410.P2680949386919894538

/-! ## A365410.P2905835426262356201

`and(1, ∑[A000041(n)])`
-/

namespace A365410.P2905835426262356201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P2905835426262356201

/-! ## A365410.P15164929058341370510

`and(1, ∑[∑[A002865(n)]])`
-/

namespace A365410.P15164929058341370510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365410.P15164929058341370510

/-! ## A365410.P14229624246912315447

`and(A000070(n), A060576(n))`
-/

namespace A365410.P14229624246912315447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000070 n) (A060576 n)

end

end A365410.P14229624246912315447

/-!
# A365411: Numbers k such that 4*k-1 and 4*k+1 are both prime powers (A246655).

The programs for A365411, there is no canonical definition to state claims against.
-/

/-! ## A365411.P13790688680544587304

`record[A005449(A365416(n+1))%A365416(n+1)]`
-/

namespace A365411.P13790688680544587304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005449 (A365416 (n + 1)).toNat) (A365416 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365411.P13790688680544587304

/-! ## A365411.P6059222874897814347

`record[A005449(A120432(n+3)/2)%(A120432(n+3)/2)]`
-/

namespace A365411.P6059222874897814347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005449 (SequenceMachineLib.roundAway ((A120432 (n + 3) : ℚ) / 2)).toNat) (SequenceMachineLib.roundAway ((A120432 (n + 3) : ℚ) / 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365411.P6059222874897814347

/-! ## A365411.P6894059040218392218

`eq[3, A001221(A299279(2*n))]`
-/

namespace A365411.P6894059040218392218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A299279 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365411.P6894059040218392218

/-!
# A365412: a(n) = sigma(6*n+2). Sum of the divisors of 6*n+2, n >= 0.

The programs for A365412, the canonical program `A365412.P2623690394463438513` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365412 has offset 0).

The definition of A365412 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(6*n+2)` (program `A365412.P2623690394463438513`, by `A365412.P2623690394463438513.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A365412.P2623690394463438513

`A000203(6*n+2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A365412

/-- `A000203(6*n+2)` -/
def P2623690394463438513.Spec : Prop :=
  ∀ n, P2623690394463438513.a n = A365412 n

theorem P2623690394463438513.correct : P2623690394463438513.Spec := by
  intro n
  simp only [A365412]

end A365412

/-! ## A365412.P7867309781058062237

`∑{d}[2+6*n, #]`
-/

namespace A365412.P7867309781058062237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 6 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A365412.P7867309781058062237

namespace A365412

/-- `∑{d}[2+6*n, #]` -/
def P7867309781058062237.Spec : Prop :=
  ∀ n, (P7867309781058062237.a n : ℤ) = A365412 n

/-- Found by the tactic `unfold_references`. -/
theorem P7867309781058062237.correct : P7867309781058062237.Spec := by
  sequence_tactic Tactics.unfold_references [A365412] [A365412.P7867309781058062237.f1, A365412.P7867309781058062237.a, A365412.P2623690394463438513.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A365412

/-! ## A365412.P10663935102790042824

`root(∑{d}[6+a(n-1), #], 2)²` with `a(0)=2`
-/

namespace A365412.P10663935102790042824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  6 + f1 (n - 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℝ) ^ (1 / (2 : ℝ))) ^ 2

end

end A365412.P10663935102790042824

namespace A365412

/-- `root(∑{d}[6+a(n-1), #], 2)²` -/
def P10663935102790042824.Spec : Prop :=
  ∀ n, P10663935102790042824.a n = (A365412 n : ℝ)

end A365412

/-! ## A365412.P9444410649789578843

`3*A033686(2*n)`
-/

namespace A365412.P9444410649789578843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A033686 (2 * n)

end

end A365412.P9444410649789578843

namespace A365412

/-- `3*A033686(2*n)` -/
def P9444410649789578843.Spec : Prop :=
  ∀ n, P9444410649789578843.a n = A365412 n

end A365412

/-! ## A365412.P11371375040976293179

`A062731(1+3*n)`
-/

namespace A365412.P11371375040976293179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (1 + 3 * n)

end

end A365412.P11371375040976293179

namespace A365412

/-- `A062731(1+3*n)` -/
def P11371375040976293179.Spec : Prop :=
  ∀ n, P11371375040976293179.a n = A365412 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11371375040976293179.correct : P11371375040976293179.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365412] [A365412.P11371375040976293179.a, A365412.P2623690394463438513.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062731, A062731.P15391118010266102110.a, A054785, A054785.P16543829673478475701.a]

end A365412

/-! ## A365412.P12621509277724842749

`A144615(2*n)`
-/

namespace A365412.P12621509277724842749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144615 (2 * n)

end

end A365412.P12621509277724842749

namespace A365412

/-- `A144615(2*n)` -/
def P12621509277724842749.Spec : Prop :=
  ∀ n, P12621509277724842749.a n = A365412 n

/-- Found by the tactic `unfold_references`. -/
theorem P12621509277724842749.correct : P12621509277724842749.Spec := by
  sequence_tactic Tactics.unfold_references [A365412] [A365412.P12621509277724842749.a, A365412.P2623690394463438513.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A144615, A144615.P1433595682718935894.a] {features := []}

end A365412

/-! ## A365412.P16077120916900717693

`3*A134079(2*n)`
-/

namespace A365412.P16077120916900717693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A134079 (2 * n)

end

end A365412.P16077120916900717693

namespace A365412

/-- `3*A134079(2*n)` -/
def P16077120916900717693.Spec : Prop :=
  ∀ n, P16077120916900717693.a n = A365412 n

end A365412

/-! ## A365412.P856561461808862690

`A363890(2*n+1)+A363514(2*n+1)`
-/

namespace A365412.P856561461808862690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363890 (2 * n + 1) + A363514 (2 * n + 1)

end

end A365412.P856561461808862690

namespace A365412

/-- `A363890(2*n+1)+A363514(2*n+1)` -/
def P856561461808862690.Spec : Prop :=
  ∀ n, P856561461808862690.a n = A365412 n

end A365412

/-! ## A365412.P5549593068482071237

`A008486(A033686(2*n))`
-/

namespace A365412.P5549593068482071237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A033686 (2 * n)).toNat

end

end A365412.P5549593068482071237

namespace A365412

/-- `A008486(A033686(2*n))` -/
def P5549593068482071237.Spec : Prop :=
  ∀ n, P5549593068482071237.a n = A365412 n

end A365412

/-! ## A365412.P10543100917044179603

`A046913(6*n+2)`
-/

namespace A365412.P10543100917044179603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046913 (6 * n + 2)

end

end A365412.P10543100917044179603

namespace A365412

/-- `A046913(6*n+2)` -/
def P10543100917044179603.Spec : Prop :=
  ∀ n, P10543100917044179603.a n = A365412 n

end A365412

/-! ## A365412.P985952642311873301

`A245092(A017557(n))`
-/

namespace A365412.P985952642311873301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A017557 n).toNat

end

end A365412.P985952642311873301

namespace A365412

/-- `A245092(A017557(n))` -/
def P985952642311873301.Spec : Prop :=
  ∀ n, P985952642311873301.a n = A365412 n

end A365412

/-! ## A365412.P5580256815974841349

`A078708(2*A016777(n))`
-/

namespace A365412.P5580256815974841349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078708 (2 * A016777 n).toNat

end

end A365412.P5580256815974841349

namespace A365412

/-- `A078708(2*A016777(n))` -/
def P5580256815974841349.Spec : Prop :=
  ∀ n, P5580256815974841349.a n = A365412 n

end A365412

/-! ## A365412.P3672905425694375178

`A229615(A017569(n))`
-/

namespace A365412.P3672905425694375178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229615 (A017569 n).toNat

end

end A365412.P3672905425694375178

namespace A365412

/-- `A229615(A017569(n))` -/
def P3672905425694375178.Spec : Prop :=
  ∀ n, P3672905425694375178.a n = A365412 n

end A365412

/-! ## A365412.P192498419562842110

`A262610(A316320(n+1))`
-/

namespace A365412.P192498419562842110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262610 (A316320 (n + 1)).toNat

end

end A365412.P192498419562842110

namespace A365412

/-- `A262610(A316320(n+1))` -/
def P192498419562842110.Spec : Prop :=
  ∀ n, P192498419562842110.a n = A365412 n

end A365412

/-!
# A365413: a(1) = 2, a(n) = k - 1, where k is the least number greater than a(n-1) such that rad(k) | a(n-1), where rad(n) = A007947(n).

The programs for A365413, there is no canonical definition to state claims against.
-/

/-! ## A365413.P12077692376043222096

`A289280(a(n-1))-1` with `a(0)=2`
-/

namespace A365413.P12077692376043222096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A289280 (a (n - 1)).toNat - 1

end

end A365413.P12077692376043222096

/-!
# A365414: a(n) = sigma(6*n+4). Sum of the divisors of 6*n+4, n >= 0.

The programs for A365414, the canonical program `A365414.P5972711009261170404` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365414 has offset 0).

The definition of A365414 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(6*n+4)` (program `A365414.P5972711009261170404`, by `A365414.P5972711009261170404.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A365414.P5972711009261170404

`A000203(6*n+4)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A365414

/-- `A000203(6*n+4)` -/
def P5972711009261170404.Spec : Prop :=
  ∀ n, P5972711009261170404.a n = A365414 n

theorem P5972711009261170404.correct : P5972711009261170404.Spec := by
  intro n
  simp only [A365414]

end A365414

/-! ## A365414.P2641723783960511932

`∑{d}[4+6*n, #]`
-/

namespace A365414.P2641723783960511932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + 6 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A365414.P2641723783960511932

namespace A365414

/-- `∑{d}[4+6*n, #]` -/
def P2641723783960511932.Spec : Prop :=
  ∀ n, (P2641723783960511932.a n : ℤ) = A365414 n

/-- Found by the tactic `unfold_references`. -/
theorem P2641723783960511932.correct : P2641723783960511932.Spec := by
  sequence_tactic Tactics.unfold_references [A365414] [A365414.P2641723783960511932.f1, A365414.P2641723783960511932.a, A365414.P5972711009261170404.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A365414

/-! ## A365414.P2944779142164492668

`A062731(2+3*n)`
-/

namespace A365414.P2944779142164492668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (2 + 3 * n)

end

end A365414.P2944779142164492668

namespace A365414

/-- `A062731(2+3*n)` -/
def P2944779142164492668.Spec : Prop :=
  ∀ n, P2944779142164492668.a n = A365414 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2944779142164492668.correct : P2944779142164492668.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365414] [A365414.P2944779142164492668.a, A365414.P5972711009261170404.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062731, A062731.P15391118010266102110.a, A054785, A054785.P16543829673478475701.a]

end A365414

/-! ## A365414.P1333148859280574449

`A144614(Δ[n²])`
-/

namespace A365414.P1333148859280574449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144614 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A365414.P1333148859280574449

namespace A365414

/-- `A144614(Δ[n²])` -/
def P1333148859280574449.Spec : Prop :=
  ∀ n, P1333148859280574449.a n = A365414 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1333148859280574449.correct : P1333148859280574449.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365414] [A365414.P1333148859280574449.f1, A365414.P1333148859280574449.a, A365414.P5972711009261170404.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A144614, A144614.P18308185026346886960.a]

end A365414

/-! ## A365414.P8260710670333395807

`A363891(2*(n+1))+A363889(2*(n+1))`
-/

namespace A365414.P8260710670333395807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363891 (2 * (n + 1)) + A363889 (2 * (n + 1))

end

end A365414.P8260710670333395807

namespace A365414

/-- `A363891(2*(n+1))+A363889(2*(n+1))` -/
def P8260710670333395807.Spec : Prop :=
  ∀ n, P8260710670333395807.a n = A365414 n

end A365414

/-! ## A365414.P14879304128027484370

`A073255(A065896(2*n+n+2))`
-/

namespace A365414.P14879304128027484370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073255 (A065896 (2 * n + (n + 2))).toNat

end

end A365414.P14879304128027484370

namespace A365414

/-- `A073255(A065896(2*n+n+2))` -/
def P14879304128027484370.Spec : Prop :=
  ∀ n, P14879304128027484370.a n = A365414 n

end A365414

/-! ## A365414.P15551321113680666460

`A078708(4+6*n)`
-/

namespace A365414.P15551321113680666460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078708 (4 + 6 * n)

end

end A365414.P15551321113680666460

namespace A365414

/-- `A078708(4+6*n)` -/
def P15551321113680666460.Spec : Prop :=
  ∀ n, P15551321113680666460.a n = A365414 n

end A365414

/-! ## A365414.P17514736020010457405

`A245092(A017605(n))`
-/

namespace A365414.P17514736020010457405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A017605 n).toNat

end

end A365414.P17514736020010457405

namespace A365414

/-- `A245092(A017605(n))` -/
def P17514736020010457405.Spec : Prop :=
  ∀ n, P17514736020010457405.a n = A365414 n

end A365414

/-! ## A365414.P17536282172860269723

`A046913(2*A016789(n))`
-/

namespace A365414.P17536282172860269723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046913 (2 * A016789 n).toNat

end

end A365414.P17536282172860269723

namespace A365414

/-- `A046913(2*A016789(n))` -/
def P17536282172860269723.Spec : Prop :=
  ∀ n, P17536282172860269723.a n = A365414 n

end A365414

/-! ## A365414.P5729872742820186125

`A106401(A016777(2*n+1))`
-/

namespace A365414.P5729872742820186125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106401 (A016777 (2 * n + 1)).toNat

end

end A365414.P5729872742820186125

namespace A365414

/-- `A106401(A016777(2*n+1))` -/
def P5729872742820186125.Spec : Prop :=
  ∀ n, P5729872742820186125.a n = A365414 n

end A365414

/-! ## A365414.P8287742229751428327

`A229615(A017617(n))`
-/

namespace A365414.P8287742229751428327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229615 (A017617 n).toNat

end

end A365414.P8287742229751428327

namespace A365414

/-- `A229615(A017617(n))` -/
def P8287742229751428327.Spec : Prop :=
  ∀ n, P8287742229751428327.a n = A365414 n

end A365414

/-! ## A365414.P3851289735292349072

`A262610(A271114(2*n+1))`
-/

namespace A365414.P3851289735292349072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262610 (A271114 (2 * n + 1)).toNat

end

end A365414.P3851289735292349072

namespace A365414

/-- `A262610(A271114(2*n+1))` -/
def P3851289735292349072.Spec : Prop :=
  ∀ n, P3851289735292349072.a n = A365414 n

end A365414

/-! ## A365414.P1784199715207267187

`A046913(A019557(n+1))`
-/

namespace A365414.P1784199715207267187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046913 (A019557 (n + 1)).toNat

end

end A365414.P1784199715207267187

namespace A365414

/-- `A046913(A019557(n+1))` -/
def P1784199715207267187.Spec : Prop :=
  ∀ n, P1784199715207267187.a n = A365414 n

end A365414

/-!
# A365415: Number of decimal digits of e after its decimal point needed to contain all digit substrings of length n.

The programs for A365415, there is no canonical definition to state claims against.
-/

/-! ## A365415.P10709740997174873834

`A152182(n+1)+n+1-2`
-/

namespace A365415.P10709740997174873834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152182 (n + 1) + (n + 1 : ℤ) - 2

end

end A365415.P10709740997174873834

/-! ## A365415.P3888369894592447140

`A036904(1+n)-1`
-/

namespace A365415.P3888369894592447140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036904 (1 + n) - 1

end

end A365415.P3888369894592447140

/-! ## A365415.P7583879391021011498

`A152182(n+1)+n-1`
-/

namespace A365415.P7583879391021011498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152182 (n + 1) + ((n : ℤ) - 1)

end

end A365415.P7583879391021011498

/-! ## A365415.P16653834493332563060

`A321800(n)+A036904(n+1)`
-/

namespace A365415.P16653834493332563060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 n + A036904 (n + 1)

end

end A365415.P16653834493332563060

/-!
# A365416: Numbers k such that 2*k-1 and 2*k+1 are both prime powers (A246655).

The programs for A365416, there is no canonical definition to state claims against.
-/

/-! ## A365416.P1376260783313721055

`floor(A064077(1+n)/2)`
-/

namespace A365416.P1376260783313721055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A064077 (1 + n) : ℚ) / 2⌋

end

end A365416.P1376260783313721055

/-! ## A365416.P4113825098279995597

`ceil(A064076(1+n)/2)`
-/

namespace A365416.P4113825098279995597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A064076 (1 + n) : ℚ) / 2⌉

end

end A365416.P4113825098279995597

/-! ## A365416.P11821218905208347739

`(A064076(n+1)+1)/2`
-/

namespace A365416.P11821218905208347739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064076 (n + 1) + 1 : ℚ) / 2

end

end A365416.P11821218905208347739

/-! ## A365416.P9182874306382665651

`(A064077(n+1)-1)/2`
-/

namespace A365416.P9182874306382665651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064077 (n + 1) - 1 : ℚ) / 2

end

end A365416.P9182874306382665651

/-! ## A365416.P11080215610890345286

`A120432(3+n)/2`
-/

namespace A365416.P11080215610890345286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120432 (3 + n) : ℚ) / 2

end

end A365416.P11080215610890345286

/-! ## A365416.P4917416336569792263

`ceil(A120431(n+3)/2)`
-/

namespace A365416.P4917416336569792263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A120431 (n + 3) : ℚ) / 2⌉

end

end A365416.P4917416336569792263

/-! ## A365416.P11434793286204753966

`A349414(A120431(n+3))`
-/

namespace A365416.P11434793286204753966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349414 (A120431 (n + 3)).toNat

end

end A365416.P11434793286204753966

/-! ## A365416.P763029648791913413

`A000463(A064076(n+1))`
-/

namespace A365416.P763029648791913413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A064076 (n + 1)).toNat

end

end A365416.P763029648791913413

/-! ## A365416.P6135674307861280218

`A004524(A064077(n+1))`
-/

namespace A365416.P6135674307861280218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A064077 (n + 1)).toNat

end

end A365416.P6135674307861280218

/-! ## A365416.P7959635933984818618

`A078898(A064076(n+1)+1)`
-/

namespace A365416.P7959635933984818618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A064076 (n + 1) + 1).toNat

end

end A365416.P7959635933984818618

/-! ## A365416.P12457480835257084970

`record[A005843(n+1)/A082863(2*(n+1))]`
-/

namespace A365416.P12457480835257084970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 (n + 1) : ℚ) / (A082863 (2 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365416.P12457480835257084970

/-!
# A365417: Partial sums of A265036.

The programs for A365417, the canonical program `A365417.P10643486213089450962` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365417 has offset 0).

The definition of A365417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365417.P10643486213089450962

`ogf((1-2x^2+5x^3-2x^4-2x^5+7x^6-8x^7+6x^8-2x^9)/(1-5x+12x^2-18x^3+18x^4-12x^5+5x^6-x^7))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365417

/-- `ogf((1-2x^2+5x^3-2x^4-2x^5+7x^6-8x^7+6x^8-2x^9)/(1-5x+12x^2-18x^3+18x^4-12x^5+5x^6-x^7))` -/
def P10643486213089450962.Spec : Prop :=
  ∀ n, P10643486213089450962.a n = A365417 n

theorem P10643486213089450962.correct : P10643486213089450962.Spec := by
  intro n
  simp only [A365417]

end A365417

/-! ## A365417.P13049061352121250827

`∑[A265036(n)]`
-/

namespace A365417.P13049061352121250827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365417.P13049061352121250827

namespace A365417

/-- `∑[A265036(n)]` -/
def P13049061352121250827.Spec : Prop :=
  ∀ n, P13049061352121250827.a n = A365417 n

end A365417

/-! ## A365417.P4672505504546996925

`A265036(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A365417.P4672505504546996925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A265036 n + a (A023443 n).toNat

end

end A365417.P4672505504546996925

namespace A365417

/-- `A265036(n)+a(A023443(n))` -/
def P4672505504546996925.Spec : Prop :=
  ∀ n, P4672505504546996925.a n = A365417 n

end A365417

/-! ## A365417.P5130969083262785069

`A265036(A028310(n))+a(n-1)` with `a(0)=1`
-/

namespace A365417.P5130969083262785069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A265036 (A028310 n).toNat + a (n - 1)

end

end A365417.P5130969083262785069

namespace A365417

/-- `A265036(A028310(n))+a(n-1)` -/
def P5130969083262785069.Spec : Prop :=
  ∀ n, P5130969083262785069.a n = A365417 n

end A365417

/-! ## A365417.P10112633754912259998

`A265036(n)+a(A000027(n+1)-2)` with `a(0)=1`
-/

namespace A365417.P10112633754912259998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A265036 n + a (A000027 (n + 1) - 2).toNat

end

end A365417.P10112633754912259998

namespace A365417

/-- `A265036(n)+a(A000027(n+1)-2)` -/
def P10112633754912259998.Spec : Prop :=
  ∀ n, P10112633754912259998.a n = A365417 n

end A365417

/-! ## A365417.P11776904535874364619

`∑[2*A310954(n)-A311038(n)]`
-/

namespace A365417.P11776904535874364619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A310954 n - A311038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365417.P11776904535874364619

namespace A365417

/-- `∑[2*A310954(n)-A311038(n)]` -/
def P11776904535874364619.Spec : Prop :=
  ∀ n, P11776904535874364619.a n = A365417 n

end A365417

/-!
# A365418: Partial sums of A301298.

The programs for A365418, the canonical program `A365418.P13244080310047598181` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365418 has offset 0).

The definition of A365418 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365418.P13643062932239695821

`ogf((1+4x+4x^2+4x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A365418.P13643062932239695821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4, 4, 1] [1, -2, 1, -1, 2, -1] n

end

end A365418.P13643062932239695821

namespace A365418

/-- `ogf((1+4x+4x^2+4x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P13643062932239695821.Spec : Prop :=
  ∀ n, P13643062932239695821.a n = A365418 n

/-- Found by the tactic `generating_function`. -/
theorem P13643062932239695821.correct : P13643062932239695821.Spec := by
  sequence_tactic Tactics.generating_function [A365418] [A365418.P13643062932239695821.a, A365418.P13244080310047598181.a] [] {numerator := [1, 4, 4, 4, 1], denominator := [1, -2, 1, -1, 2, -1], expansion := "program", seeds := 5, shifts := [1, 2, 3, 4, 5], features := []}

end A365418

/-! ## A365418.P13244080310047598181

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=6, a(2)=15, a(3)=29, a(4)=48`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365418

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P13244080310047598181.Spec : Prop :=
  ∀ n, P13244080310047598181.a n = A365418 n

theorem P13244080310047598181.correct : P13244080310047598181.Spec := by
  intro n
  simp only [A365418]

end A365418

/-! ## A365418.P10016068974334834385

`∑[round(14*n/3)]+1`
-/

namespace A365418.P10016068974334834385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (14 * ((n : ℚ) / 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A365418.P10016068974334834385

namespace A365418

/-- `∑[round(14*n/3)]+1` -/
def P10016068974334834385.Spec : Prop :=
  ∀ n, P10016068974334834385.a n = A365418 n

end A365418

/-! ## A365418.P13634635078298978331

`∑[a(n-3)+14]` with `a(0)=1, a(1)=5, a(2)=9, a(3)=14`
-/

namespace A365418.P13634635078298978331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 9, 14] fun n f1 =>
  f1 (n - 3) + 14

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P13634635078298978331

namespace A365418

/-- `∑[a(n-3)+14]` -/
def P13634635078298978331.Spec : Prop :=
  ∀ n, (P13634635078298978331.a n : ℤ) = A365418 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13634635078298978331.correct : P13634635078298978331.Spec := by
  sequence_tactic Tactics.keepers_merged [A365418] [A365418.P13634635078298978331.f1, A365418.P13634635078298978331.a, A365418.P13244080310047598181.a] []

end A365418

/-! ## A365418.P8351263115354348668

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=4, a(2)=4, a(3)=5, a(4)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A365418.P8351263115354348668
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 4, 5, 5] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P8351263115354348668

namespace A365418

/-- `∑[∑[floor(a(n-3))]]` -/
def P8351263115354348668.Spec : Prop :=
  ∀ n, (P8351263115354348668.a n : ℤ) = A365418 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8351263115354348668.correct : P8351263115354348668.Spec := by
  sequence_tactic Tactics.keepers_merged [A365418] [A365418.P8351263115354348668.f2, A365418.P8351263115354348668.f1, A365418.P8351263115354348668.a, A365418.P13244080310047598181.a] []

end A365418

/-! ## A365418.P9087013122567198992

`∑[A301298(n)]`
-/

namespace A365418.P9087013122567198992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P9087013122567198992

namespace A365418

/-- `∑[A301298(n)]` -/
def P9087013122567198992.Spec : Prop :=
  ∀ n, P9087013122567198992.a n = A365418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9087013122567198992.correct : P9087013122567198992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365418] [A365418.P9087013122567198992.f1, A365418.P9087013122567198992.a, A365418.P13244080310047598181.a] [A301298, A301298.P17841740048100400826.a]

end A365418

/-! ## A365418.P15958376470291328320

`∑[A008486(2*n)-A004396(2*n)]`
-/

namespace A365418.P15958376470291328320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (2 * n) - A004396 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P15958376470291328320

namespace A365418

/-- `∑[A008486(2*n)-A004396(2*n)]` -/
def P15958376470291328320.Spec : Prop :=
  ∀ n, P15958376470291328320.a n = A365418 n

end A365418

/-! ## A365418.P16902297711317423922

`∑[A004277(2*n)+A002264(2*n+1)]`
-/

namespace A365418.P16902297711317423922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n) + A002264 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P16902297711317423922

namespace A365418

/-- `∑[A004277(2*n)+A002264(2*n+1)]` -/
def P16902297711317423922.Spec : Prop :=
  ∀ n, P16902297711317423922.a n = A365418 n

end A365418

/-! ## A365418.P9855124425838518950

`∑[A008620(2*n+1)+A004273(2*n)]`
-/

namespace A365418.P9855124425838518950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (2 * n + 1) + A004273 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P9855124425838518950

namespace A365418

/-- `∑[A008620(2*n+1)+A004273(2*n)]` -/
def P9855124425838518950.Spec : Prop :=
  ∀ n, P9855124425838518950.a n = A365418 n

end A365418

/-! ## A365418.P10455109669811657456

`∑[A042965(2*n+1)+A028310(2*n)]`
-/

namespace A365418.P10455109669811657456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (2 * n + 1) + A028310 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P10455109669811657456

namespace A365418

/-- `∑[A042965(2*n+1)+A028310(2*n)]` -/
def P10455109669811657456.Spec : Prop :=
  ∀ n, P10455109669811657456.a n = A365418 n

end A365418

/-! ## A365418.P9030996721572159343

`∑[A051274(2*n+1)+A004275(2*n+1)]`
-/

namespace A365418.P9030996721572159343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051274 (2 * n + 1) + A004275 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P9030996721572159343

namespace A365418

/-- `∑[A051274(2*n+1)+A004275(2*n+1)]` -/
def P9030996721572159343.Spec : Prop :=
  ∀ n, P9030996721572159343.a n = A365418 n

end A365418

/-! ## A365418.P88170727051383148

`A115015(A047391(n+1))`
-/

namespace A365418.P88170727051383148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115015 (A047391 (n + 1)).toNat

end

end A365418.P88170727051383148

namespace A365418

/-- `A115015(A047391(n+1))` -/
def P88170727051383148.Spec : Prop :=
  ∀ n, P88170727051383148.a n = A365418 n

end A365418

/-! ## A365418.P4237932669119798513

`∑[A315538(n)-n]`
-/

namespace A365418.P4237932669119798513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315538 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P4237932669119798513

namespace A365418

/-- `∑[A315538(n)-n]` -/
def P4237932669119798513.Spec : Prop :=
  ∀ n, P4237932669119798513.a n = A365418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4237932669119798513.correct : P4237932669119798513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365418] [A365418.P4237932669119798513.f1, A365418.P4237932669119798513.a, A365418.P13244080310047598181.a] [A315538, A315538.P16242246442613001554.a]

end A365418

/-! ## A365418.P9449671999517141785

`∑[A004396(n)+A004396(A008458(n))]`
-/

namespace A365418.P9449671999517141785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 n + A004396 (A008458 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P9449671999517141785

namespace A365418

/-- `∑[A004396(n)+A004396(A008458(n))]` -/
def P9449671999517141785.Spec : Prop :=
  ∀ n, P9449671999517141785.a n = A365418 n

end A365418

/-! ## A365418.P16745152693731826322

`∑[A004396(A008458(n)+n)]`
-/

namespace A365418.P16745152693731826322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A008458 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P16745152693731826322

namespace A365418

/-- `∑[A004396(A008458(n)+n)]` -/
def P16745152693731826322.Spec : Prop :=
  ∀ n, P16745152693731826322.a n = A365418 n

end A365418

/-! ## A365418.P1880406044049783027

`∑[A004396(A022144(n)-n)]`
-/

namespace A365418.P1880406044049783027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A022144 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365418.P1880406044049783027

namespace A365418

/-- `∑[A004396(A022144(n)-n)]` -/
def P1880406044049783027.Spec : Prop :=
  ∀ n, P1880406044049783027.a n = A365418 n

end A365418

/-! ## A365418.P13433475537184639455

`A025782(2*7*n)`
-/

namespace A365418.P13433475537184639455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025782 (2 * (7 * n))

end

end A365418.P13433475537184639455

namespace A365418

/-- `A025782(2*7*n)` -/
def P13433475537184639455.Spec : Prop :=
  ∀ n, P13433475537184639455.a n = A365418 n

end A365418

/-! ## A365418.P7202759459140679466

`A025820(A135628(n))`
-/

namespace A365418.P7202759459140679466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025820 (A135628 n).toNat

end

end A365418.P7202759459140679466

namespace A365418

/-- `A025820(A135628(n))` -/
def P7202759459140679466.Spec : Prop :=
  ∀ n, P7202759459140679466.a n = A365418 n

end A365418

/-! ## A365418.P2053344751266686384

`A304497(∑[2*n])`
-/

namespace A365418.P2053344751266686384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304497 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365418.P2053344751266686384

namespace A365418

/-- `A304497(∑[2*n])` -/
def P2053344751266686384.Spec : Prop :=
  ∀ n, P2053344751266686384.a n = A365418 n

end A365418

/-! ## A365418.P12212619307169450717

`A304500(∑[2*n])`
-/

namespace A365418.P12212619307169450717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304500 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365418.P12212619307169450717

namespace A365418

/-- `A304500(∑[2*n])` -/
def P12212619307169450717.Spec : Prop :=
  ∀ n, P12212619307169450717.a n = A365418 n

end A365418

/-!
# A365419: Expansion of e.g.f. exp( Sum_{k>=0} x^(5*k+2) / (5*k+2)! ).

The programs for A365419, there is no canonical definition to state claims against.
-/

/-! ## A365419.P14493987183592446392

`A365972(n)/A365979(A000005(n+1))!`
-/

namespace A365419.P14493987183592446392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365972 n : ℚ) / (Nat.factorial (A365979 (A000005 (n + 1)).toNat).toNat : ℚ)

end

end A365419.P14493987183592446392

/-! ## A365419.P17701379118725628498

`A123023(n)+A010051(A024210(n))`
-/

namespace A365419.P17701379118725628498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123023 n + A010051 (A024210 n).toNat

end

end A365419.P17701379118725628498

/-! ## A365419.P5194847048760439234

`A123023(n)+A024326(A013989(n))`
-/

namespace A365419.P5194847048760439234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123023 n + A024326 (A013989 n).toNat

end

end A365419.P5194847048760439234

/-! ## A365419.P11143158638432072265

`A123023(n)+A086015(A001053(n))`
-/

namespace A365419.P11143158638432072265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123023 n + A086015 (A001053 n).toNat

end

end A365419.P11143158638432072265

/-! ## A365419.P409928650152633498

`A123023(n*A123023(A348075(n+1)))`
-/

namespace A365419.P409928650152633498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123023 ((n : ℤ) * A123023 (A348075 (n + 1)).toNat).toNat

end

end A365419.P409928650152633498

/-!
# A365420: Pick any pair of adjacent digits in a(n); their absolute difference is present in a(n).

The programs for A365420, there is no canonical definition to state claims against.
-/

/-! ## A365420.P2525904046481983469

`eq[A227362(n), A227362(A240237(n))]`
-/

namespace A365420.P2525904046481983469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227362 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227362 (A240237 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365420.P2525904046481983469

/-! ## A365420.P10096309614240015799

`lt[A082216(A240237(n)), A090788(n+1)]`
-/

namespace A365420.P10096309614240015799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082216 (A240237 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090788 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A365420.P10096309614240015799

/-! ## A365420.P16860033221164226636

`lt[A082216(A240237(n)), A195162(2*n+1)]`
-/

namespace A365420.P16860033221164226636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082216 (A240237 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195162 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A365420.P16860033221164226636

/-!
# A365421: a(n) = 1 if n and A163511(n) have the same prime signature, otherwise 0.

The programs for A365421, there is no canonical definition to state claims against.
-/

/-! ## A365421.P2815500540717257805

`Δ[fp[A365422(n+1)]]`
-/

namespace A365421.P2815500540717257805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A365421.P2815500540717257805

/-! ## A365421.P12532155902521390701

`A083923(A238349((n+1)/gcd(n+1, 256))²)`
-/

namespace A365421.P12532155902521390701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083923 (A238349 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (n + 1) 256 : ℚ))).toNat ^ 2).toNat

end

end A365421.P12532155902521390701

/-! ## A365421.P833333049380334820

`A364251(lt[A061987(n), A038367(n+1)])`
-/

namespace A365421.P833333049380334820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061987 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364251 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A365421.P833333049380334820

/-!
# A365422: Numbers k for which k and A163511(k) have the same prime signature.

The programs for A365422, there is no canonical definition to state claims against.
-/

/-! ## A365422.P16487725083297165579

`filter[A305800(n+1), A365421(#)]`
-/

namespace A365422.P16487725083297165579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P16487725083297165579

/-! ## A365422.P18162460021397934024

`filter[A305810(n+1), A365421(#)]`
-/

namespace A365422.P18162460021397934024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P18162460021397934024

/-! ## A365422.P11685917348694273448

`filter[A305811(n+1), A365421(#)]`
-/

namespace A365422.P11685917348694273448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P11685917348694273448

/-! ## A365422.P515756588107557203

`filter[A305894(n+1), A365421(#)]`
-/

namespace A365422.P515756588107557203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P515756588107557203

/-! ## A365422.P5158604189996216662

`filter[A305900(n+1), A365421(#)]`
-/

namespace A365422.P5158604189996216662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P5158604189996216662

/-! ## A365422.P1144341956586555831

`filter[A305901(n+1), A365421(#)]`
-/

namespace A365422.P1144341956586555831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P1144341956586555831

/-! ## A365422.P6485016574351574799

`filter[A305976(n+1), A365421(#)]`
-/

namespace A365422.P6485016574351574799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P6485016574351574799

/-! ## A365422.P10632343400772829488

`filter[A305979(n+1), A365421(#)]`
-/

namespace A365422.P10632343400772829488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P10632343400772829488

/-! ## A365422.P9005762980171246894

`filter[A324400(n+1), A365421(#)]`
-/

namespace A365422.P9005762980171246894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P9005762980171246894

/-! ## A365422.P2509083190074883193

`filter[A323904(n+1), A365421(#)]`
-/

namespace A365422.P2509083190074883193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P2509083190074883193

/-! ## A365422.P12370254633486575917

`filter[A332900(n+1), A365421(#)]`
-/

namespace A365422.P12370254633486575917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P12370254633486575917

/-! ## A365422.P10644692878475265334

`filter[A344180(n), A365421(#)]`
-/

namespace A365422.P10644692878475265334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P10644692878475265334

/-! ## A365422.P8905285524089678908

`filter[A293892(n+1), A365421(#)]`
-/

namespace A365422.P8905285524089678908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P8905285524089678908

/-! ## A365422.P14380081433852473620

`filter[A305902(n+1), A365421(#)]`
-/

namespace A365422.P14380081433852473620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P14380081433852473620

/-! ## A365422.P2235431656524956646

`eq[1, A365421(n+1)]+1`
-/

namespace A365422.P2235431656524956646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365421 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A365422.P2235431656524956646

/-! ## A365422.P1112656823741525641

`filter[A319702(n+1), A365421(#)]`
-/

namespace A365422.P1112656823741525641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P1112656823741525641

/-! ## A365422.P12425469644181944406

`filter[A346488(n+1), A365421(#)]`
-/

namespace A365422.P12425469644181944406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346488 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P12425469644181944406

/-! ## A365422.P813683441316327410

`filter[A305980(n+1), A365421(#)]`
-/

namespace A365422.P813683441316327410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P813683441316327410

/-! ## A365422.P1492995033447877325

`filter[A000037(n+1), A365421(#)]`
-/

namespace A365422.P1492995033447877325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P1492995033447877325

/-! ## A365422.P14602697277968335601

`filter[A004780(n+1), A365421(#)]`
-/

namespace A365422.P14602697277968335601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j).toNat = 1) n)

end

end A365422.P14602697277968335601

/-!
# A365423: Odd numbers k for which k and A163511(k) have the same prime signature.

The programs for A365423, there is no canonical definition to state claims against.
-/

/-! ## A365423.P14819129827867644007

`∩[2*n+1, A365422(n+1)]`
-/

namespace A365423.P14819129827867644007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365423.P14819129827867644007

/-! ## A365423.P3407487382151964648

`record[A000265(A365422(n+1))]`
-/

namespace A365423.P3407487382151964648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A365422 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A365423.P3407487382151964648

/-! ## A365423.P16074732452750808799

`filter[A365422(n+1), A374474(#)]`
-/

namespace A365423.P16074732452750808799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374474 (f1 j).toNat = 1) n)

end

end A365423.P16074732452750808799

/-! ## A365423.P11437193895637368250

`filter[A365422(n+1), A379952(#)]`
-/

namespace A365423.P11437193895637368250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379952 (f1 j).toNat = 1) n)

end

end A365423.P11437193895637368250

/-! ## A365423.P992767524184989379

`filter[2*n+1, A365421(#)]`
-/

namespace A365423.P992767524184989379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365421 (f1 j) = 1) n)

end

end A365423.P992767524184989379

/-! ## A365423.P1122359390942709901

`filter[A365422(n+1), A323158(#)]`
-/

namespace A365423.P1122359390942709901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323158 (f1 j).toNat = 1) n)

end

end A365423.P1122359390942709901

/-! ## A365423.P6923090276844883135

`filter[A365422(n+1), A324908(#)]`
-/

namespace A365423.P6923090276844883135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A365423.P6923090276844883135

/-! ## A365423.P14213855173269127357

`eq[1, A365421(n^(n%2))]`
-/

namespace A365423.P14213855173269127357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365421 (n ^ (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365423.P14213855173269127357

/-! ## A365423.P4804085416008573547

`filter[A365422(n+1), A053867(#)]`
-/

namespace A365423.P4804085416008573547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053867 (f1 j).toNat = 1) n)

end

end A365423.P4804085416008573547

/-! ## A365423.P5460474166019275644

`filter[A365422(n+1), A000035(#)]`
-/

namespace A365423.P5460474166019275644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A365423.P5460474166019275644

/-!
# A365425: The least number with the prime signature of the odd part of A163511(n): a(n) = A046523(A000265(A163511(n))).

The programs for A365425, the canonical program `A365425.P9924222759687376323` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365425 has offset 0).

The definition of A365425 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365425.P14764036953492507418

`A336158(A163511(n))`
-/

namespace A365425.P14764036953492507418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336158 (A163511 n).toNat

end

end A365425.P14764036953492507418

namespace A365425

/-- `A336158(A163511(n))` -/
def P14764036953492507418.Spec : Prop :=
  ∀ n, P14764036953492507418.a n = A365425 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14764036953492507418.correct : P14764036953492507418.Spec := by
  sequence_tactic Tactics.offset_window_closers [A365425] [A365425.P14764036953492507418.a, A365425.P9924222759687376323.a] []

end A365425

/-! ## A365425.P9924222759687376323

`A046523(A000265(A163511(n)))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365425

/-- `A046523(A000265(A163511(n)))` -/
def P9924222759687376323.Spec : Prop :=
  ∀ n, P9924222759687376323.a n = A365425 n

theorem P9924222759687376323.correct : P9924222759687376323.Spec := by
  intro n
  simp only [A365425]

end A365425

/-! ## A365425.P15295965862735039079

`A046523(A064989(A163511(n)))`
-/

namespace A365425.P15295965862735039079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A064989 (A163511 n).toNat).toNat

end

end A365425.P15295965862735039079

namespace A365425

/-- `A046523(A064989(A163511(n)))` -/
def P15295965862735039079.Spec : Prop :=
  ∀ n, P15295965862735039079.a n = A365425 n

end A365425

/-! ## A365425.P16460725902318877940

`A366279(A030101(n)-A209229(n))`
-/

namespace A365425.P16460725902318877940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366279 (A030101 n - A209229 n).toNat

end

end A365425.P16460725902318877940

namespace A365425

/-- `A366279(A030101(n)-A209229(n))` -/
def P16460725902318877940.Spec : Prop :=
  ∀ n, P16460725902318877940.a n = A365425 n

end A365425

/-! ## A365425.P2246325619736880416

`A278531(A243071(A000265(A364297(2*n))))`
-/

namespace A365425.P2246325619736880416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278531 (A243071 (A000265 (A364297 (2 * n)).toNat).toNat).toNat

end

end A365425.P2246325619736880416

namespace A365425

/-- `A278531(A243071(A000265(A364297(2*n))))` -/
def P2246325619736880416.Spec : Prop :=
  ∀ n, P2246325619736880416.a n = A365425 n

end A365425

/-! ## A365425.P4275462535635499658

`A350063(A335422(n))`
-/

namespace A365425.P4275462535635499658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350063 (A335422 n).toNat

end

end A365425.P4275462535635499658

namespace A365425

/-- `A350063(A335422(n))` -/
def P4275462535635499658.Spec : Prop :=
  ∀ n, P4275462535635499658.a n = A365425 n

end A365425

/-!
# A365426: a(n) = A336466(A163511(n)).

The programs for A365426, the canonical program `A365426.P3761931698884595568` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365426 has offset 0).

The definition of A365426 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, A336466, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365426.P3761931698884595568

`A336466(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365426

/-- `A336466(A163511(n))` -/
def P3761931698884595568.Spec : Prop :=
  ∀ n, P3761931698884595568.a n = A365426 n

theorem P3761931698884595568.correct : P3761931698884595568.Spec := by
  intro n
  simp only [A365426]

end A365426

/-! ## A365426.P15980551706400579106

`A339876(A253565(n))`
-/

namespace A365426.P15980551706400579106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339876 (A253565 n).toNat

end

end A365426.P15980551706400579106

namespace A365426

/-- `A339876(A253565(n))` -/
def P15980551706400579106.Spec : Prop :=
  ∀ n, P15980551706400579106.a n = A365426 n

end A365426

/-! ## A365426.P8165029589747872782

`A342666(A335422(n))`
-/

namespace A365426.P8165029589747872782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342666 (A335422 n).toNat

end

end A365426.P8165029589747872782

namespace A365426

/-- `A342666(A335422(n))` -/
def P8165029589747872782.Spec : Prop :=
  ∀ n, P8165029589747872782.a n = A365426 n

end A365426

/-! ## A365426.P2124428189172062732

`gcd(A005848(n+1), A340141(n+1))`
-/

namespace A365426.P2124428189172062732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005848 (n + 1)) (A340141 (n + 1))

end

end A365426.P2124428189172062732

namespace A365426

/-- `gcd(A005848(n+1), A340141(n+1))` -/
def P2124428189172062732.Spec : Prop :=
  ∀ n, (P2124428189172062732.a n : ℤ) = A365426 n

end A365426

/-!
# A365427: a(n) = A336467(A163511(n)).

The programs for A365427, the canonical program `A365427.P1911992435203789611` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365427 has offset 0).

The definition of A365427 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365427.P1911992435203789611

`A336467(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365427

/-- `A336467(A163511(n))` -/
def P1911992435203789611.Spec : Prop :=
  ∀ n, P1911992435203789611.a n = A365427 n

theorem P1911992435203789611.correct : P1911992435203789611.Spec := by
  intro n
  simp only [A365427]

end A365427

/-! ## A365427.P9645926324302554450

`A339877(A253565(n))`
-/

namespace A365427.P9645926324302554450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339877 (A253565 n).toNat

end

end A365427.P9645926324302554450

namespace A365427

/-- `A339877(A253565(n))` -/
def P9645926324302554450.Spec : Prop :=
  ∀ n, P9645926324302554450.a n = A365427 n

end A365427

/-! ## A365427.P7212197364006704103

`A330061(A366787(n))`
-/

namespace A365427.P7212197364006704103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330061 (A366787 n).toNat

end

end A365427.P7212197364006704103

namespace A365427

/-- `A330061(A366787(n))` -/
def P7212197364006704103.Spec : Prop :=
  ∀ n, P7212197364006704103.a n = A365427 n

end A365427

/-! ## A365427.P9664140909422709637

`and(A086839(n+1), A366787(n))`
-/

namespace A365427.P9664140909422709637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086839 (n + 1)) (A366787 n)

end

end A365427.P9664140909422709637

namespace A365427

/-- `and(A086839(n+1), A366787(n))` -/
def P9664140909422709637.Spec : Prop :=
  ∀ n, P9664140909422709637.a n = A365427 n

end A365427

/-! ## A365427.P16077903169277378149

`and(A292890(n+1), A366787(n))`
-/

namespace A365427.P16077903169277378149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A292890 (n + 1)) (A366787 n)

end

end A365427.P16077903169277378149

namespace A365427

/-- `and(A292890(n+1), A366787(n))` -/
def P16077903169277378149.Spec : Prop :=
  ∀ n, P16077903169277378149.a n = A365427 n

end A365427

/-!
# A365428: Dirichlet inverse of A102283.

The programs for A365428, the canonical program `A365428.P6742084900381256507` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365428 has offset 1).

The definition of A365428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365428.P2825390057347422345

`A008683((n+1)*(4-gcd(3, n)))`
-/

namespace A365428.P2825390057347422345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 ((n + 1 : ℤ) * (4 - (Nat.gcd 3 n : ℤ))).toNat

end

end A365428.P2825390057347422345

namespace A365428

/-- `A008683((n+1)*(4-gcd(3, n)))` -/
def P2825390057347422345.Spec : Prop :=
  ∀ n, P2825390057347422345.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P957570422021746863

`((n+2)%3-1)*A008683(n+1)`
-/

namespace A365428.P957570422021746863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((n + 2) % 3 : ℕ) : ℤ) - 1) * A008683 (n + 1)

end

end A365428.P957570422021746863

namespace A365428

/-- `((n+2)%3-1)*A008683(n+1)` -/
def P957570422021746863.Spec : Prop :=
  ∀ n, P957570422021746863.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P13441383605786277787

`(-1)^∑{e}[n+1, #]*A319448(n+1)`
-/

namespace A365428.P13441383605786277787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A319448 (n + 1)

end

end A365428.P13441383605786277787

namespace A365428

/-- `(-1)^∑{e}[n+1, #]*A319448(n+1)` -/
def P13441383605786277787.Spec : Prop :=
  ∀ n, P13441383605786277787.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P12485753169254620577

`A156277(A390691(1+n))`
-/

namespace A365428.P12485753169254620577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156277 (A390691 (1 + n)).toNat

end

end A365428.P12485753169254620577

namespace A365428

/-- `A156277(A390691(1+n))` -/
def P12485753169254620577.Spec : Prop :=
  ∀ n, P12485753169254620577.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P15382830948295435089

`A008683(n+1)*A049347(n)`
-/

namespace A365428.P15382830948295435089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A049347 n

end

end A365428.P15382830948295435089

namespace A365428

/-- `A008683(n+1)*A049347(n)` -/
def P15382830948295435089.Spec : Prop :=
  ∀ n, P15382830948295435089.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P17080535066737191488

`A049347(n)*A085097(n+1)`
-/

namespace A365428.P17080535066737191488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n * A085097 (n + 1)

end

end A365428.P17080535066737191488

namespace A365428

/-- `A049347(n)*A085097(n+1)` -/
def P17080535066737191488.Spec : Prop :=
  ∀ n, P17080535066737191488.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P11484987028108393442

`A049347(n)*A117997(n+1)`
-/

namespace A365428.P11484987028108393442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 n * A117997 (n + 1)

end

end A365428.P11484987028108393442

namespace A365428

/-- `A049347(n)*A117997(n+1)` -/
def P11484987028108393442.Spec : Prop :=
  ∀ n, P11484987028108393442.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P6742084900381256507

`A049347(n)*A156277(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365428

/-- `A049347(n)*A156277(n+1)` -/
def P6742084900381256507.Spec : Prop :=
  ∀ n, P6742084900381256507.a n = A365428 (n + 1)

theorem P6742084900381256507.correct : P6742084900381256507.Spec := by
  intro n
  simp only [A365428, Nat.add_sub_cancel]

end A365428

/-! ## A365428.P11682467833069773192

`A156277(n+1)*A257075(n)`
-/

namespace A365428.P11682467833069773192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156277 (n + 1) * A257075 n

end

end A365428.P11682467833069773192

namespace A365428

/-- `A156277(n+1)*A257075(n)` -/
def P11682467833069773192.Spec : Prop :=
  ∀ n, P11682467833069773192.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P13899611942620899371

`A008683(n+1)*A319448(n+1)`
-/

namespace A365428.P13899611942620899371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A319448 (n + 1)

end

end A365428.P13899611942620899371

namespace A365428

/-- `A008683(n+1)*A319448(n+1)` -/
def P13899611942620899371.Spec : Prop :=
  ∀ n, P13899611942620899371.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P11351621619330440706

`A008836(n+1)*A319448(n+1)`
-/

namespace A365428.P11351621619330440706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A319448 (n + 1)

end

end A365428.P11351621619330440706

namespace A365428

/-- `A008836(n+1)*A319448(n+1)` -/
def P11351621619330440706.Spec : Prop :=
  ∀ n, P11351621619330440706.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P17322860911402905935

`A010555(n+1)*A319448(n+1)`
-/

namespace A365428.P17322860911402905935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010555 (n + 1) * A319448 (n + 1)

end

end A365428.P17322860911402905935

namespace A365428

/-- `A010555(n+1)*A319448(n+1)` -/
def P17322860911402905935.Spec : Prop :=
  ∀ n, P17322860911402905935.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P8988668488170686387

`A064179(n+1)*A319448(n+1)`
-/

namespace A365428.P8988668488170686387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064179 (n + 1) * A319448 (n + 1)

end

end A365428.P8988668488170686387

namespace A365428

/-- `A064179(n+1)*A319448(n+1)` -/
def P8988668488170686387.Spec : Prop :=
  ∀ n, P8988668488170686387.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P5395292650395433673

`A076479(n+1)*A319448(n+1)`
-/

namespace A365428.P5395292650395433673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076479 (n + 1) * A319448 (n + 1)

end

end A365428.P5395292650395433673

namespace A365428

/-- `A076479(n+1)*A319448(n+1)` -/
def P5395292650395433673.Spec : Prop :=
  ∀ n, P5395292650395433673.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P11912076901157586691

`A085097(n+1)*A319448(n+1)`
-/

namespace A365428.P11912076901157586691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085097 (n + 1) * A319448 (n + 1)

end

end A365428.P11912076901157586691

namespace A365428

/-- `A085097(n+1)*A319448(n+1)` -/
def P11912076901157586691.Spec : Prop :=
  ∀ n, P11912076901157586691.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P7154781460579023110

`A092152(n+1)*A319448(n+1)`
-/

namespace A365428.P7154781460579023110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092152 (n + 1) * A319448 (n + 1)

end

end A365428.P7154781460579023110

namespace A365428

/-- `A092152(n+1)*A319448(n+1)` -/
def P7154781460579023110.Spec : Prop :=
  ∀ n, P7154781460579023110.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P10386595782394681663

`A117997(n+1)*A319448(n+1)`
-/

namespace A365428.P10386595782394681663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117997 (n + 1) * A319448 (n + 1)

end

end A365428.P10386595782394681663

namespace A365428

/-- `A117997(n+1)*A319448(n+1)` -/
def P10386595782394681663.Spec : Prop :=
  ∀ n, P10386595782394681663.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P8935485365381648275

`A126690(n+1)*A319448(n+1)`
-/

namespace A365428.P8935485365381648275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126690 (n + 1) * A319448 (n + 1)

end

end A365428.P8935485365381648275

namespace A365428

/-- `A126690(n+1)*A319448(n+1)` -/
def P8935485365381648275.Spec : Prop :=
  ∀ n, P8935485365381648275.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P8467950178899224135

`A129667(n+1)*A319448(n+1)`
-/

namespace A365428.P8467950178899224135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129667 (n + 1) * A319448 (n + 1)

end

end A365428.P8467950178899224135

namespace A365428

/-- `A129667(n+1)*A319448(n+1)` -/
def P8467950178899224135.Spec : Prop :=
  ∀ n, P8467950178899224135.a n = A365428 (n + 1)

end A365428

/-! ## A365428.P3396093882955911917

`A133639(n+1)*A319448(n+1)`
-/

namespace A365428.P3396093882955911917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133639 (n + 1) * A319448 (n + 1)

end

end A365428.P3396093882955911917

namespace A365428

/-- `A133639(n+1)*A319448(n+1)` -/
def P3396093882955911917.Spec : Prop :=
  ∀ n, P3396093882955911917.a n = A365428 (n + 1)

end A365428

/-!
# A365429: a(n) = 1 if the divisors of n increase by a factor of at most 2, otherwise 0.

The programs for A365429, there is no canonical definition to state claims against.
-/

/-! ## A365429.P8698858682398944416

`Δ[fp[A174973(n+1)]]`
-/

namespace A365429.P8698858682398944416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174973 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A365429.P8698858682398944416

/-! ## A365429.P967470865418075300

`char[fp[A392987(n+1)]]`
-/

namespace A365429.P967470865418075300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392987 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A365429.P967470865418075300

/-! ## A365429.P3289282903922473816

`floor(1/A237271(1+n))`
-/

namespace A365429.P3289282903922473816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A237271 (1 + n) : ℚ)⌋

end

end A365429.P3289282903922473816

/-! ## A365429.P59042747445285248

`floor(1/A379379(1+n))`
-/

namespace A365429.P59042747445285248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A379379 (1 + n) : ℚ)⌋

end

end A365429.P59042747445285248

/-! ## A365429.P5853866593259049132

`round(1/A379379(n+1))`
-/

namespace A365429.P5853866593259049132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A379379 (n + 1) : ℚ))

end

end A365429.P5853866593259049132

/-! ## A365429.P16883098823003224725

`A237271(n+1)!%2`
-/

namespace A365429.P16883098823003224725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A237271 (n + 1)).toNat % 2

end

end A365429.P16883098823003224725

/-! ## A365429.P14242390548923874993

`char[A174973(1+n)-1]`
-/

namespace A365429.P14242390548923874993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174973 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A365429.P14242390548923874993

/-! ## A365429.P10146987149997026592

`C(2, A237271(round(sqrt(n²+n+1)))+1)`
-/

namespace A365429.P10146987149997026592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A237271 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + (n + 1) : ℝ))).toNat + 1).toNat

end

end A365429.P10146987149997026592

/-! ## A365429.P7828898641954539430

`A347950(n+1)*A379968(n+1)`
-/

namespace A365429.P7828898641954539430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347950 (n + 1) * A379968 (n + 1)

end

end A365429.P7828898641954539430

/-! ## A365429.P5531331448907405739

`A379968(n+1)-A379968(n+1)*A379969(n+1)`
-/

namespace A365429.P5531331448907405739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379968 (n + 1) - A379968 (n + 1) * A379969 (n + 1)

end

end A365429.P5531331448907405739

/-! ## A365429.P4839257833377058871

`A019590(A379379(n+1))`
-/

namespace A365429.P4839257833377058871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (A379379 (n + 1)).toNat

end

end A365429.P4839257833377058871

/-! ## A365429.P9577315462355090499

`A244971(1+n)%2`
-/

namespace A365429.P9577315462355090499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A244971 (1 + n)) 2

end

end A365429.P9577315462355090499

/-! ## A365429.P15598927735294706128

`and(1, A244971(n+1))`
-/

namespace A365429.P15598927735294706128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A244971 (n + 1))

end

end A365429.P15598927735294706128

/-! ## A365429.P2840600553022365032

`A000035(A244971(n+1))`
-/

namespace A365429.P2840600553022365032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A244971 (n + 1)).toNat

end

end A365429.P2840600553022365032

/-! ## A365429.P3399084323942654777

`A000007(A340502(n+1))`
-/

namespace A365429.P3399084323942654777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A340502 (n + 1)).toNat

end

end A365429.P3399084323942654777

/-! ## A365429.P2265536881303196264

`A379968(A013636(n+1))`
-/

namespace A365429.P2265536881303196264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379968 (A013636 (n + 1)).toNat

end

end A365429.P2265536881303196264

/-! ## A365429.P5403604958876453496

`A379969(A004928(n+1))`
-/

namespace A365429.P5403604958876453496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379969 (A004928 (n + 1)).toNat

end

end A365429.P5403604958876453496

/-! ## A365429.P4163689096701787317

`A135528(A217579(n+1))`
-/

namespace A365429.P4163689096701787317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (A217579 (n + 1)).toNat

end

end A365429.P4163689096701787317

/-!
# A365430: a(n) = A156552(gcd(n, A005940(n))), and A156552 is the inverse of offset-0 version of Doudna-sequence A005940.

The programs for A365430, the canonical program `A365430.P6777762668441141632` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365430 has offset 1).

The definition of A365430 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365430.P1354219882067331735

`A156552(A364500(n+1))`
-/

namespace A365430.P1354219882067331735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (A364500 (n + 1)).toNat

end

end A365430.P1354219882067331735

namespace A365430

/-- `A156552(A364500(n+1))` -/
def P1354219882067331735.Spec : Prop :=
  ∀ n, P1354219882067331735.a n = A365430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1354219882067331735.correct : P1354219882067331735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A365430] [A365430.P1354219882067331735.a, A365430.P6777762668441141632.a] [A005940, A005940.P5942875842694471387.a, A156552, A156552.P8999755264744801691.a, A364500, A364500.P4741976009625240050.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A122111, A122111.P18124015185857335041.a, A253563, A253563.P8520361847049590329.a, A003557, A003557.P6364735403900941810.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A057335, A057335.P1378643245781663048.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A087207, A087207.P11502774318173954539.a, A105560, A105560.P10934841406439867276.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000120, A000120.P2816527436160941581.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008578, A008578.P3639467937083264764.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a]

end A365430

/-! ## A365430.P6777762668441141632

`A156552(gcd(n+1, A005940(n+1)))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365430

/-- `A156552(gcd(n+1, A005940(n+1)))` -/
def P6777762668441141632.Spec : Prop :=
  ∀ n, P6777762668441141632.a n = A365430 (n + 1)

theorem P6777762668441141632.correct : P6777762668441141632.Spec := by
  intro n
  simp only [A365430, Nat.add_sub_cancel]

end A365430

/-!
# A365431: Lexicographically earliest infinite sequence such that a(i) = a(j) => A364502(i) = A364502(j) for all i, j >= 1, where A364502(n) is the denominator of n / A005940(n).

The programs for A365431, there is no canonical definition to state claims against.
-/

/-! ## A365431.P15549157967205119411

`A364384(A000213(floor(n/(xor(n, n+1)+1))))`
-/

namespace A365431.P15549157967205119411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364384 (A000213 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat).toNat

end

end A365431.P15549157967205119411

/-! ## A365431.P7279833949887343771

`gcd(A000005(n+4), A393716(A000010(2*n+3)))`
-/

namespace A365431.P7279833949887343771
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 4)) (A393716 (A000010 (2 * n + 3)).toNat)

end

end A365431.P7279833949887343771

/-! ## A365431.P8563464629950782451

`A279387(A112686(2*(n+1))+2)`
-/

namespace A365431.P8563464629950782451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279387 (A112686 (2 * (n + 1)) + 2).toNat

end

end A365431.P8563464629950782451

/-! ## A365431.P11937407914768687376

`A000120(A242783(floor(n/2^val(n+1, 2))))`
-/

namespace A365431.P11937407914768687376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A242783 ⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋.toNat).toNat

end

end A365431.P11937407914768687376

/-!
# A365432: a(n) = A156552(A364502(n)), where A364502(n) = A005940(n) / gcd(n, A005940(n)), and A156552 is the inverse of offset-0 version of Doudna-sequence A005940.

The programs for A365432, the canonical program `A365432.P18315931064286019973` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365432 has offset 1).

The definition of A365432 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365432.P18315931064286019973

`A156552(A364502(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365432

/-- `A156552(A364502(n+1))` -/
def P18315931064286019973.Spec : Prop :=
  ∀ n, P18315931064286019973.a n = A365432 (n + 1)

theorem P18315931064286019973.correct : P18315931064286019973.Spec := by
  intro n
  simp only [A365432, Nat.add_sub_cancel]

end A365432

/-! ## A365432.P1587070983716289648

`A005941(A364502(2*(n+1)))-1`
-/

namespace A365432.P1587070983716289648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005941 (A364502 (2 * (n + 1))).toNat - 1

end

end A365432.P1587070983716289648

namespace A365432

/-- `A005941(A364502(2*(n+1)))-1` -/
def P1587070983716289648.Spec : Prop :=
  ∀ n, P1587070983716289648.a n = A365432 (n + 1)

end A365432

/-! ## A365432.P6917982158593503158

`A005941(A364501(n+1)+A364499(n+1)/A364500(n+1))-1`
-/

namespace A365432.P6917982158593503158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005941 (SequenceMachineLib.roundAway ((A364501 (n + 1) : ℚ) + (A364499 (n + 1) : ℚ) / (A364500 (n + 1) : ℚ))).toNat - 1

end

end A365432.P6917982158593503158

namespace A365432

/-- `A005941(A364501(n+1)+A364499(n+1)/A364500(n+1))-1` -/
def P6917982158593503158.Spec : Prop :=
  ∀ n, P6917982158593503158.a n = A365432 (n + 1)

end A365432

/-!
# A365433: Height of the ziggurat of order n described in A347186.

The programs for A365433, there is no canonical definition to state claims against.
-/

/-! ## A365433.P16262302050124650728

`or(A034555(2*(n+2)), A365195(A187829(n+1)))`
-/

namespace A365433.P16262302050124650728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A034555 (2 * (n + 2))) (A365195 (A187829 (n + 1)).toNat)

end

end A365433.P16262302050124650728

/-!
# A365435: Position of A002110(n) in A005117.

The programs for A365435, the canonical program `A365435.P6721304325586253278` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365435 has offset 0).

The definition of A365435 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365435.P6721304325586253278

`A158341(n)+1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A365435

/-- `A158341(n)+1` -/
def P6721304325586253278.Spec : Prop :=
  ∀ n, P6721304325586253278.a n = A365435 n

theorem P6721304325586253278.correct : P6721304325586253278.Spec := by
  intro n
  simp only [A365435]

end A365435

/-! ## A365435.P528321122703001901

`1-A057428(n)*A158341(n)`
-/

namespace A365435.P528321122703001901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057428 n * A158341 n

end

end A365435.P528321122703001901

namespace A365435

/-- `1-A057428(n)*A158341(n)` -/
def P528321122703001901.Spec : Prop :=
  ∀ n, P528321122703001901.a n = A365435 n

end A365435

/-! ## A365435.P5672357312442438883

`A002110(n)-(A380403(n)+A380402(n))`
-/

namespace A365435.P5672357312442438883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - (A380403 n + A380402 n)

end

end A365435.P5672357312442438883

namespace A365435

/-- `A002110(n)-(A380403(n)+A380402(n))` -/
def P5672357312442438883.Spec : Prop :=
  ∀ n, P5672357312442438883.a n = A365435 n

end A365435

/-! ## A365435.P5863057669497888305

`A246353(2^n-1)`
-/

namespace A365435.P5863057669497888305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246353 (2 ^ n - 1)

end

end A365435.P5863057669497888305

namespace A365435

/-- `A246353(2^n-1)` -/
def P5863057669497888305.Spec : Prop :=
  ∀ n, P5863057669497888305.a n = A365435 n

end A365435

/-! ## A365435.P3237110904648086473

`A064273(2^n-1)+1`
-/

namespace A365435.P3237110904648086473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064273 (2 ^ n - 1) + 1

end

end A365435.P3237110904648086473

namespace A365435

/-- `A064273(2^n-1)+1` -/
def P3237110904648086473.Spec : Prop :=
  ∀ n, P3237110904648086473.a n = A365435 n

end A365435

/-!
# A365437: Number of ways of placing n non-attacking queens on an n X n board, with no three queens in a straight line.

The programs for A365437, there is no canonical definition to state claims against.
-/

/-! ## A365437.P17678337997506597218

`and(A000005(A022558(n)), A022572(n))`
-/

namespace A365437.P17678337997506597218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (A022558 n).toNat) (A022572 n)

end

end A365437.P17678337997506597218

/-! ## A365437.P711179833644893777

`and(A064481(A001168(n)), A121428(n))`
-/

namespace A365437.P711179833644893777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A064481 (A001168 n).toNat) (A121428 n)

end

end A365437.P711179833644893777

/-! ## A365437.P9466246544617838494

`and(A007631(n), A250120(A049606(n)))`
-/

namespace A365437.P9466246544617838494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007631 n) (A250120 (A049606 n).toNat)

end

end A365437.P9466246544617838494

/-! ## A365437.P9609692752958970159

`and(A220084(n), A220102(A000602(n)))`
-/

namespace A365437.P9609692752958970159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A220084 n) (A220102 (A000602 n).toNat)

end

end A365437.P9609692752958970159

/-! ## A365437.P16296789579622946565

`and(A002635(A229046(n)), A229046(n))`
-/

namespace A365437.P16296789579622946565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002635 (A229046 n).toNat) (A229046 n)

end

end A365437.P16296789579622946565

/-!
# A365438: E.g.f. satisfies A(x) = 1 - log(1 - x*A(x)^2)/A(x).

The programs for A365438, there is no canonical definition to state claims against.
-/

/-! ## A365438.P14900465831875856670

`A003188(A360582(n)*A374689(n))`
-/

namespace A365438.P14900465831875856670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A360582 n * A374689 n).toNat

end

end A365438.P14900465831875856670

/-!
# A365439: a(n) = Sum_{k=1..n} binomial(floor(n/k)+4,5).

The programs for A365439, the canonical program `A365439.P7240428082187470014` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365439 has offset 1).

The definition of A365439 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/(#+1))+4, 5)]` (program `A365439.P7240428082187470014`, by `A365439.P7240428082187470014.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A365439.P12833997707315348155

`(A064604(n+1)+6*A064603(n+1)+11*A064602(n+1)+6*A024916(n+1))/24`
-/

namespace A365439.P12833997707315348155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064604 (n + 1) + 6 * A064603 (n + 1) + 11 * A064602 (n + 1) + 6 * A024916 (n + 1) : ℚ) / 24

end

end A365439.P12833997707315348155

namespace A365439

/-- `(A064604(n+1)+6*A064603(n+1)+11*A064602(n+1)+6*A024916(n+1))/24` -/
def P12833997707315348155.Spec : Prop :=
  ∀ n, P12833997707315348155.a n = (A365439 (n + 1) : ℚ)

end A365439

/-! ## A365439.P7240428082187470014

`∑{#}[n, C(floor((n+1)/(#+1))+4, 5)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365439

/-- `∑{#}[n, C(floor((n+1)/(#+1))+4, 5)]` -/
def P7240428082187470014.Spec : Prop :=
  ∀ n, (P7240428082187470014.a n : ℤ) = A365439 (n + 1)

theorem P7240428082187470014.correct : P7240428082187470014.Spec := by
  intro n
  simp only [A365439, Nat.add_sub_cancel]

end A365439

/-! ## A365439.P7002397586699724334

`∑[∑{d}[1+n, C(#+3, 4)]]`
-/

namespace A365439.P7002397586699724334
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.choose (d + 3) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P7002397586699724334

namespace A365439

/-- `∑[∑{d}[1+n, C(#+3, 4)]]` -/
def P7002397586699724334.Spec : Prop :=
  ∀ n, (P7002397586699724334.a n : ℤ) = A365439 (n + 1)

end A365439

/-! ## A365439.P6688928471773078945

`∑{d}[n+1, C(#+3, 4)]+a(n-1)` with `a(0)=1`
-/

namespace A365439.P6688928471773078945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose (d + 3) 4 + a (n - 1)

end

end A365439.P6688928471773078945

namespace A365439

/-- `∑{d}[n+1, C(#+3, 4)]+a(n-1)` -/
def P6688928471773078945.Spec : Prop :=
  ∀ n, (P6688928471773078945.a n : ℤ) = A365439 (n + 1)

end A365439

/-! ## A365439.P17982879096171166880

`∑[A073570(1+n)]`
-/

namespace A365439.P17982879096171166880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073570 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P17982879096171166880

namespace A365439

/-- `∑[A073570(1+n)]` -/
def P17982879096171166880.Spec : Prop :=
  ∀ n, P17982879096171166880.a n = A365439 (n + 1)

end A365439

/-! ## A365439.P15515800475675602859

`A073570(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A365439.P15515800475675602859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A073570 (n + 1) + a (n - 1)

end

end A365439.P15515800475675602859

namespace A365439

/-- `A073570(n+1)+a(n-1)` -/
def P15515800475675602859.Spec : Prop :=
  ∀ n, P15515800475675602859.a n = A365439 (n + 1)

end A365439

/-! ## A365439.P11597134495608042944

`∑[A363695(n+1)-∑{d}[n+1, (#+1)*(#+2)*(#+3)/6]]`
-/

namespace A365439.P11597134495608042944
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A363695 (n + 1) : ℚ) - ∑ d ∈ Nat.divisors (f2 n), ((d + 1) * (d + 2) * (d + 3) : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P11597134495608042944

namespace A365439

/-- `∑[A363695(n+1)-∑{d}[n+1, (#+1)*(#+2)*(#+3)/6]]` -/
def P11597134495608042944.Spec : Prop :=
  ∀ n, P11597134495608042944.a n = (A365439 (n + 1) : ℚ)

end A365439

/-! ## A365439.P11093213258233667210

`∑[A363695(n+1)-A116963(n+1)]`
-/

namespace A365439.P11093213258233667210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363695 (n + 1) - A116963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P11093213258233667210

namespace A365439

/-- `∑[A363695(n+1)-A116963(n+1)]` -/
def P11093213258233667210.Spec : Prop :=
  ∀ n, P11093213258233667210.a n = A365439 (n + 1)

end A365439

/-! ## A365439.P741710133763419448

`∑[A363695(n+1)-4/(n+1)*A343545(n+1)]`
-/

namespace A365439.P741710133763419448
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A363695 (n + 1) : ℚ) - 4 / (n + 1 : ℚ) * (A343545 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P741710133763419448

namespace A365439

/-- `∑[A363695(n+1)-4/(n+1)*A343545(n+1)]` -/
def P741710133763419448.Spec : Prop :=
  ∀ n, P741710133763419448.a n = (A365439 (n + 1) : ℚ)

end A365439

/-! ## A365439.P492052478240020511

`∑[A363695(n+1)-(A363628(n+1)+A059358(n+1))]`
-/

namespace A365439.P492052478240020511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363695 (n + 1) - (A363628 (n + 1) + A059358 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P492052478240020511

namespace A365439

/-- `∑[A363695(n+1)-(A363628(n+1)+A059358(n+1))]` -/
def P492052478240020511.Spec : Prop :=
  ∀ n, P492052478240020511.a n = A365439 (n + 1)

end A365439

/-! ## A365439.P11469317313464544164

`∑[∑{d}[1+n, A000332(#+3)]]`
-/

namespace A365439.P11469317313464544164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000332 (d + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365439.P11469317313464544164

namespace A365439

/-- `∑[∑{d}[1+n, A000332(#+3)]]` -/
def P11469317313464544164.Spec : Prop :=
  ∀ n, P11469317313464544164.a n = A365439 (n + 1)

end A365439

/-!
# A365441: Number of partitions of [2n] whose block maxima sum to 3n.

The programs for A365441, there is no canonical definition to state claims against.
-/

/-! ## A365441.P16096749383342266249

`A368675(n)+A131577(n)`
-/

namespace A365441.P16096749383342266249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368675 n + A131577 n

end

end A365441.P16096749383342266249

/-! ## A365441.P1149809534954050481

`A368675(n)+Δ[A011782(n)]`
-/

namespace A365441.P1149809534954050481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368675 n + (f1 (n + 1) - f1 n)

end

end A365441.P1149809534954050481

/-! ## A365441.P5404307038427264350

`A368675(round(sqrt(n²+1)))+A011782(n)`
-/

namespace A365441.P5404307038427264350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368675 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + A011782 n

end

end A365441.P5404307038427264350

/-! ## A365441.P1180777982207840709

`A367955(A180415(n+1))`
-/

namespace A365441.P1180777982207840709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367955 (A180415 (n + 1)).toNat

end

end A365441.P1180777982207840709

/-! ## A365441.P6244753286540287774

`A367955(A177787(n+1))`
-/

namespace A365441.P6244753286540287774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367955 (A177787 (n + 1)).toNat

end

end A365441.P6244753286540287774

/-!
# A365442: Partial sums of A365412.

The programs for A365442, the canonical program `A365442.P7567001428461738388` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365442 has offset 0).

The definition of A365442 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365442.P7567001428461738388

`∑[∑{d}[2+6*n, #]]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365442

/-- `∑[∑{d}[2+6*n, #]]` -/
def P7567001428461738388.Spec : Prop :=
  ∀ n, (P7567001428461738388.a n : ℤ) = A365442 n

theorem P7567001428461738388.correct : P7567001428461738388.Spec := by
  intro n
  simp only [A365442]

end A365442

/-! ## A365442.P3017470163102003039

`∑{d}[2+6*n, #]+a(n-1)` with `a(0)=3`
-/

namespace A365442.P3017470163102003039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 6 * n

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  ∑ d ∈ Nat.divisors (f1 n), d + a (n - 1)

end

end A365442.P3017470163102003039

namespace A365442

/-- `∑{d}[2+6*n, #]+a(n-1)` -/
def P3017470163102003039.Spec : Prop :=
  ∀ n, (P3017470163102003039.a n : ℤ) = A365442 n

end A365442

/-! ## A365442.P2297827176228568103

`∑[A365412(n)]`
-/

namespace A365442.P2297827176228568103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P2297827176228568103

namespace A365442

/-- `∑[A365412(n)]` -/
def P2297827176228568103.Spec : Prop :=
  ∀ n, P2297827176228568103.a n = A365442 n

/-- Found by the tactic `unfold_references`. -/
theorem P2297827176228568103.correct : P2297827176228568103.Spec := by
  sequence_tactic Tactics.unfold_references [A365442] [A365442.P2297827176228568103.f1, A365442.P2297827176228568103.a, A365442.P7567001428461738388.f2, A365442.P7567001428461738388.f1, A365442.P7567001428461738388.a] [A365412, A365412.P2623690394463438513.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A365442

/-! ## A365442.P3474975861374776879

`∑[3*A033686(2*n)]`
-/

namespace A365442.P3474975861374776879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A033686 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P3474975861374776879

namespace A365442

/-- `∑[3*A033686(2*n)]` -/
def P3474975861374776879.Spec : Prop :=
  ∀ n, P3474975861374776879.a n = A365442 n

end A365442

/-! ## A365442.P390027147853583822

`∑[A000203(A016957(n)-2)]`
-/

namespace A365442.P390027147853583822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A016957 n - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P390027147853583822

namespace A365442

/-- `∑[A000203(A016957(n)-2)]` -/
def P390027147853583822.Spec : Prop :=
  ∀ n, P390027147853583822.a n = A365442 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P390027147853583822.correct : P390027147853583822.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365442] [A365442.P390027147853583822.f1, A365442.P390027147853583822.a, A365442.P7567001428461738388.f2, A365442.P7567001428461738388.f1, A365442.P7567001428461738388.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A016957, A016957.P9941618694539595759.a]

end A365442

/-! ## A365442.P1225082052678324596

`∑[A000203(2*A016777(n))]`
-/

namespace A365442.P1225082052678324596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * A016777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P1225082052678324596

namespace A365442

/-- `∑[A000203(2*A016777(n))]` -/
def P1225082052678324596.Spec : Prop :=
  ∀ n, P1225082052678324596.a n = A365442 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1225082052678324596.correct : P1225082052678324596.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365442] [A365442.P1225082052678324596.f1, A365442.P1225082052678324596.a, A365442.P7567001428461738388.f2, A365442.P7567001428461738388.f1, A365442.P7567001428461738388.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A016777, A016777.P9931792138852554157.a]

end A365442

/-! ## A365442.P13688495144204532871

`∑[A062731(1+3*n)]`
-/

namespace A365442.P13688495144204532871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (1 + 3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P13688495144204532871

namespace A365442

/-- `∑[A062731(1+3*n)]` -/
def P13688495144204532871.Spec : Prop :=
  ∀ n, P13688495144204532871.a n = A365442 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13688495144204532871.correct : P13688495144204532871.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365442] [A365442.P13688495144204532871.f1, A365442.P13688495144204532871.a, A365442.P7567001428461738388.f2, A365442.P7567001428461738388.f1, A365442.P7567001428461738388.a] [A062731, A062731.P15391118010266102110.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A054785, A054785.P16543829673478475701.a]

end A365442

/-! ## A365442.P18178477944047707588

`∑[A144615(2*n)]`
-/

namespace A365442.P18178477944047707588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144615 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365442.P18178477944047707588

namespace A365442

/-- `∑[A144615(2*n)]` -/
def P18178477944047707588.Spec : Prop :=
  ∀ n, P18178477944047707588.a n = A365442 n

/-- Found by the tactic `unfold_references`. -/
theorem P18178477944047707588.correct : P18178477944047707588.Spec := by
  sequence_tactic Tactics.unfold_references [A365442] [A365442.P18178477944047707588.f1, A365442.P18178477944047707588.a, A365442.P7567001428461738388.f2, A365442.P7567001428461738388.f1, A365442.P7567001428461738388.a] [A144615, A144615.P1433595682718935894.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A365442

/-!
# A365444: Partial sums of A365414.

The programs for A365444, the canonical program `A365444.P4882751285499131312` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365444 has offset 0).

The definition of A365444 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365444.P4882751285499131312

`∑[∑{d}[4+6*n, #]]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365444

/-- `∑[∑{d}[4+6*n, #]]` -/
def P4882751285499131312.Spec : Prop :=
  ∀ n, (P4882751285499131312.a n : ℤ) = A365444 n

theorem P4882751285499131312.correct : P4882751285499131312.Spec := by
  intro n
  simp only [A365444]

end A365444

/-! ## A365444.P7437073952631327133

`∑[A365414(n)]`
-/

namespace A365444.P7437073952631327133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365414 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365444.P7437073952631327133

namespace A365444

/-- `∑[A365414(n)]` -/
def P7437073952631327133.Spec : Prop :=
  ∀ n, P7437073952631327133.a n = A365444 n

/-- Found by the tactic `unfold_references`. -/
theorem P7437073952631327133.correct : P7437073952631327133.Spec := by
  sequence_tactic Tactics.unfold_references [A365444] [A365444.P7437073952631327133.f1, A365444.P7437073952631327133.a, A365444.P4882751285499131312.f2, A365444.P4882751285499131312.f1, A365444.P4882751285499131312.a] [A365414, A365414.P5972711009261170404.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a] {features := []}

end A365444

/-! ## A365444.P10160664838059957592

`∑[A000203(4+6*n)]`
-/

namespace A365444.P10160664838059957592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (4 + 6 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365444.P10160664838059957592

namespace A365444

/-- `∑[A000203(4+6*n)]` -/
def P10160664838059957592.Spec : Prop :=
  ∀ n, P10160664838059957592.a n = A365444 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10160664838059957592.correct : P10160664838059957592.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365444] [A365444.P10160664838059957592.f1, A365444.P10160664838059957592.a, A365444.P4882751285499131312.f2, A365444.P4882751285499131312.f1, A365444.P4882751285499131312.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A365444

/-! ## A365444.P15382284467938314228

`∑[A062731(2+3*n)]`
-/

namespace A365444.P15382284467938314228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (2 + 3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365444.P15382284467938314228

namespace A365444

/-- `∑[A062731(2+3*n)]` -/
def P15382284467938314228.Spec : Prop :=
  ∀ n, P15382284467938314228.a n = A365444 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15382284467938314228.correct : P15382284467938314228.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365444] [A365444.P15382284467938314228.f1, A365444.P15382284467938314228.a, A365444.P4882751285499131312.f2, A365444.P4882751285499131312.f1, A365444.P4882751285499131312.a] [A062731, A062731.P15391118010266102110.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A054785, A054785.P16543829673478475701.a]

end A365444

/-! ## A365444.P7507371226789935697

`∑[A144614(Δ[n²])]`
-/

namespace A365444.P7507371226789935697
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144614 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365444.P7507371226789935697

namespace A365444

/-- `∑[A144614(Δ[n²])]` -/
def P7507371226789935697.Spec : Prop :=
  ∀ n, P7507371226789935697.a n = A365444 n

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7507371226789935697.correct : P7507371226789935697.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365444] [A365444.P7507371226789935697.f2, A365444.P7507371226789935697.f1, A365444.P7507371226789935697.a, A365444.P4882751285499131312.f2, A365444.P4882751285499131312.f1, A365444.P4882751285499131312.a] [A144614, A144614.P18308185026346886960.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A365444

/-! ## A365444.P10876128133070816110

`∑[A224613(3*n+2)/4]`
-/

namespace A365444.P10876128133070816110
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224613 (3 * n + 2) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365444.P10876128133070816110

namespace A365444

/-- `∑[A224613(3*n+2)/4]` -/
def P10876128133070816110.Spec : Prop :=
  ∀ n, P10876128133070816110.a n = (A365444 n : ℚ)

end A365444

/-!
# A365446: Partial sums of A224613.

The programs for A365446, the canonical program `A365446.P6104455528243743305` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365446 has offset 1).

The definition of A365446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365446.P6104455528243743305

`∑[∑{d}[6*(1+n), #]]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365446

/-- `∑[∑{d}[6*(1+n), #]]` -/
def P6104455528243743305.Spec : Prop :=
  ∀ n, (P6104455528243743305.a n : ℤ) = A365446 (n + 1)

theorem P6104455528243743305.correct : P6104455528243743305.Spec := by
  intro n
  simp only [A365446, Nat.add_sub_cancel]

end A365446

/-! ## A365446.P14164484815036883467

`∑[A224613(1+n)]`
-/

namespace A365446.P14164484815036883467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224613 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365446.P14164484815036883467

namespace A365446

/-- `∑[A224613(1+n)]` -/
def P14164484815036883467.Spec : Prop :=
  ∀ n, P14164484815036883467.a n = A365446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14164484815036883467.correct : P14164484815036883467.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365446] [A365446.P14164484815036883467.f1, A365446.P14164484815036883467.a, A365446.P6104455528243743305.f2, A365446.P6104455528243743305.f1, A365446.P6104455528243743305.a] [A224613, A224613.P5083964264052453916.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A365446

/-! ## A365446.P11020288319546515542

`∑[A000203((1+n)*6)]`
-/

namespace A365446.P11020288319546515542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 ((1 + n) * 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365446.P11020288319546515542

namespace A365446

/-- `∑[A000203((1+n)*6)]` -/
def P11020288319546515542.Spec : Prop :=
  ∀ n, P11020288319546515542.a n = A365446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11020288319546515542.correct : P11020288319546515542.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365446] [A365446.P11020288319546515542.f1, A365446.P11020288319546515542.a, A365446.P6104455528243743305.f2, A365446.P6104455528243743305.f1, A365446.P6104455528243743305.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A365446

/-! ## A365446.P17901906144777508694

`∑[A062731(3*(n+1))]`
-/

namespace A365446.P17901906144777508694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365446.P17901906144777508694

namespace A365446

/-- `∑[A062731(3*(n+1))]` -/
def P17901906144777508694.Spec : Prop :=
  ∀ n, P17901906144777508694.a n = A365446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17901906144777508694.correct : P17901906144777508694.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365446] [A365446.P17901906144777508694.f1, A365446.P17901906144777508694.a, A365446.P6104455528243743305.f2, A365446.P6104455528243743305.f1, A365446.P6104455528243743305.a] [A062731, A062731.P15391118010266102110.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A054785, A054785.P16543829673478475701.a]

end A365446

/-! ## A365446.P3310592733543189135

`∑[A144613(2*(n+1))]`
-/

namespace A365446.P3310592733543189135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144613 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365446.P3310592733543189135

namespace A365446

/-- `∑[A144613(2*(n+1))]` -/
def P3310592733543189135.Spec : Prop :=
  ∀ n, P3310592733543189135.a n = A365446 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3310592733543189135.correct : P3310592733543189135.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A365446] [A365446.P3310592733543189135.f1, A365446.P3310592733543189135.a, A365446.P6104455528243743305.f2, A365446.P6104455528243743305.f1, A365446.P6104455528243743305.a] [A144613, A144613.P4002945584050852539.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A365446

/-!
# A365451: Odd composite numbers k such that A349494(k) = A000120(k).

The programs for A365451, there is no canonical definition to state claims against.
-/

/-! ## A365451.P14857492512455842836

`∩[A110978(n), A359080(n+1)]`
-/

namespace A365451.P14857492512455842836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110978 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365451.P14857492512455842836

/-! ## A365451.P2399236387936345935

`∩[A102553(n+1), A177713(n+1)]`
-/

namespace A365451.P2399236387936345935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102553 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365451.P2399236387936345935

/-! ## A365451.P9675558526639435373

`∩[A102553(n+1), A180366(n+1)]`
-/

namespace A365451.P9675558526639435373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102553 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365451.P9675558526639435373

/-! ## A365451.P12876493661629981953

`∩[A102553(n+1), A392498(n+1)]`
-/

namespace A365451.P12876493661629981953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102553 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392498 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365451.P12876493661629981953

/-! ## A365451.P16745087141146098086

`∩[A177713(n+1), A359080(n+1)]`
-/

namespace A365451.P16745087141146098086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177713 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365451.P16745087141146098086

/-!
# A365452: Largest number whose digits, in some base, sum to n and include no zeros.

The programs for A365452, there is no canonical definition to state claims against.
-/

/-! ## A365452.P8665824084821644943

`A028310(A071913(n+1)-(floor(A071913(n+1)/6)+1))`
-/

namespace A365452.P8665824084821644943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A071913 (n + 1) - (⌊(A071913 (n + 1) : ℚ) / 6⌋ + 1)).toNat

end

end A365452.P8665824084821644943

/-! ## A365452.P5647363147049510473

`A261104(∑[6^n])`
-/

namespace A365452.P5647363147049510473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A365452.P5647363147049510473

/-!
# A365454: a(n) = gcd(sigma(n), A156552(2*n)).

The programs for A365454, the canonical program `A365454.P3078564469572902487` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365454 has offset 1).

The definition of A365454 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365454.P9745075314461442265

`A000203(n+1)/A365455(n+1)`
-/

namespace A365454.P9745075314461442265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A365455 (n + 1) : ℚ)

end

end A365454.P9745075314461442265

namespace A365454

/-- `A000203(n+1)/A365455(n+1)` -/
def P9745075314461442265.Spec : Prop :=
  ∀ n, P9745075314461442265.a n = (A365454 (n + 1) : ℚ)

end A365454

/-! ## A365454.P3471026362294558736

`A156552(2*(n+1))/A365456(n+1)`
-/

namespace A365454.P3471026362294558736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156552 (2 * (n + 1)) : ℚ) / (A365456 (n + 1) : ℚ)

end

end A365454.P3471026362294558736

namespace A365454

/-- `A156552(2*(n+1))/A365456(n+1)` -/
def P3471026362294558736.Spec : Prop :=
  ∀ n, P3471026362294558736.a n = (A365454 (n + 1) : ℚ)

end A365454

/-! ## A365454.P3078564469572902487

`gcd(A000203(n+1), A156552(2*(n+1)))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365454

/-- `gcd(A000203(n+1), A156552(2*(n+1)))` -/
def P3078564469572902487.Spec : Prop :=
  ∀ n, (P3078564469572902487.a n : ℤ) = A365454 (n + 1)

theorem P3078564469572902487.correct : P3078564469572902487.Spec := by
  intro n
  simp only [A365454, Nat.add_sub_cancel]

end A365454

/-! ## A365454.P11227861803950740058

`gcd(A000203(n+1), A322993(A005843(n+1)))`
-/

namespace A365454.P11227861803950740058
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A322993 (A005843 (n + 1)).toNat)

end

end A365454.P11227861803950740058

namespace A365454

/-- `gcd(A000203(n+1), A322993(A005843(n+1)))` -/
def P11227861803950740058.Spec : Prop :=
  ∀ n, (P11227861803950740058.a n : ℤ) = A365454 (n + 1)

end A365454

/-! ## A365454.P13970690065739619103

`gcd(∑{d}[n+1, #], A156552(2*(n+1)))`
-/

namespace A365454.P13970690065739619103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A156552 (2 * (n + 1)))

end

end A365454.P13970690065739619103

namespace A365454

/-- `gcd(∑{d}[n+1, #], A156552(2*(n+1)))` -/
def P13970690065739619103.Spec : Prop :=
  ∀ n, (P13970690065739619103.a n : ℤ) = A365454 (n + 1)

end A365454

/-! ## A365454.P9153182191240824839

`gcd(A000203(n+1), A005941(A003961(n+1)))`
-/

namespace A365454.P9153182191240824839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A005941 (A003961 (n + 1)).toNat)

end

end A365454.P9153182191240824839

namespace A365454

/-- `gcd(A000203(n+1), A005941(A003961(n+1)))` -/
def P9153182191240824839.Spec : Prop :=
  ∀ n, (P9153182191240824839.a n : ℤ) = A365454 (n + 1)

end A365454

/-!
# A365455: a(n) = sigma(n) / gcd(sigma(n), A156552(2*n)).

The programs for A365455, the canonical program `A365455.P7995944567857351454` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365455 has offset 1).

The definition of A365455 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365455.P7995944567857351454

`A000203(n+1)/A365454(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365455

/-- `A000203(n+1)/A365454(n+1)` -/
def P7995944567857351454.Spec : Prop :=
  ∀ n, P7995944567857351454.a n = (A365455 (n + 1) : ℚ)

end A365455

/-! ## A365455.P14407106391780277390

`A000203(n+1)/gcd(A000203(n+1), A156552(2*(n+1)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365455.P14407106391780277390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (Int.gcd (A000203 (n + 1)) (A156552 (2 * (n + 1))) : ℚ)

end

end A365455.P14407106391780277390

namespace A365455

/-- `A000203(n+1)/gcd(A000203(n+1), A156552(2*(n+1)))` -/
def P14407106391780277390.Spec : Prop :=
  ∀ n, P14407106391780277390.a n = (A365455 (n + 1) : ℚ)

end A365455

/-! ## A365455.P4534682054963149280

`∑{d}[n+1, #]/A365454(n+1)`
-/

namespace A365455.P4534682054963149280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A365454 (n + 1) : ℚ)

end

end A365455.P4534682054963149280

namespace A365455

/-- `∑{d}[n+1, #]/A365454(n+1)` -/
def P4534682054963149280.Spec : Prop :=
  ∀ n, P4534682054963149280.a n = (A365455 (n + 1) : ℚ)

end A365455

/-! ## A365455.P1247456557170644580

`abs(Δ[A330725(n)])/A365454(n+1)`
-/

namespace A365455.P1247456557170644580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|f1 (n + 1) - f1 n| : ℚ) / (A365454 (n + 1) : ℚ)

end

end A365455.P1247456557170644580

namespace A365455

/-- `abs(Δ[A330725(n)])/A365454(n+1)` -/
def P1247456557170644580.Spec : Prop :=
  ∀ n, P1247456557170644580.a n = (A365455 (n + 1) : ℚ)

end A365455

/-! ## A365455.P13964568239924294482

`abs(A143348(n+1)/A365454(n+1))`
-/

namespace A365455.P13964568239924294482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A143348 (n + 1) : ℚ) / (A365454 (n + 1) : ℚ)|

end

end A365455.P13964568239924294482

namespace A365455

/-- `abs(A143348(n+1)/A365454(n+1))` -/
def P13964568239924294482.Spec : Prop :=
  ∀ n, P13964568239924294482.a n = (A365455 (n + 1) : ℚ)

end A365455

/-! ## A365455.P14546732467840261935

`sqrt(A072861(n+1))/A365454(n+1)`
-/

namespace A365455.P14546732467840261935
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) / (A365454 (n + 1) : ℝ)

end

end A365455.P14546732467840261935

namespace A365455

/-- `sqrt(A072861(n+1))/A365454(n+1)` -/
def P14546732467840261935.Spec : Prop :=
  ∀ n, P14546732467840261935.a n = (A365455 (n + 1) : ℝ)

end A365455

/-! ## A365455.P10949099771183355165

`(A039653(n+1)+1)/A365454(n+1)`
-/

namespace A365455.P10949099771183355165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039653 (n + 1) + 1 : ℚ) / (A365454 (n + 1) : ℚ)

end

end A365455.P10949099771183355165

namespace A365455

/-- `(A039653(n+1)+1)/A365454(n+1)` -/
def P10949099771183355165.Spec : Prop :=
  ∀ n, P10949099771183355165.a n = (A365455 (n + 1) : ℚ)

end A365455

/-!
# A365456: a(n) = A156552(2*n) / gcd(sigma(n), A156552(2*n)).

The programs for A365456, the canonical program `A365456.P15316815011431485056` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365456 has offset 1).

The definition of A365456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365456.P15316815011431485056

`A156552(2*(n+1))/A365454(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365456

/-- `A156552(2*(n+1))/A365454(n+1)` -/
def P15316815011431485056.Spec : Prop :=
  ∀ n, P15316815011431485056.a n = (A365456 (n + 1) : ℚ)

end A365456

/-! ## A365456.P6695494901253486181

`A156552(2*(n+1))/gcd(A000203(n+1), A156552(2*(n+1)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365456.P6695494901253486181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156552 (2 * (n + 1)) : ℚ) / (Int.gcd (A000203 (n + 1)) (A156552 (2 * (n + 1))) : ℚ)

end

end A365456.P6695494901253486181

namespace A365456

/-- `A156552(2*(n+1))/gcd(A000203(n+1), A156552(2*(n+1)))` -/
def P6695494901253486181.Spec : Prop :=
  ∀ n, P6695494901253486181.a n = (A365456 (n + 1) : ℚ)

end A365456

/-! ## A365456.P9804255805350824866

`A365457(A005941(n+1))`
-/

namespace A365456.P9804255805350824866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365457 (A005941 (n + 1)).toNat

end

end A365456.P9804255805350824866

namespace A365456

/-- `A365457(A005941(n+1))` -/
def P9804255805350824866.Spec : Prop :=
  ∀ n, P9804255805350824866.a n = A365456 (n + 1)

end A365456

/-!
# A365457: a(n) = A365456(A005940(n)), where A365456(n) = A156552(2*n) / gcd(sigma(n), A156552(2*n)), and A156552 is the inverse of offset-0 version of Doudna-sequence, A005940.

The programs for A365457, the canonical program `A365457.P13925812260677251012` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365457 has offset 1).

The definition of A365457 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365457.P14092550857378012302

`(2*(n+1)-1)/gcd(2*(n+1)-1, A324054(n))`
-/

namespace A365457.P14092550857378012302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - 1 : ℚ) / (Int.gcd ((2 * (n + 1) : ℤ) - 1) (A324054 n) : ℚ)

end

end A365457.P14092550857378012302

namespace A365457

/-- `(2*(n+1)-1)/gcd(2*(n+1)-1, A324054(n))` -/
def P14092550857378012302.Spec : Prop :=
  ∀ n, P14092550857378012302.a n = (A365457 (n + 1) : ℚ)

end A365457

/-! ## A365457.P13925812260677251012

`A365456(A005940(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A365457

/-- `A365456(A005940(n+1))` -/
def P13925812260677251012.Spec : Prop :=
  ∀ n, P13925812260677251012.a n = A365457 (n + 1)

theorem P13925812260677251012.correct : P13925812260677251012.Spec := by
  intro n
  simp only [A365457, Nat.add_sub_cancel]

end A365457

/-! ## A365457.P17927313989476627841

`lcm(Δ[n²], A324054(n))/A324054(n)`
-/

namespace A365457.P17927313989476627841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (A324054 n) : ℚ) / (A324054 n : ℚ)

end

end A365457.P17927313989476627841

namespace A365457

/-- `lcm(Δ[n²], A324054(n))/A324054(n)` -/
def P17927313989476627841.Spec : Prop :=
  ∀ n, P17927313989476627841.a n = (A365457 (n + 1) : ℚ)

end A365457

/-!
# A365458: The largest power of 3 that is less than or equal to n.

The programs for A365458, the canonical program `A365458.P9639048235391559016` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365458 has offset 1).

The definition of A365458 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365458.P9639048235391559016

`A000244(A062153(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A365458

/-- `A000244(A062153(n+1))` -/
def P9639048235391559016.Spec : Prop :=
  ∀ n, P9639048235391559016.a n = A365458 (n + 1)

theorem P9639048235391559016.correct : P9639048235391559016.Spec := by
  intro n
  simp only [A365458, Nat.add_sub_cancel]

end A365458

/-! ## A365458.P14439921249289476375

`3^fp[3^(n+1)-1]`
-/

namespace A365458.P14439921249289476375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A365458.P14439921249289476375

namespace A365458

/-- `3^fp[3^(n+1)-1]` -/
def P14439921249289476375.Spec : Prop :=
  ∀ n, (P14439921249289476375.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P3374941172448850342

`3^floor(log(1+n)/log(3))`
-/

namespace A365458.P3374941172448850342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (⌊Real.log (1 + n : ℝ) / Real.log (3 : ℝ)⌋ : ℤ)

end

end A365458.P3374941172448850342

namespace A365458

/-- `3^floor(log(1+n)/log(3))` -/
def P3374941172448850342.Spec : Prop :=
  ∀ n, P3374941172448850342.a n = (A365458 (n + 1) : ℚ)

end A365458

/-! ## A365458.P14183094372100855365

`3*a(floor((n-2)/3))` with `a(0)=1, a(1)=1`
-/

namespace A365458.P14183094372100855365
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * a ⌊((n : ℤ) - 2 : ℚ) / 3⌋.toNat

end

end A365458.P14183094372100855365

namespace A365458

/-- `3*a(floor((n-2)/3))` -/
def P14183094372100855365.Spec : Prop :=
  ∀ n, (P14183094372100855365.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P17902101593689635297

`floor(3^(∑[∏{p}[n+1, val(#, 3)]]-1))`
-/

namespace A365458.P17902101593689635297
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 : ℤ)⌋

end

end A365458.P17902101593689635297

namespace A365458

/-- `floor(3^(∑[∏{p}[n+1, val(#, 3)]]-1))` -/
def P17902101593689635297.Spec : Prop :=
  ∀ n, P17902101593689635297.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P6420552050832554796

`lt[1, floor(a(floor(n/3)))]-(n+1)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A365458.P6420552050832554796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 2] fun n f2 =>
  f2 ⌊(n : ℚ) / 3⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - (n + 1 : ℤ)

end

end A365458.P6420552050832554796

namespace A365458

/-- `lt[1, floor(a(floor(n/3)))]-(n+1)` -/
def P6420552050832554796.Spec : Prop :=
  ∀ n, P6420552050832554796.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P12611756471905681545

`lt[1, floor(a(floor(n/3)))]-1-n` with `a(0)=0, a(1)=0, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A365458.P12611756471905681545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2, 2] fun n f2 =>
  f2 ⌊(n : ℚ) / 3⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1 - (n : ℤ)

end

end A365458.P12611756471905681545

namespace A365458

/-- `lt[1, floor(a(floor(n/3)))]-1-n` -/
def P12611756471905681545.Spec : Prop :=
  ∀ n, P12611756471905681545.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P13740055821492200798

`∏[gcd(3, ceil((n+1)*∏{p}[n+1, #/(n+1)]))]`
-/

namespace A365458.P13740055821492200798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), (p : ℚ) / (n + 1 : ℚ))⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A365458.P13740055821492200798

namespace A365458

/-- `∏[gcd(3, ceil((n+1)*∏{p}[n+1, #/(n+1)]))]` -/
def P13740055821492200798.Spec : Prop :=
  ∀ n, (P13740055821492200798.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P12626473154960626518

`fp[fp[A117980(n)]]`
-/

namespace A365458.P12626473154960626518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117980 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A365458.P12626473154960626518

namespace A365458

/-- `fp[fp[A117980(n)]]` -/
def P12626473154960626518.Spec : Prop :=
  ∀ n, (P12626473154960626518.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P3032372104810933663

`fp[fp[A125562(n)]]`
-/

namespace A365458.P3032372104810933663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125562 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A365458.P3032372104810933663

namespace A365458

/-- `fp[fp[A125562(n)]]` -/
def P3032372104810933663.Spec : Prop :=
  ∀ n, (P3032372104810933663.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P13621571032609577154

`1-A365459(n+1)+n`
-/

namespace A365458.P13621571032609577154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A365459 (n + 1) + (n : ℤ)

end

end A365458.P13621571032609577154

namespace A365458

/-- `1-A365459(n+1)+n` -/
def P13621571032609577154.Spec : Prop :=
  ∀ n, P13621571032609577154.a n = A365458 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13621571032609577154.correct : P13621571032609577154.Spec := by
  sequence_tactic Tactics.unfold_references [A365458] [A365458.P13621571032609577154.a, A365458.P9639048235391559016.a] [A000244, A000244.P17162167222172810417.a, A062153, A062153.P7840962928244100057.a, A365459, A365459.P9893649784102911518.a] {features := []}

end A365458

/-! ## A365458.P4890501054605504466

`max(A038500(n+1), a(n-1))` with `a(0)=1`
-/

namespace A365458.P4890501054605504466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A038500 (n + 1)) (a (n - 1))

end

end A365458.P4890501054605504466

namespace A365458

/-- `max(A038500(n+1), a(n-1))` -/
def P4890501054605504466.Spec : Prop :=
  ∀ n, P4890501054605504466.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P11163455306258934615

`max(A278509(n+1), a(n-1))` with `a(0)=1`
-/

namespace A365458.P11163455306258934615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A278509 (n + 1)) (a (n - 1))

end

end A365458.P11163455306258934615

namespace A365458

/-- `max(A278509(n+1), a(n-1))` -/
def P11163455306258934615.Spec : Prop :=
  ∀ n, P11163455306258934615.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P8702253813479906562

`A132171(A004526(n))`
-/

namespace A365458.P8702253813479906562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132171 (A004526 n).toNat

end

end A365458.P8702253813479906562

namespace A365458

/-- `A132171(A004526(n))` -/
def P8702253813479906562.Spec : Prop :=
  ∀ n, P8702253813479906562.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P8361523265076878858

`A064235(A086161(n))`
-/

namespace A365458.P8361523265076878858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064235 (A086161 n).toNat

end

end A365458.P8361523265076878858

namespace A365458

/-- `A064235(A086161(n))` -/
def P8361523265076878858.Spec : Prop :=
  ∀ n, P8361523265076878858.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P7121091598249489046

`A108411(A329194(n+1))`
-/

namespace A365458.P7121091598249489046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (A329194 (n + 1)).toNat

end

end A365458.P7121091598249489046

namespace A365458

/-- `A108411(A329194(n+1))` -/
def P7121091598249489046.Spec : Prop :=
  ∀ n, P7121091598249489046.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P16607869830531333107

`A064235(n+2)/3`
-/

namespace A365458.P16607869830531333107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064235 (n + 2) : ℚ) / 3

end

end A365458.P16607869830531333107

namespace A365458

/-- `A064235(n+2)/3` -/
def P16607869830531333107.Spec : Prop :=
  ∀ n, P16607869830531333107.a n = (A365458 (n + 1) : ℚ)

end A365458

/-! ## A365458.P9521822025608763077

`A006166(A330740(n+1))`
-/

namespace A365458.P9521822025608763077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006166 (A330740 (n + 1)).toNat

end

end A365458.P9521822025608763077

namespace A365458

/-- `A006166(A330740(n+1))` -/
def P9521822025608763077.Spec : Prop :=
  ∀ n, P9521822025608763077.a n = A365458 (n + 1)

end A365458

/-! ## A365458.P10289505364549882792

`fp[fp[A190906(n+1)]]`
-/

namespace A365458.P10289505364549882792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190906 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A365458.P10289505364549882792

namespace A365458

/-- `fp[fp[A190906(n+1)]]` -/
def P10289505364549882792.Spec : Prop :=
  ∀ n, (P10289505364549882792.a n : ℤ) = A365458 (n + 1)

end A365458

/-! ## A365458.P12460568901752933474

`fp[fp[A278509(n+1)]]`
-/

namespace A365458.P12460568901752933474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278509 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A365458.P12460568901752933474

namespace A365458

/-- `fp[fp[A278509(n+1)]]` -/
def P12460568901752933474.Spec : Prop :=
  ∀ n, (P12460568901752933474.a n : ℤ) = A365458 (n + 1)

end A365458

/-!
# A365459: a(n) = n - the largest power of 3 that is less than or equal to n.

The programs for A365459, the canonical program `A365459.P9893649784102911518` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365459 has offset 1).

The definition of A365459 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365459.P9893649784102911518

`n+1-A365458(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A365459

/-- `n+1-A365458(n+1)` -/
def P9893649784102911518.Spec : Prop :=
  ∀ n, P9893649784102911518.a n = A365459 (n + 1)

theorem P9893649784102911518.correct : P9893649784102911518.Spec := by
  intro n
  simp only [A365459, Nat.add_sub_cancel]

end A365459

/-! ## A365459.P9945623476663127899

`1-3^floor(log(n+1)/log(3))+n`
-/

namespace A365459.P9945623476663127899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (3 : ℚ) ^ (⌊Real.log (n + 1 : ℝ) / Real.log (3 : ℝ)⌋ : ℤ) + (n : ℚ)

end

end A365459.P9945623476663127899

namespace A365459

/-- `1-3^floor(log(n+1)/log(3))+n` -/
def P9945623476663127899.Spec : Prop :=
  ∀ n, P9945623476663127899.a n = (A365459 (n + 1) : ℚ)

end A365459

/-! ## A365459.P17827139932864609102

`(a(n-1)+1)%(2*(a(n-1)-n))` with `a(0)=0`
-/

namespace A365459.P17827139932864609102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (a (n - 1) + 1) (2 * (a (n - 1) - (n : ℤ)))

end

end A365459.P17827139932864609102

namespace A365459

/-- `(a(n-1)+1)%(2*(a(n-1)-n))` -/
def P17827139932864609102.Spec : Prop :=
  ∀ n, P17827139932864609102.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P10940386175464109197

`(a(n-2)+2)%(a(a(n-2))-n)` with `a(0)=0, a(1)=1`
-/

namespace A365459.P10940386175464109197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.tmod (a (n - 2) + 2) (a (a (n - 2)).toNat - (n : ℤ))

end

end A365459.P10940386175464109197

namespace A365459

/-- `(a(n-2)+2)%(a(a(n-2))-n)` -/
def P10940386175464109197.Spec : Prop :=
  ∀ n, P10940386175464109197.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P2642035807154694081

`∑[A026137(A026195(n+1))-(n+1)]`
-/

namespace A365459.P2642035807154694081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026137 (A026195 (n + 1)).toNat - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365459.P2642035807154694081

namespace A365459

/-- `∑[A026137(A026195(n+1))-(n+1)]` -/
def P2642035807154694081.Spec : Prop :=
  ∀ n, P2642035807154694081.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P12700791330871733194

`floor(A337191(2*(1+n))/3)`
-/

namespace A365459.P12700791330871733194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A337191 (2 * (1 + n)) : ℚ) / 3⌋

end

end A365459.P12700791330871733194

namespace A365459

/-- `floor(A337191(2*(1+n))/3)` -/
def P12700791330871733194.Spec : Prop :=
  ∀ n, P12700791330871733194.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P4653544739029301518

`A255588(A257174(3*(n+1))-A255588(3*n+4))`
-/

namespace A365459.P4653544739029301518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (A257174 (3 * (n + 1)) - A255588 (3 * n + 4)).toNat

end

end A365459.P4653544739029301518

namespace A365459

/-- `A255588(A257174(3*(n+1))-A255588(3*n+4))` -/
def P4653544739029301518.Spec : Prop :=
  ∀ n, P4653544739029301518.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P12215263020241967234

`A020331(n+1)%A061579(A061579(3*n+4))`
-/

namespace A365459.P12215263020241967234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020331 (n + 1)) (A061579 (A061579 (3 * n + 4)).toNat)

end

end A365459.P12215263020241967234

namespace A365459

/-- `A020331(n+1)%A061579(A061579(3*n+4))` -/
def P12215263020241967234.Spec : Prop :=
  ∀ n, P12215263020241967234.a n = A365459 (n + 1)

end A365459

/-! ## A365459.P1780259666330570790

`∑[1-A046144(6*(n+1))]`
-/

namespace A365459.P1780259666330570790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A046144 (6 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A365459.P1780259666330570790

namespace A365459

/-- `∑[1-A046144(6*(n+1))]` -/
def P1780259666330570790.Spec : Prop :=
  ∀ n, P1780259666330570790.a n = A365459 (n + 1)

end A365459

/-!
# A365460: Number of distinct primorials in the greedy sum of primorials adding to A181821(n).

The programs for A365460, the canonical program `A365460.P8090352919153727838` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365460 has offset 1).

The definition of A365460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365460.P13401569083782956958

`A329040(A122111(n+1))`
-/

namespace A365460.P13401569083782956958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329040 (A122111 (n + 1)).toNat

end

end A365460.P13401569083782956958

namespace A365460

/-- `A329040(A122111(n+1))` -/
def P13401569083782956958.Spec : Prop :=
  ∀ n, P13401569083782956958.a n = A365460 (n + 1)

end A365460

/-! ## A365460.P8090352919153727838

`A267263(A181821(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365460

/-- `A267263(A181821(n+1))` -/
def P8090352919153727838.Spec : Prop :=
  ∀ n, P8090352919153727838.a n = A365460 (n + 1)

theorem P8090352919153727838.correct : P8090352919153727838.Spec := by
  intro n
  simp only [A365460, Nat.add_sub_cancel]

end A365460

/-! ## A365460.P17136323544842213170

`A342461(A253564(n+1))`
-/

namespace A365460.P17136323544842213170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342461 (A253564 (n + 1)).toNat

end

end A365460.P17136323544842213170

namespace A365460

/-- `A342461(A253564(n+1))` -/
def P17136323544842213170.Spec : Prop :=
  ∀ n, P17136323544842213170.a n = A365460 (n + 1)

end A365460

/-! ## A365460.P18185148206999156093

`A324117(∑{d}[n+(-2)^(n+1), #²%3])`
-/

namespace A365460.P18185148206999156093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + (-2) ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324117 (∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2 % 3)

end

end A365460.P18185148206999156093

namespace A365460

/-- `A324117(∑{d}[n+(-2)^(n+1), #²%3])` -/
def P18185148206999156093.Spec : Prop :=
  ∀ n, P18185148206999156093.a n = A365460 (n + 1)

end A365460

/-! ## A365460.P14006977948145064080

`A160520(A173937(n+1))`
-/

namespace A365460.P14006977948145064080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160520 (A173937 (n + 1)).toNat

end

end A365460.P14006977948145064080

namespace A365460

/-- `A160520(A173937(n+1))` -/
def P14006977948145064080.Spec : Prop :=
  ∀ n, P14006977948145064080.a n = A365460 (n + 1)

end A365460

/-!
# A365461: Sum of digits when A181821(n) is written in primorial base (A049345).

The programs for A365461, the canonical program `A365461.P18377989577747298524` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365461 has offset 1).

The definition of A365461 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A324888, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365461.P18377989577747298524

`A324888(A122111(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365461

/-- `A324888(A122111(n+1))` -/
def P18377989577747298524.Spec : Prop :=
  ∀ n, P18377989577747298524.a n = A365461 (n + 1)

theorem P18377989577747298524.correct : P18377989577747298524.Spec := by
  intro n
  simp only [A365461, Nat.add_sub_cancel]

end A365461

/-! ## A365461.P12269572025128780245

`A276150(A181821(n+1))`
-/

namespace A365461.P12269572025128780245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276150 (A181821 (n + 1)).toNat

end

end A365461.P12269572025128780245

namespace A365461

/-- `A276150(A181821(n+1))` -/
def P12269572025128780245.Spec : Prop :=
  ∀ n, P12269572025128780245.a n = A365461 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12269572025128780245.correct : P12269572025128780245.Spec := by
  sequence_tactic Tactics.offset_window_closers [A365461] [A365461.P12269572025128780245.a, A365461.P18377989577747298524.a] []

end A365461

/-! ## A365461.P7888532614874610578

`A324387(A361808(n+1))`
-/

namespace A365461.P7888532614874610578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324387 (A361808 (n + 1)).toNat

end

end A365461.P7888532614874610578

namespace A365461

/-- `A324387(A361808(n+1))` -/
def P7888532614874610578.Spec : Prop :=
  ∀ n, P7888532614874610578.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P17462430560852534615

`A056239(n+1)-A329622(A122111(n+1))`
-/

namespace A365461.P17462430560852534615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A329622 (A122111 (n + 1)).toNat

end

end A365461.P17462430560852534615

namespace A365461

/-- `A056239(n+1)-A329622(A122111(n+1))` -/
def P17462430560852534615.Spec : Prop :=
  ∀ n, P17462430560852534615.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P6127338662909898727

`∑{d}[n+1, A297109(#)]-A329622(A122111(n+1))`
-/

namespace A365461.P6127338662909898727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A297109 d - A329622 (A122111 (n + 1)).toNat

end

end A365461.P6127338662909898727

namespace A365461

/-- `∑{d}[n+1, A297109(#)]-A329622(A122111(n+1))` -/
def P6127338662909898727.Spec : Prop :=
  ∀ n, P6127338662909898727.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P4431174325556953487

`A316436(2*(n+1))-1-A329622(A122111(n+1))`
-/

namespace A365461.P4431174325556953487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316436 (2 * (n + 1)) - 1 - A329622 (A122111 (n + 1)).toNat

end

end A365461.P4431174325556953487

namespace A365461

/-- `A316436(2*(n+1))-1-A329622(A122111(n+1))` -/
def P4431174325556953487.Spec : Prop :=
  ∀ n, P4431174325556953487.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P770673751983117199

`A334201(n+1)+A061395(n+1)-A329622(A122111(n+1))`
-/

namespace A365461.P770673751983117199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (n + 1) + A061395 (n + 1) - A329622 (A122111 (n + 1)).toNat

end

end A365461.P770673751983117199

namespace A365461

/-- `A334201(n+1)+A061395(n+1)-A329622(A122111(n+1))` -/
def P770673751983117199.Spec : Prop :=
  ∀ n, P770673751983117199.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P7280205190465662242

`A325135(n+1)+A252464(n+1)-A329622(A122111(n+1))`
-/

namespace A365461.P7280205190465662242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 (n + 1) + A252464 (n + 1) - A329622 (A122111 (n + 1)).toNat

end

end A365461.P7280205190465662242

namespace A365461

/-- `A325135(n+1)+A252464(n+1)-A329622(A122111(n+1))` -/
def P7280205190465662242.Spec : Prop :=
  ∀ n, P7280205190465662242.a n = A365461 (n + 1)

end A365461

/-! ## A365461.P17692898609260301904

`A346698(2*(n+1))+A346698(n+1)-A329622(A122111(n+1))`
-/

namespace A365461.P17692898609260301904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (2 * (n + 1)) + A346698 (n + 1) - A329622 (A122111 (n + 1)).toNat

end

end A365461.P17692898609260301904

namespace A365461

/-- `A346698(2*(n+1))+A346698(n+1)-A329622(A122111(n+1))` -/
def P17692898609260301904.Spec : Prop :=
  ∀ n, P17692898609260301904.a n = A365461 (n + 1)

end A365461

/-!
# A365462: a(n) = A356867(n) - n.

The programs for A365462, there is no canonical definition to state claims against.
-/

/-! ## A365462.P3388338745738671712

`A356867(n+1)-(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365462.P3388338745738671712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356867 (n + 1) - (n + 1 : ℤ)

end

end A365462.P3388338745738671712

/-! ## A365462.P11436962114670382221

`A365463(n+1)*A365465(n+1)-(n+1)`
-/

namespace A365462.P11436962114670382221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365463 (n + 1) * A365465 (n + 1) - (n + 1 : ℤ)

end

end A365462.P11436962114670382221

/-! ## A365462.P10730247319051465079

`A023443(A356867(1+n))-n`
-/

namespace A365462.P10730247319051465079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A356867 (1 + n)).toNat - (n : ℤ)

end

end A365462.P10730247319051465079

/-! ## A365462.P14692750923281335165

`A023443(A365463(n+1)*A365465(n+1))-n`
-/

namespace A365462.P14692750923281335165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A365463 (n + 1) * A365465 (n + 1)).toNat - (n : ℤ)

end

end A365462.P14692750923281335165

/-!
# A365463: a(n) = gcd(n, A356867(n)), where A356867 is Sycamore's Doudna variant D(3).

The programs for A365463, there is no canonical definition to state claims against.
-/

/-! ## A365463.P17784247346175963569

`(n+1)/A365464(n+1)`
-/

namespace A365463.P17784247346175963569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A365464 (n + 1) : ℚ)

end

end A365463.P17784247346175963569

/-! ## A365463.P16849999489436190222

`gcd(n+1, A356867(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365463.P16849999489436190222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A356867 (n + 1))

end

end A365463.P16849999489436190222

/-! ## A365463.P15070003372213736607

`gcd(n+1, A365462(n+1))`
-/

namespace A365463.P15070003372213736607
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A365462 (n + 1))

end

end A365463.P15070003372213736607

/-! ## A365463.P16600924479057957664

`A356867(n+1)/A365465(n+1)`
-/

namespace A365463.P16600924479057957664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356867 (n + 1) : ℚ) / (A365465 (n + 1) : ℚ)

end

end A365463.P16600924479057957664

/-! ## A365463.P14833632149322974795

`(A365462(1+n)+1+n)/A365465(n+1)`
-/

namespace A365463.P14833632149322974795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365462 (1 + n) + 1 + (n : ℤ) : ℚ) / (A365465 (n + 1) : ℚ)

end

end A365463.P14833632149322974795

/-!
# A365464: a(n) = n / gcd(n, A356867(n)).

The programs for A365464, there is no canonical definition to state claims against.
-/

/-! ## A365464.P507546561879500248

`(n+1)/A365463(n+1)`
-/

namespace A365464.P507546561879500248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A365463 (n + 1) : ℚ)

end

end A365464.P507546561879500248

/-! ## A365464.P12111624226737959608

`(n+1)/gcd(n+1, A356867(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365464.P12111624226737959608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A356867 (n + 1)) : ℚ)

end

end A365464.P12111624226737959608

/-! ## A365464.P10887547467786034130

`A000027(n+1)/gcd(A000027(n+1), A365462(n+1))`
-/

namespace A365464.P10887547467786034130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (Int.gcd (A000027 (n + 1)) (A365462 (n + 1)) : ℚ)

end

end A365464.P10887547467786034130

/-! ## A365464.P12326892444158485449

`val(A000244(n+1), A000244(A365463(n+1)))`
-/

namespace A365464.P12326892444158485449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000244 (n + 1)).toNat (A000244 (A365463 (n + 1)).toNat).toNat

end

end A365464.P12326892444158485449

/-! ## A365464.P6208696708148575581

`A372523(A365463(n+1)+A000217(n))`
-/

namespace A365464.P6208696708148575581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372523 (A365463 (n + 1) + A000217 n).toNat

end

end A365464.P6208696708148575581

/-!
# A365465: a(n) = A356867(n) / gcd(n, A356867(n)).

The programs for A365465, there is no canonical definition to state claims against.
-/

/-! ## A365465.P17190661730271545257

`A356867(n+1)/A365463(n+1)`
-/

namespace A365465.P17190661730271545257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356867 (n + 1) : ℚ) / (A365463 (n + 1) : ℚ)

end

end A365465.P17190661730271545257

/-! ## A365465.P12175479169448894308

`A356867(n+1)/gcd(n+1, A356867(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365465.P12175479169448894308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356867 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A356867 (n + 1)) : ℚ)

end

end A365465.P12175479169448894308

/-! ## A365465.P15347036693786578711

`(A365462(1+n)+1+n)/A365463(n+1)`
-/

namespace A365465.P15347036693786578711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365462 (1 + n) + 1 + (n : ℤ) : ℚ) / (A365463 (n + 1) : ℚ)

end

end A365465.P15347036693786578711

/-! ## A365465.P4222166434793450320

`A356867(n+1)/floor((n+1)/A365464(n+1))`
-/

namespace A365465.P4222166434793450320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356867 (n + 1) : ℚ) / (⌊(n + 1 : ℚ) / (A365464 (n + 1) : ℚ)⌋ : ℚ)

end

end A365465.P4222166434793450320

/-! ## A365465.P15334573878657299412

`(A365462(1+n)+1+n)/floor((n+1)/A365464(n+1))`
-/

namespace A365465.P15334573878657299412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365462 (1 + n) + 1 + (n : ℤ) : ℚ) / (⌊(n + 1 : ℚ) / (A365464 (n + 1) : ℚ)⌋ : ℚ)

end

end A365465.P15334573878657299412

/-! ## A365465.P14771119351739339951

`(A365462(1+n)+1+n)/gcd(A000027(n+1), A365462(n+1))`
-/

namespace A365465.P14771119351739339951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365462 (1 + n) + 1 + (n : ℤ) : ℚ) / (Int.gcd (A000027 (n + 1)) (A365462 (n + 1)) : ℚ)

end

end A365465.P14771119351739339951

/-!
# A365466: Lexicographically earliest infinite sequence such that a(i) = a(j) => A336466(i) = A336466(j) and A336466(A163511(i)) = A336466(A163511(j)) for all i, j >= 1, where A336466 is fully multiplicative with a(p) = oddpart(p-1) for any prime p.

The programs for A365466, there is no canonical definition to state claims against.
-/

/-! ## A365466.P18342597477485866121

`A366891(gcd(and(n, -2), A004076(n+3)))`
-/

namespace A365466.P18342597477485866121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366891 (Int.gcd (Int.land (n : ℤ) (-2)) (A004076 (n + 3)))

end

end A365466.P18342597477485866121

/-! ## A365466.P9599917230482812887

`A366792(floor(n/(xor(n, n+1)+1))%A350207(2*n+5))`
-/

namespace A365466.P9599917230482812887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366792 (Int.tmod ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ (A350207 (2 * n + 5))).toNat

end

end A365466.P9599917230482812887

/-! ## A365466.P9646122837943677065

`A003602(A016116(n)*A322250(n+1))`
-/

namespace A365466.P9646122837943677065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A016116 n * A322250 (n + 1)).toNat

end

end A365466.P9646122837943677065

/-! ## A365466.P6216256228032313595

`A051119(A253565(n)^A071178(3*n+4))`
-/

namespace A365466.P6216256228032313595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051119 (SequenceMachineLib.roundAway ((A253565 n : ℚ) ^ (A071178 (3 * n + 4) : ℤ))).toNat

end

end A365466.P6216256228032313595

/-!
# A365467: Lexicographically earliest infinite sequence such that a(i) = a(j) => A336467(i) = A336467(j) and A336467(A163511(i)) = A336467(A163511(j)) for all i, j >= 1, where A336467 is fully multiplicative with a(2) = 1 and a(p) = oddpart(p+1) for odd primes p.

The programs for A365467, there is no canonical definition to state claims against.
-/

/-! ## A365467.P13051076019776455839

`A252735(3^(col(n)+1)*(n+1))`
-/

namespace A365467.P13051076019776455839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (3 ^ (SequenceMachineLib.triCol n + 1) * (n + 1))

end

end A365467.P13051076019776455839

/-! ## A365467.P4898103992757634683

`A243055(24*(n+1)*∏{p}[n+1, #])`
-/

namespace A365467.P4898103992757634683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (24 * ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p)))

end

end A365467.P4898103992757634683

/-! ## A365467.P12598461367056067006

`A126760(A093968(n+1))`
-/

namespace A365467.P12598461367056067006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A093968 (n + 1)).toNat

end

end A365467.P12598461367056067006

/-! ## A365467.P6873059762273846512

`A389900(A354748(n+1))`
-/

namespace A365467.P6873059762273846512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389900 (A354748 (n + 1)).toNat

end

end A365467.P6873059762273846512

/-! ## A365467.P7150019320239833335

`A254048(A187272(n+1))`
-/

namespace A365467.P7150019320239833335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254048 (A187272 (n + 1)).toNat

end

end A365467.P7150019320239833335

/-!
# A365468: Number of n X n nonnegative integer arrays with upper left entry 0, lower right entry n - 5, every value within 4 of its king-move distance from the upper left, and every value increasing by 0 or 1 with every step right, diagonally southeast, or down.

The programs for A365468, there is no canonical definition to state claims against.
-/

/-! ## A365468.P8232785754352897686

`251^a(n-1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A365468.P8232785754352897686
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  251 ^ a (n - 1)

end

end A365468.P8232785754352897686

/-! ## A365468.P8146830308620590208

`A095332(row(n!))`
-/

namespace A365468.P8146830308620590208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095332 (SequenceMachineLib.triRow (Nat.factorial n))

end

end A365468.P8146830308620590208

/-!
# A365469: Number of n X n nonnegative integer arrays with upper left entry 0, lower right entry n - 6, every value within 5 of its king-move distance from the upper left, and every value increasing by 0 or 1 with every step right, diagonally southeast, or down.

The programs for A365469, there is no canonical definition to state claims against.
-/

/-! ## A365469.P5478525368258611573

`A005902(n)^a(n-1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=1`
-/

namespace A365469.P5478525368258611573
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 1] fun n a =>
  (A005902 n : ℝ) ^ (a (n - 1))

end

end A365469.P5478525368258611573

/-! ## A365469.P1335868914499799146

`A148793(1+a(n-1)*n)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A365469.P1335868914499799146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  A148793 (1 + a (n - 1) * (n : ℤ)).toNat

end

end A365469.P1335868914499799146

/-! ## A365469.P1681444817194950076

`A240490(A012855(n))`
-/

namespace A365469.P1681444817194950076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240490 (A012855 n).toNat

end

end A365469.P1681444817194950076

/-!
# A365470: (2,6)-imperfect numbers.

The programs for A365470, there is no canonical definition to state claims against.
-/

/-! ## A365470.P12854917575143395269

`A074902(A047121(n))`
-/

namespace A365470.P12854917575143395269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074902 (A047121 n).toNat

end

end A365470.P12854917575143395269

/-! ## A365470.P10639875281152380907

`A093687(A000961(n+4)%A223608(n+1))`
-/

namespace A365470.P10639875281152380907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093687 (Int.tmod (A000961 (n + 4)) (A223608 (n + 1))).toNat

end

end A365470.P10639875281152380907

/-!
# A365471: Numbers whose digits are not all primes.

The programs for A365471, the canonical program `A365471.P9978817196578574402` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365471 has offset 1).

The definition of A365471 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365471.P14608186748942492366

`comp[A046034(1+n)]`
-/

namespace A365471.P14608186748942492366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365471.P14608186748942492366

namespace A365471

/-- `comp[A046034(1+n)]` -/
def P14608186748942492366.Spec : Prop :=
  ∀ n, (P14608186748942492366.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P7980669789131977686

`comp[record[A046034(A344180(n))]]`
-/

namespace A365471.P7980669789131977686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (A344180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365471.P7980669789131977686

namespace A365471

/-- `comp[record[A046034(A344180(n))]]` -/
def P7980669789131977686.Spec : Prop :=
  ∀ n, (P7980669789131977686.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P10401292925115786292

`comp[A202267(A037340(n+1)+1)]`
-/

namespace A365471.P10401292925115786292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202267 (A037340 (n + 1) + 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365471.P10401292925115786292

namespace A365471

/-- `comp[A202267(A037340(n+1)+1)]` -/
def P10401292925115786292.Spec : Prop :=
  ∀ n, (P10401292925115786292.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P9978817196578574402

`∪[A001745(n+1), A011531(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A365471

/-- `∪[A001745(n+1), A011531(n+1)]` -/
def P9978817196578574402.Spec : Prop :=
  ∀ n, (P9978817196578574402.a n : ℤ) = A365471 (n + 1)

theorem P9978817196578574402.correct : P9978817196578574402.Spec := by
  intro n
  simp only [A365471, Nat.add_sub_cancel]

end A365471

/-! ## A365471.P12236795957766048161

`∪[A001745(n+1), A284062(n+1)]`
-/

namespace A365471.P12236795957766048161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001745 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284062 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A365471.P12236795957766048161

namespace A365471

/-- `∪[A001745(n+1), A284062(n+1)]` -/
def P12236795957766048161.Spec : Prop :=
  ∀ n, (P12236795957766048161.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P15320903728443345755

`lt[0, A276729(n)]`
-/

namespace A365471.P15320903728443345755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A365471.P15320903728443345755

namespace A365471

/-- `lt[0, A276729(n)]` -/
def P15320903728443345755.Spec : Prop :=
  ∀ n, (P15320903728443345755.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P15861097672480632841

`lt[A193238(n), A055642(n)]`
-/

namespace A365471.P15861097672480632841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A365471.P15861097672480632841

namespace A365471

/-- `lt[A193238(n), A055642(n)]` -/
def P15861097672480632841.Spec : Prop :=
  ∀ n, (P15861097672480632841.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P5212013729420163252

`eq[1, gcd(A007918(n), A276729(n))]`
-/

namespace A365471.P5212013729420163252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007918 n) (A276729 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A365471.P5212013729420163252

namespace A365471

/-- `eq[1, gcd(A007918(n), A276729(n))]` -/
def P5212013729420163252.Spec : Prop :=
  ∀ n, (P5212013729420163252.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P4849058493804324393

`comp[eq[1, A342992(n+1)]+1]`
-/

namespace A365471.P4849058493804324393
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342992 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A365471.P4849058493804324393

namespace A365471

/-- `comp[eq[1, A342992(n+1)]+1]` -/
def P4849058493804324393.Spec : Prop :=
  ∀ n, (P4849058493804324393.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P18229325945601353539

`comp[A078239(eq[0, A276729(n)])]`
-/

namespace A365471.P18229325945601353539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276729 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078239 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365471.P18229325945601353539

namespace A365471

/-- `comp[A078239(eq[0, A276729(n)])]` -/
def P18229325945601353539.Spec : Prop :=
  ∀ n, (P18229325945601353539.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P16705867855959699201

`comp[A326846(A155990(n+1))]`
-/

namespace A365471.P16705867855959699201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326846 (A155990 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365471.P16705867855959699201

namespace A365471

/-- `comp[A326846(A155990(n+1))]` -/
def P16705867855959699201.Spec : Prop :=
  ∀ n, (P16705867855959699201.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P5338206883085139296

`∪[A084984(n+1), A365589(n+1)]`
-/

namespace A365471.P5338206883085139296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084984 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A365471.P5338206883085139296

namespace A365471

/-- `∪[A084984(n+1), A365589(n+1)]` -/
def P5338206883085139296.Spec : Prop :=
  ∀ n, (P5338206883085139296.a n : ℤ) = A365471 (n + 1)

end A365471

/-! ## A365471.P10478346624969128534

`∪[A085558(n+1), A365589(n+1)]`
-/

namespace A365471.P10478346624969128534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A365471.P10478346624969128534

namespace A365471

/-- `∪[A085558(n+1), A365589(n+1)]` -/
def P10478346624969128534.Spec : Prop :=
  ∀ n, (P10478346624969128534.a n : ℤ) = A365471 (n + 1)

end A365471

/-!
# A365472: Numbers whose digits are either all primes or all nonprimes.

The programs for A365472, there is no canonical definition to state claims against.
-/

/-! ## A365472.P1813337942907212428

`∪[A046034(n+1), A084984(n+1)]`
-/

namespace A365472.P1813337942907212428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084984 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A365472.P1813337942907212428

/-! ## A365472.P6157681531566286026

`comp[∩[A118950(n+1), A365471(n+1)]]`
-/

namespace A365472.P6157681531566286026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118950 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365471 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A365472.P6157681531566286026

/-! ## A365472.P12107106512279066939

`eq[0, A193238(n)*A276729(n)]`
-/

namespace A365472.P12107106512279066939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n * A276729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A365472.P12107106512279066939

/-! ## A365472.P17520214350743840922

`∪[eq[0, A193238(n)], A046034(n+1)]`
-/

namespace A365472.P17520214350743840922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

end

end A365472.P17520214350743840922

/-! ## A365472.P14642106317590667948

`∪[A035043(A276138(n+1)), A046034(n+1)]`
-/

namespace A365472.P14642106317590667948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035043 (A276138 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A365472.P14642106317590667948

/-! ## A365472.P12023174978522470771

`lt[A193238(n)*A276729(n)*A014186(n+1), 1]`
-/

namespace A365472.P12023174978522470771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n * A276729 n * A014186 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A365472.P12023174978522470771

/-! ## A365472.P11461420688179674182

`lt[A193238(n)*A276729(n)*A020950(n+1), 1]`
-/

namespace A365472.P11461420688179674182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n * A276729 n * A020950 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A365472.P11461420688179674182

/-! ## A365472.P9739614735862138599

`∪[comp[A365471(n+1)], A084984(n+1)]`
-/

namespace A365472.P9739614735862138599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365471 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084984 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A365472.P9739614735862138599

/-! ## A365472.P11693741483202737499

`lt[A193238(n)*A276729(n)*A288887(n+1), 1]`
-/

namespace A365472.P11693741483202737499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n * A276729 n * A288887 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A365472.P11693741483202737499

/-! ## A365472.P10153656073311003136

`comp[A365589(n+1)]`
-/

namespace A365472.P10153656073311003136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A365472.P10153656073311003136

/-!
# A365473: Odd semiprimes p*q such that A000120(p)*A000120(q) = A000120(p*q).

The programs for A365473, there is no canonical definition to state claims against.
-/

/-! ## A365473.P5601639451363394061

`∩[A235040(n), A391253(n+1)]`
-/

namespace A365473.P5601639451363394061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365473.P5601639451363394061

/-! ## A365473.P15956659602964540050

`∩[A365451(n+1), A391253(n+1)]`
-/

namespace A365473.P15956659602964540050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365473.P15956659602964540050

/-! ## A365473.P7358731714222790594

`filter[A235040(n), A374128(#)]`
-/

namespace A365473.P7358731714222790594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A365473.P7358731714222790594

/-! ## A365473.P4626983231166875355

`filter[A235040(n+1), A354927(#)]`
-/

namespace A365473.P4626983231166875355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A365473.P4626983231166875355

/-! ## A365473.P2343564254747129608

`∩[A001358(n+1), A235040(n)]`
-/

namespace A365473.P2343564254747129608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365473.P2343564254747129608

/-! ## A365473.P15235203379629728373

`∩[A001358(n+1), A365451(n+1)]`
-/

namespace A365473.P15235203379629728373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365451 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A365473.P15235203379629728373

/-! ## A365473.P18208662525697310197

`filter[A235040(n), A064911(#)]`
-/

namespace A365473.P18208662525697310197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A365473.P18208662525697310197

/-! ## A365473.P4383949460884289105

`filter[A235040(n), A101040(#)]`
-/

namespace A365473.P4383949460884289105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A365473.P4383949460884289105

/-! ## A365473.P12185467132251523596

`filter[A235040(n), A280710(#)]`
-/

namespace A365473.P12185467132251523596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A365473.P12185467132251523596

/-! ## A365473.P998665466874476243

`filter[A235040(n), A340370(#)]`
-/

namespace A365473.P998665466874476243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340370 (f1 j).toNat = 1) n)

end

end A365473.P998665466874476243

/-! ## A365473.P986487304401572469

`filter[A235040(n), A353471(#)]`
-/

namespace A365473.P986487304401572469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A365473.P986487304401572469

/-! ## A365473.P4151067296598375332

`filter[A235040(n), A353480(#)]`
-/

namespace A365473.P4151067296598375332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A365473.P4151067296598375332

/-! ## A365473.P1693332060867218433

`filter[A235040(n), A353481(#)]`
-/

namespace A365473.P1693332060867218433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353481 (f1 j).toNat = 1) n)

end

end A365473.P1693332060867218433

/-! ## A365473.P17717239197079924637

`filter[A235040(n), A353676(#)]`
-/

namespace A365473.P17717239197079924637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353676 (f1 j).toNat = 1) n)

end

end A365473.P17717239197079924637

/-! ## A365473.P5704023721843403438

`filter[A235040(n), A353788(#)]`
-/

namespace A365473.P5704023721843403438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353788 (f1 j).toNat = 1) n)

end

end A365473.P5704023721843403438

/-! ## A365473.P11868437457220685824

`filter[A235040(n+1), A123927(#)]`
-/

namespace A365473.P11868437457220685824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123927 (f1 j).toNat = 1) n)

end

end A365473.P11868437457220685824

/-! ## A365473.P17867002611852706370

`filter[A365451(n+1), A064911(#)]`
-/

namespace A365473.P17867002611852706370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A365473.P17867002611852706370

/-! ## A365473.P16774277239997637729

`filter[A365451(n+1), A101040(#)]`
-/

namespace A365473.P16774277239997637729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A365473.P16774277239997637729

/-! ## A365473.P9819964619407907466

`filter[A235040(n+1), A353799(#)]`
-/

namespace A365473.P9819964619407907466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353799 (f1 j).toNat = 1) n)

end

end A365473.P9819964619407907466

/-! ## A365473.P7520317752883601461

`filter[A365451(n+1), A280710(#)]`
-/

namespace A365473.P7520317752883601461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A365473.P7520317752883601461

/-!
# A365474: a(n) = A365339(10^n).

The programs for A365474, there is no canonical definition to state claims against.
-/

/-! ## A365474.P17341386470443212885

`A365339(10^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365474.P17341386470443212885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365339 (10 ^ n)

end

end A365474.P17341386470443212885

/-! ## A365474.P11552633763003220694

`A365741(n)+A365739(n)`
-/

namespace A365474.P11552633763003220694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365741 n + A365739 n

end

end A365474.P11552633763003220694

/-!
# A365475: a(n) is the first odd prime p such that A000120((2^n-1)*p) = n * A000120(p).

The programs for A365475, there is no canonical definition to state claims against.
-/

/-! ## A365475.P4758465855496201130

`floor((4+∑{d}[a(floor(n/2))², #])/2)` with `a(0)=2`
-/

namespace A365475.P4758465855496201130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((4 + ∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 2⌋

end

end A365475.P4758465855496201130

/-! ## A365475.P3702775902384941660

`A000695(a(floor(n/2)))` with `a(0)=3`
-/

namespace A365475.P3702775902384941660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A000695 (a ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A365475.P3702775902384941660

/-! ## A365475.P17855103509687159223

`A029939(a(floor(n/2)))` with `a(0)=3`
-/

namespace A365475.P17855103509687159223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A029939 (a ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A365475.P17855103509687159223

/-! ## A365475.P200270700364860502

`A160457(a(floor(n/2)))` with `a(0)=3`
-/

namespace A365475.P200270700364860502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A160457 (a ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A365475.P200270700364860502

/-! ## A365475.P2391150983469234734

`A045544(2^ceil(log2(n+1)))`
-/

namespace A365475.P2391150983469234734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045544 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))).toNat

end

end A365475.P2391150983469234734

/-!
# A365478: In the Collatz problem, largest value in the trajectory of n in the 3x+1 function (denoted by T(x) in the literature, and defined as T(x) = (3x+1)/2 if x is odd, T(x) = x/2 if x is even), or -1 if the trajectory is divergent.

The programs for A365478, there is no canonical definition to state claims against.
-/

/-! ## A365478.P11018984756550438297

`A087251(A328314(2*(n+1)))/2`
-/

namespace A365478.P11018984756550438297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087251 (A328314 (2 * (n + 1))).toNat : ℚ) / 2

end

end A365478.P11018984756550438297

/-! ## A365478.P10296530464841325223

`A025586(2*(1+n))/2`
-/

namespace A365478.P10296530464841325223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025586 (2 * (1 + n)) : ℚ) / 2

end

end A365478.P10296530464841325223

/-! ## A365478.P8476333331502393381

`A270570(2*2*(n+1))/2`
-/

namespace A365478.P8476333331502393381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270570 (2 * (2 * (n + 1))) : ℚ) / 2

end

end A365478.P8476333331502393381

/-! ## A365478.P1037333526026031205

`A014682(A025586(2*(n+1)))`
-/

namespace A365478.P1037333526026031205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A025586 (2 * (n + 1))).toNat

end

end A365478.P1037333526026031205

/-! ## A365478.P14423462623040997780

`A004526(A025586(2*(n+1)))`
-/

namespace A365478.P14423462623040997780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A025586 (2 * (n + 1))).toNat

end

end A365478.P14423462623040997780

/-! ## A365478.P10490488719639634663

`A006370(A025586(2*n+2))`
-/

namespace A365478.P10490488719639634663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A025586 (2 * n + 2)).toNat

end

end A365478.P10490488719639634663

/-! ## A365478.P8557971610253094429

`A032742(A025586(n+2+n))`
-/

namespace A365478.P8557971610253094429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A025586 (n + 2 + n)).toNat

end

end A365478.P8557971610253094429

/-! ## A365478.P18218807471266303833

`A289436(A025586(Δ[(n+1)*n]))`
-/

namespace A365478.P18218807471266303833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289436 (A025586 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A365478.P18218807471266303833

/-! ## A365478.P2660462909733736363

`A003602(A025586(2*(n+1))-1)`
-/

namespace A365478.P2660462909733736363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A025586 (2 * (n + 1)) - 1).toNat

end

end A365478.P2660462909733736363

/-! ## A365478.P1662495292002048492

`A145051(A025586(2*(n+1))-1)`
-/

namespace A365478.P1662495292002048492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (A025586 (2 * (n + 1)) - 1).toNat

end

end A365478.P1662495292002048492

/-! ## A365478.P7634836844711496614

`A176743(A025586(2*(n+1))-2)`
-/

namespace A365478.P7634836844711496614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176743 (A025586 (2 * (n + 1)) - 2).toNat

end

end A365478.P7634836844711496614

/-!
# A365479: The sum of unitary divisors of the smallest square divisible by n.

The programs for A365479, the canonical program `A365479.P18110182428755733630` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365479 has offset 1).

The definition of A365479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365479.P18110182428755733630

`A034448(A053143(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365479

/-- `A034448(A053143(n+1))` -/
def P18110182428755733630.Spec : Prop :=
  ∀ n, P18110182428755733630.a n = A365479 (n + 1)

theorem P18110182428755733630.correct : P18110182428755733630.Spec := by
  intro n
  simp only [A365479, Nat.add_sub_cancel]

end A365479

/-! ## A365479.P427341680681838193

`A034676(A019554(1+n))`
-/

namespace A365479.P427341680681838193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034676 (A019554 (1 + n)).toNat

end

end A365479.P427341680681838193

namespace A365479

/-- `A034676(A019554(1+n))` -/
def P427341680681838193.Spec : Prop :=
  ∀ n, P427341680681838193.a n = A365479 (n + 1)

end A365479

/-! ## A365479.P4801977044871663464

`A034448(((1+n)/∏{p}[n+1, #^val(n+1, #²)])²)`
-/

namespace A365479.P4801977044871663464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (SequenceMachineLib.roundAway (((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2)).toNat

end

end A365479.P4801977044871663464

namespace A365479

/-- `A034448(((1+n)/∏{p}[n+1, #^val(n+1, #²)])²)` -/
def P4801977044871663464.Spec : Prop :=
  ∀ n, P4801977044871663464.a n = A365479 (n + 1)

end A365479

/-! ## A365479.P2951356474356779731

`A399733(((1+n)/∏{p}[n+1, #^val(n+1, #²)])²)`
-/

namespace A365479.P2951356474356779731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399733 (SequenceMachineLib.roundAway (((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2)).toNat

end

end A365479.P2951356474356779731

namespace A365479

/-- `A399733(((1+n)/∏{p}[n+1, #^val(n+1, #²)])²)` -/
def P2951356474356779731.Spec : Prop :=
  ∀ n, P2951356474356779731.a n = A365479 (n + 1)

end A365479

/-! ## A365479.P10189623337777489526

`A360720(((1+n)/∏{p}[n+1, #^val(n+1, #²)])^2)`
-/

namespace A365479.P10189623337777489526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360720 (SequenceMachineLib.roundAway (((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2)).toNat

end

end A365479.P10189623337777489526

namespace A365479

/-- `A360720(((1+n)/∏{p}[n+1, #^val(n+1, #²)])^2)` -/
def P10189623337777489526.Spec : Prop :=
  ∀ n, P10189623337777489526.a n = A365479 (n + 1)

end A365479

/-! ## A365479.P16207420270878011709

`A365403(A064549(n+1))`
-/

namespace A365479.P16207420270878011709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365403 (A064549 (n + 1)).toNat

end

end A365479.P16207420270878011709

namespace A365479

/-- `A365403(A064549(n+1))` -/
def P16207420270878011709.Spec : Prop :=
  ∀ n, P16207420270878011709.a n = A365479 (n + 1)

end A365479

/-!
# A365480: The sum of unitary divisors of the smallest exponentially odd number that is divisible by n.

The programs for A365480, the canonical program `A365480.P17885018013018802404` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365480 has offset 1).

The definition of A365480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365480.P17885018013018802404

`A034448(A356191(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365480

/-- `A034448(A356191(n+1))` -/
def P17885018013018802404.Spec : Prop :=
  ∀ n, P17885018013018802404.a n = A365480 (n + 1)

theorem P17885018013018802404.correct : P17885018013018802404.Spec := by
  intro n
  simp only [A365480, Nat.add_sub_cancel]

end A365480

/-! ## A365480.P4252023538979624580

`A048250(n+1)*A055210(n+1)`
-/

namespace A365480.P4252023538979624580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (n + 1) * A055210 (n + 1)

end

end A365480.P4252023538979624580

namespace A365480

/-- `A048250(n+1)*A055210(n+1)` -/
def P4252023538979624580.Spec : Prop :=
  ∀ n, P4252023538979624580.a n = A365480 (n + 1)

end A365480

/-! ## A365480.P12407565174878333954

`A034448(∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #])`
-/

namespace A365480.P12407565174878333954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 * (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A365480.P12407565174878333954

namespace A365480

/-- `A034448(∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #])` -/
def P12407565174878333954.Spec : Prop :=
  ∀ n, P12407565174878333954.a n = A365480 (n + 1)

end A365480

/-! ## A365480.P10936628105297186438

`A358346(∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #])`
-/

namespace A365480.P10936628105297186438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358346 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 * (∏ p ∈ Nat.primeFactors (f2 n), p))

end

end A365480.P10936628105297186438

namespace A365480

/-- `A358346(∏{p}[n+1, #^val(n+1, #²)]²*∏{p}[n+1, #])` -/
def P10936628105297186438.Spec : Prop :=
  ∀ n, P10936628105297186438.a n = A365480 (n + 1)

end A365480

/-! ## A365480.P2155079622830243334

`A117658(A355261(n+1)²)`
-/

namespace A365480.P2155079622830243334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117658 (A355261 (n + 1) ^ 2).toNat

end

end A365480.P2155079622830243334

namespace A365480

/-- `A117658(A355261(n+1)²)` -/
def P2155079622830243334.Spec : Prop :=
  ∀ n, P2155079622830243334.a n = A365480 (n + 1)

end A365480

/-!
# A365481: The sum of unitary divisors of the smallest number whose square is divisible by n.

The programs for A365481, the canonical program `A365481.P15972736645775399503` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365481 has offset 1).

The definition of A365481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365481.P15972736645775399503

`A034448(A019554(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365481

/-- `A034448(A019554(n+1))` -/
def P15972736645775399503.Spec : Prop :=
  ∀ n, P15972736645775399503.a n = A365481 (n + 1)

theorem P15972736645775399503.correct : P15972736645775399503.Spec := by
  intro n
  simp only [A365481, Nat.add_sub_cancel]

end A365481

/-! ## A365481.P2471347818413880187

`A034448((1+n)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A365481.P2471347818413880187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (SequenceMachineLib.roundAway ((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ))).toNat

end

end A365481.P2471347818413880187

namespace A365481

/-- `A034448((1+n)/∏{p}[n+1, #^val(n+1, #²)])` -/
def P2471347818413880187.Spec : Prop :=
  ∀ n, P2471347818413880187.a n = A365481 (n + 1)

end A365481

/-! ## A365481.P5627080599375659658

`A392087(n+1)/A392085(n+1)`
-/

namespace A365481.P5627080599375659658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A392087 (n + 1) : ℚ) / (A392085 (n + 1) : ℚ)

end

end A365481.P5627080599375659658

namespace A365481

/-- `A392087(n+1)/A392085(n+1)` -/
def P5627080599375659658.Spec : Prop :=
  ∀ n, P5627080599375659658.a n = (A365481 (n + 1) : ℚ)

end A365481

/-! ## A365481.P3229460185825490262

`∑{d}[n+1, A008966(#)*A071975((n+1)/#)]`
-/

namespace A365481.P3229460185825490262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A071975 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365481.P3229460185825490262

namespace A365481

/-- `∑{d}[n+1, A008966(#)*A071975((n+1)/#)]` -/
def P3229460185825490262.Spec : Prop :=
  ∀ n, P3229460185825490262.a n = A365481 (n + 1)

end A365481

/-! ## A365481.P1322408361894489154

`A390666(A355264(n+1))`
-/

namespace A365481.P1322408361894489154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390666 (A355264 (n + 1)).toNat

end

end A365481.P1322408361894489154

namespace A365481

/-- `A390666(A355264(n+1))` -/
def P1322408361894489154.Spec : Prop :=
  ∀ n, P1322408361894489154.a n = A365481 (n + 1)

end A365481

/-! ## A365481.P8516881001761012128

`A305461(A053143(n+1))`
-/

namespace A365481.P8516881001761012128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305461 (A053143 (n + 1)).toNat

end

end A365481.P8516881001761012128

namespace A365481

/-- `A305461(A053143(n+1))` -/
def P8516881001761012128.Spec : Prop :=
  ∀ n, P8516881001761012128.a n = A365481 (n + 1)

end A365481

/-! ## A365481.P5097730564814035636

`A365404(A064549(n+1))`
-/

namespace A365481.P5097730564814035636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365404 (A064549 (n + 1)).toNat

end

end A365481.P5097730564814035636

namespace A365481

/-- `A365404(A064549(n+1))` -/
def P5097730564814035636.Spec : Prop :=
  ∀ n, P5097730564814035636.a n = A365481 (n + 1)

end A365481

/-!
# A365485: a(n) = A365399(10^n).

The programs for A365485, there is no canonical definition to state claims against.
-/

/-! ## A365485.P16439411181850470264

`A365399(10^n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A365485.P16439411181850470264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365399 (10 ^ n)

end

end A365485.P16439411181850470264

/-!
# A365486: a(n) is equal to the number of black 1 X 1 X 1 cubes in a certain coloring of the n X n X n cube (see comments for precise definition).

The programs for A365486, the canonical program `A365486.P5673424186596569104` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365486 has offset 1).

The definition of A365486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365486.P5673424186596569104

`ogf((1+6x-9x^2+20x^3+7x^4-2x^5+x^6)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365486

/-- `ogf((1+6x-9x^2+20x^3+7x^4-2x^5+x^6)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))` -/
def P5673424186596569104.Spec : Prop :=
  ∀ n, P5673424186596569104.a n = A365486 (n + 1)

theorem P5673424186596569104.correct : P5673424186596569104.Spec := by
  intro n
  simp only [A365486, Nat.add_sub_cancel]

end A365486

/-! ## A365486.P15536496703376534342

`A130665(n)*A185217(A319030(n+2))`
-/

namespace A365486.P15536496703376534342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130665 n * A185217 (A319030 (n + 2)).toNat

end

end A365486.P15536496703376534342

namespace A365486

/-- `A130665(n)*A185217(A319030(n+2))` -/
def P15536496703376534342.Spec : Prop :=
  ∀ n, P15536496703376534342.a n = A365486 (n + 1)

end A365486

/-!
# A365487: The number of divisors of the largest cube dividing n.

The programs for A365487, the canonical program `A365487.P17055502377782531562` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365487 has offset 1).

The definition of A365487 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008834, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365487.P17055502377782531562

`A000005(A008834(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365487

/-- `A000005(A008834(n+1))` -/
def P17055502377782531562.Spec : Prop :=
  ∀ n, P17055502377782531562.a n = A365487 (n + 1)

theorem P17055502377782531562.correct : P17055502377782531562.Spec := by
  intro n
  simp only [A365487, Nat.add_sub_cancel]

end A365487

/-! ## A365487.P1017560892223615770

`∏{e}[A008834(1+n), #+1]`
-/

namespace A365487.P1017560892223615770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008834 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365487.P1017560892223615770

namespace A365487

/-- `∏{e}[A008834(1+n), #+1]` -/
def P1017560892223615770.Spec : Prop :=
  ∀ n, (P1017560892223615770.a n : ℤ) = A365487 (n + 1)

end A365487

/-! ## A365487.P2974701787421605074

`∏{e}[1+n, A016777(floor(#/3))]`
-/

namespace A365487.P2974701787421605074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A016777 ⌊(Nat.factorization (f1 n) p : ℚ) / 3⌋.toNat

end

end A365487.P2974701787421605074

namespace A365487

/-- `∏{e}[1+n, A016777(floor(#/3))]` -/
def P2974701787421605074.Spec : Prop :=
  ∀ n, P2974701787421605074.a n = A365487 (n + 1)

end A365487

/-! ## A365487.P1720567494385158227

`∏{e}[A053150(n+1)^3, #+1]`
-/

namespace A365487.P1720567494385158227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053150 (n + 1) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365487.P1720567494385158227

namespace A365487

/-- `∏{e}[A053150(n+1)^3, #+1]` -/
def P1720567494385158227.Spec : Prop :=
  ∀ n, (P1720567494385158227.a n : ℤ) = A365487 (n + 1)

end A365487

/-! ## A365487.P13830457668712521962

`∏{e}[(n+1)/A050985(n+1), #+1]`
-/

namespace A365487.P13830457668712521962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A050985 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A365487.P13830457668712521962

namespace A365487

/-- `∏{e}[(n+1)/A050985(n+1), #+1]` -/
def P13830457668712521962.Spec : Prop :=
  ∀ n, (P13830457668712521962.a n : ℤ) = A365487 (n + 1)

end A365487

/-! ## A365487.P5704953505359244911

`A365489(A062378(n+1))`
-/

namespace A365487.P5704953505359244911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365489 (A062378 (n + 1)).toNat

end

end A365487.P5704953505359244911

namespace A365487

/-- `A365489(A062378(n+1))` -/
def P5704953505359244911.Spec : Prop :=
  ∀ n, P5704953505359244911.a n = A365487 (n + 1)

end A365487

/-! ## A365487.P18240965576297153895

`A325282(A063169(∏{e}[n+1, floor(#/3)+1]))`
-/

namespace A365487.P18240965576297153895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325282 (A063169 (∏ p ∈ Nat.primeFactors (f1 n), (⌊(Nat.factorization (f1 n) p : ℚ) / 3⌋ + 1)).toNat).toNat

end

end A365487.P18240965576297153895

namespace A365487

/-- `A325282(A063169(∏{e}[n+1, floor(#/3)+1]))` -/
def P18240965576297153895.Spec : Prop :=
  ∀ n, P18240965576297153895.a n = A365487 (n + 1)

end A365487

/-! ## A365487.P1299304492279298341

`A259344(A006218(∏{e}[n+1, floor(#/3)+1]²))`
-/

namespace A365487.P1299304492279298341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259344 (A006218 ((∏ p ∈ Nat.primeFactors (f1 n), (⌊(Nat.factorization (f1 n) p : ℚ) / 3⌋ + 1)) ^ 2).toNat).toNat

end

end A365487.P1299304492279298341

namespace A365487

/-- `A259344(A006218(∏{e}[n+1, floor(#/3)+1]²))` -/
def P1299304492279298341.Spec : Prop :=
  ∀ n, P1299304492279298341.a n = A365487 (n + 1)

end A365487

/-! ## A365487.P9558161505275750215

`A318099(A048160(∏{e}[n+1, floor(#/3)+1]!))`
-/

namespace A365487.P9558161505275750215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318099 (A048160 (Nat.factorial (∏ p ∈ Nat.primeFactors (f1 n), (⌊(Nat.factorization (f1 n) p : ℚ) / 3⌋ + 1)).toNat)).toNat

end

end A365487.P9558161505275750215

namespace A365487

/-- `A318099(A048160(∏{e}[n+1, floor(#/3)+1]!))` -/
def P9558161505275750215.Spec : Prop :=
  ∀ n, P9558161505275750215.a n = A365487 (n + 1)

end A365487

/-! ## A365487.P17890707468023099686

`A001222(A008834(n+1)*A049569(n+1))`
-/

namespace A365487.P17890707468023099686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008834 (n + 1) * A049569 (n + 1)).toNat

end

end A365487.P17890707468023099686

namespace A365487

/-- `A001222(A008834(n+1)*A049569(n+1))` -/
def P17890707468023099686.Spec : Prop :=
  ∀ n, P17890707468023099686.a n = A365487 (n + 1)

end A365487

/-!
# A365488: The number of divisors of the smallest number whose cube is divisible by n.

The programs for A365488, the canonical program `A365488.P12466680957682488056` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365488 has offset 1).

The definition of A365488 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019555, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365488.P12466680957682488056

`A000005(A019555(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A365488

/-- `A000005(A019555(n+1))` -/
def P12466680957682488056.Spec : Prop :=
  ∀ n, P12466680957682488056.a n = A365488 (n + 1)

theorem P12466680957682488056.correct : P12466680957682488056.Spec := by
  intro n
  simp only [A365488, Nat.add_sub_cancel]

end A365488

/-! ## A365488.P8985582822351527710

`∏{e}[n+1, ceil(#/3)+1]`
-/

namespace A365488.P8985582822351527710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (⌈(Nat.factorization (f1 n) p : ℚ) / 3⌉ + 1)

end

end A365488.P8985582822351527710

namespace A365488

/-- `∏{e}[n+1, ceil(#/3)+1]` -/
def P8985582822351527710.Spec : Prop :=
  ∀ n, P8985582822351527710.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P2774781743667275064

`∑{d}[n+1, A307424(#)*A365551((n+1)/#)]`
-/

namespace A365488.P2774781743667275064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A307424 d * A365551 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365488.P2774781743667275064

namespace A365488

/-- `∑{d}[n+1, A307424(#)*A365551((n+1)/#)]` -/
def P2774781743667275064.Spec : Prop :=
  ∀ n, P2774781743667275064.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P2836149337777061964

`A183063(2*A019555(n+1))`
-/

namespace A365488.P2836149337777061964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * A019555 (n + 1)).toNat

end

end A365488.P2836149337777061964

namespace A365488

/-- `A183063(2*A019555(n+1))` -/
def P2836149337777061964.Spec : Prop :=
  ∀ n, P2836149337777061964.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P8707241136354486336

`and(A381707(n+1), A386470(n+1))`
-/

namespace A365488.P8707241136354486336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A381707 (n + 1)) (A386470 (n + 1))

end

end A365488.P8707241136354486336

namespace A365488

/-- `and(A381707(n+1), A386470(n+1))` -/
def P8707241136354486336.Spec : Prop :=
  ∀ n, P8707241136354486336.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P10974380363254899579

`gcd(A386470(n+1), A402104(n))`
-/

namespace A365488.P10974380363254899579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A386470 (n + 1)) (A402104 n)

end

end A365488.P10974380363254899579

namespace A365488

/-- `gcd(A386470(n+1), A402104(n))` -/
def P10974380363254899579.Spec : Prop :=
  ∀ n, (P10974380363254899579.a n : ℤ) = A365488 (n + 1)

end A365488

/-! ## A365488.P17431649992279502528

`and(A086827(n+1), A386470(n+1))`
-/

namespace A365488.P17431649992279502528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086827 (n + 1)) (A386470 (n + 1))

end

end A365488.P17431649992279502528

namespace A365488

/-- `and(A086827(n+1), A386470(n+1))` -/
def P17431649992279502528.Spec : Prop :=
  ∀ n, P17431649992279502528.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P751843239948433765

`A392451(A011262(n+1))`
-/

namespace A365488.P751843239948433765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392451 (A011262 (n + 1)).toNat

end

end A365488.P751843239948433765

namespace A365488

/-- `A392451(A011262(n+1))` -/
def P751843239948433765.Spec : Prop :=
  ∀ n, P751843239948433765.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P16445006651852597470

`A365491(A064549(n+1))`
-/

namespace A365488.P16445006651852597470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365491 (A064549 (n + 1)).toNat

end

end A365488.P16445006651852597470

namespace A365488

/-- `A365491(A064549(n+1))` -/
def P16445006651852597470.Spec : Prop :=
  ∀ n, P16445006651852597470.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P2788989877198122831

`A046951(A019555(n+1)²)`
-/

namespace A365488.P2788989877198122831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A019555 (n + 1) ^ 2).toNat

end

end A365488.P2788989877198122831

namespace A365488

/-- `A046951(A019555(n+1)²)` -/
def P2788989877198122831.Spec : Prop :=
  ∀ n, P2788989877198122831.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P11481695329085773556

`A049419(A019555(n+1)²)`
-/

namespace A365488.P11481695329085773556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A019555 (n + 1) ^ 2).toNat

end

end A365488.P11481695329085773556

namespace A365488

/-- `A049419(A019555(n+1)²)` -/
def P11481695329085773556.Spec : Prop :=
  ∀ n, P11481695329085773556.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P7684647170667511254

`A293442(A015053((n+1)²))`
-/

namespace A365488.P7684647170667511254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (A015053 ((n + 1) ^ 2)).toNat

end

end A365488.P7684647170667511254

namespace A365488

/-- `A293442(A015053((n+1)²))` -/
def P7684647170667511254.Spec : Prop :=
  ∀ n, P7684647170667511254.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P8240966029966272859

`A322483(A019555((n+1)²))`
-/

namespace A365488.P8240966029966272859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A019555 ((n + 1) ^ 2)).toNat

end

end A365488.P8240966029966272859

namespace A365488

/-- `A322483(A019555((n+1)²))` -/
def P8240966029966272859.Spec : Prop :=
  ∀ n, P8240966029966272859.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P2776057704014686258

`A365171(A019555(n+1)²)`
-/

namespace A365488.P2776057704014686258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365171 (A019555 (n + 1) ^ 2).toNat

end

end A365488.P2776057704014686258

namespace A365488

/-- `A365171(A019555(n+1)²)` -/
def P2776057704014686258.Spec : Prop :=
  ∀ n, P2776057704014686258.a n = A365488 (n + 1)

end A365488

/-! ## A365488.P9112104403801794662

`A369310(A019555(n+1)²)`
-/

namespace A365488.P9112104403801794662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369310 (A019555 (n + 1) ^ 2).toNat

end

end A365488.P9112104403801794662

namespace A365488

/-- `A369310(A019555(n+1)²)` -/
def P9112104403801794662.Spec : Prop :=
  ∀ n, P9112104403801794662.a n = A365488 (n + 1)

end A365488

/-!
# A365489: The number of divisors of the smallest cube divisible by n.

The programs for A365489, the canonical program `A365489.P10175361733768043480` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365489 has offset 1).

The definition of A365489 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053149, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365489.P10175361733768043480

`A000005(A053149(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A365489

/-- `A000005(A053149(n+1))` -/
def P10175361733768043480.Spec : Prop :=
  ∀ n, P10175361733768043480.a n = A365489 (n + 1)

theorem P10175361733768043480.correct : P10175361733768043480.Spec := by
  intro n
  simp only [A365489, Nat.add_sub_cancel]

end A365489

/-! ## A365489.P17326269885697847384

`A048785(A019555(n+1))`
-/

namespace A365489.P17326269885697847384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 (A019555 (n + 1)).toNat

end

end A365489.P17326269885697847384

namespace A365489

/-- `A048785(A019555(n+1))` -/
def P17326269885697847384.Spec : Prop :=
  ∀ n, P17326269885697847384.a n = A365489 (n + 1)

end A365489

/-! ## A365489.P4948774809807905562

`∏{e}[A053149(1+n), #+1]`
-/

namespace A365489.P4948774809807905562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053149 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A365489.P4948774809807905562

namespace A365489

/-- `∏{e}[A053149(1+n), #+1]` -/
def P4948774809807905562.Spec : Prop :=
  ∀ n, (P4948774809807905562.a n : ℤ) = A365489 (n + 1)

end A365489

/-! ## A365489.P18068099736909600562

`A237708(A369719(n+1))`
-/

namespace A365489.P18068099736909600562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237708 (A369719 (n + 1)).toNat

end

end A365489.P18068099736909600562

namespace A365489

/-- `A237708(A369719(n+1))` -/
def P18068099736909600562.Spec : Prop :=
  ∀ n, P18068099736909600562.a n = A365489 (n + 1)

end A365489

/-! ## A365489.P9252745447508069016

`A351655(A356193(n+1))`
-/

namespace A365489.P9252745447508069016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351655 (A356193 (n + 1)).toNat

end

end A365489.P9252745447508069016

namespace A365489

/-- `A351655(A356193(n+1))` -/
def P9252745447508069016.Spec : Prop :=
  ∀ n, P9252745447508069016.a n = A365489 (n + 1)

end A365489

/-!
# A365490: The number of divisors of the largest 4th power dividing n.

The programs for A365490, the canonical program `A365490.P10530064324092144185` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365490 has offset 1).

The definition of A365490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365490.P10530064324092144185

`A000005(A008835(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A365490

/-- `A000005(A008835(n+1))` -/
def P10530064324092144185.Spec : Prop :=
  ∀ n, P10530064324092144185.a n = A365490 (n + 1)

theorem P10530064324092144185.correct : P10530064324092144185.Spec := by
  intro n
  simp only [A365490, Nat.add_sub_cancel]

end A365490

/-! ## A365490.P4534657907193248430

`∏{e}[n+1, or(3, #)-2]`
-/

namespace A365490.P4534657907193248430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((Nat.lor 3 (Nat.factorization (f1 n) p) : ℤ) - 2)

end

end A365490.P4534657907193248430

namespace A365490

/-- `∏{e}[n+1, or(3, #)-2]` -/
def P4534657907193248430.Spec : Prop :=
  ∀ n, P4534657907193248430.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P6744523553858631311

`A365492(A062379(n+1))`
-/

namespace A365490.P6744523553858631311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365492 (A062379 (n + 1)).toNat

end

end A365490.P6744523553858631311

namespace A365490

/-- `A365492(A062379(n+1))` -/
def P6744523553858631311.Spec : Prop :=
  ∀ n, P6744523553858631311.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P17900174176479359481

`gcd(5, (2^∑{e}[n+1, val(#!, 2)])!)`
-/

namespace A365490.P17900174176479359481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 5 (Nat.factorial (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2)))

end

end A365490.P17900174176479359481

namespace A365490

/-- `gcd(5, (2^∑{e}[n+1, val(#!, 2)])!)` -/
def P17900174176479359481.Spec : Prop :=
  ∀ n, (P17900174176479359481.a n : ℤ) = A365490 (n + 1)

end A365490

/-! ## A365490.P1095630552796829605

`A046951(A008835(n+1)²)`
-/

namespace A365490.P1095630552796829605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A008835 (n + 1) ^ 2).toNat

end

end A365490.P1095630552796829605

namespace A365490

/-- `A046951(A008835(n+1)²)` -/
def P1095630552796829605.Spec : Prop :=
  ∀ n, P1095630552796829605.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P13426361120464175587

`A365171(A008835(n+1)²)`
-/

namespace A365490.P13426361120464175587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365171 (A008835 (n + 1) ^ 2).toNat

end

end A365490.P13426361120464175587

namespace A365490

/-- `A365171(A008835(n+1)²)` -/
def P13426361120464175587.Spec : Prop :=
  ∀ n, P13426361120464175587.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P3089265076826749067

`A061200(gcd(A032441(n), A061200(n+1)))`
-/

namespace A365490.P3089265076826749067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061200 (Int.gcd (A032441 n) (A061200 (n + 1)))

end

end A365490.P3089265076826749067

namespace A365490

/-- `A061200(gcd(A032441(n), A061200(n+1)))` -/
def P3089265076826749067.Spec : Prop :=
  ∀ n, P3089265076826749067.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P2292560462563095024

`and(A305650(n+1), A365331(n+1))`
-/

namespace A365490.P2292560462563095024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A305650 (n + 1)) (A365331 (n + 1))

end

end A365490.P2292560462563095024

namespace A365490

/-- `and(A305650(n+1), A365331(n+1))` -/
def P2292560462563095024.Spec : Prop :=
  ∀ n, P2292560462563095024.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P8666473537686117400

`and(A077846(n), A365331(n+1))`
-/

namespace A365490.P8666473537686117400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077846 n) (A365331 (n + 1))

end

end A365490.P8666473537686117400

namespace A365490

/-- `and(A077846(n), A365331(n+1))` -/
def P8666473537686117400.Spec : Prop :=
  ∀ n, P8666473537686117400.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P3893590084940501396

`and(A097336(n), A365331(n+1))`
-/

namespace A365490.P3893590084940501396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A097336 n) (A365331 (n + 1))

end

end A365490.P3893590084940501396

namespace A365490

/-- `and(A097336(n), A365331(n+1))` -/
def P3893590084940501396.Spec : Prop :=
  ∀ n, P3893590084940501396.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P5782020189631486243

`and(A297590(n), A365331(n+1))`
-/

namespace A365490.P5782020189631486243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A297590 n) (A365331 (n + 1))

end

end A365490.P5782020189631486243

namespace A365490

/-- `and(A297590(n), A365331(n+1))` -/
def P5782020189631486243.Spec : Prop :=
  ∀ n, P5782020189631486243.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P5347306838515799826

`and(A091103(n), A365331(n+1))`
-/

namespace A365490.P5347306838515799826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A091103 n) (A365331 (n + 1))

end

end A365490.P5347306838515799826

namespace A365490

/-- `and(A091103(n), A365331(n+1))` -/
def P5347306838515799826.Spec : Prop :=
  ∀ n, P5347306838515799826.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P17377657119355095603

`and(A126645(n+1), A365331(n+1))`
-/

namespace A365490.P17377657119355095603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A126645 (n + 1)) (A365331 (n + 1))

end

end A365490.P17377657119355095603

namespace A365490

/-- `and(A126645(n+1), A365331(n+1))` -/
def P17377657119355095603.Spec : Prop :=
  ∀ n, P17377657119355095603.a n = A365490 (n + 1)

end A365490

/-! ## A365490.P9984316658459233196

`and(A147834(n), A365331(n+1))`
-/

namespace A365490.P9984316658459233196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A147834 n) (A365331 (n + 1))

end

end A365490.P9984316658459233196

namespace A365490

/-- `and(A147834(n), A365331(n+1))` -/
def P9984316658459233196.Spec : Prop :=
  ∀ n, P9984316658459233196.a n = A365490 (n + 1)

end A365490

/-!
# A365491: The number of divisors of the smallest number whose 4th power is divisible by n.

The programs for A365491, the canonical program `A365491.P1731806866241579839` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365491 has offset 1).

The definition of A365491 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A365491.P1731806866241579839

`A000005(A053166(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A365491

/-- `A000005(A053166(n+1))` -/
def P1731806866241579839.Spec : Prop :=
  ∀ n, P1731806866241579839.a n = A365491 (n + 1)

theorem P1731806866241579839.correct : P1731806866241579839.Spec := by
  intro n
  simp only [A365491, Nat.add_sub_cancel]

end A365491

/-! ## A365491.P13163770663524853990

`A322483(A019554(n+1))`
-/

namespace A365491.P13163770663524853990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A019554 (n + 1)).toNat

end

end A365491.P13163770663524853990

namespace A365491

/-- `A322483(A019554(n+1))` -/
def P13163770663524853990.Spec : Prop :=
  ∀ n, P13163770663524853990.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P4224424281618628229

`∏{e}[n+1, ceil(#/4)+1]`
-/

namespace A365491.P4224424281618628229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (⌈(Nat.factorization (f1 n) p : ℚ) / 4⌉ + 1)

end

end A365491.P4224424281618628229

namespace A365491

/-- `∏{e}[n+1, ceil(#/4)+1]` -/
def P4224424281618628229.Spec : Prop :=
  ∀ n, P4224424281618628229.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P9428121108607704085

`∑{d}[A053166(n+1), A057427(#)]`
-/

namespace A365491.P9428121108607704085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053166 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A365491.P9428121108607704085

namespace A365491

/-- `∑{d}[A053166(n+1), A057427(#)]` -/
def P9428121108607704085.Spec : Prop :=
  ∀ n, P9428121108607704085.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P9294539951017929301

`∑{d}[A019554(n+1), A295316(#)]`
-/

namespace A365491.P9294539951017929301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A295316 d

end

end A365491.P9294539951017929301

namespace A365491

/-- `∑{d}[A019554(n+1), A295316(#)]` -/
def P9294539951017929301.Spec : Prop :=
  ∀ n, P9294539951017929301.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P10254514140732201789

`A379028(A356194(n+1))`
-/

namespace A365491.P10254514140732201789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379028 (A356194 (n + 1)).toNat

end

end A365491.P10254514140732201789

namespace A365491

/-- `A379028(A356194(n+1))` -/
def P10254514140732201789.Spec : Prop :=
  ∀ n, P10254514140732201789.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P13402510983190415101

`A293442(A015053((n+1)*A000188(n+1)))`
-/

namespace A365491.P13402510983190415101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (A015053 ((n + 1 : ℤ) * A000188 (n + 1)).toNat).toNat

end

end A365491.P13402510983190415101

namespace A365491

/-- `A293442(A015053((n+1)*A000188(n+1)))` -/
def P13402510983190415101.Spec : Prop :=
  ∀ n, P13402510983190415101.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P10338562269587526418

`A369306((n+1)/A000188(A355264(n+1)))`
-/

namespace A365491.P10338562269587526418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369306 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A000188 (A355264 (n + 1)).toNat : ℚ))).toNat

end

end A365491.P10338562269587526418

namespace A365491

/-- `A369306((n+1)/A000188(A355264(n+1)))` -/
def P10338562269587526418.Spec : Prop :=
  ∀ n, P10338562269587526418.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P500778973378335924

`A005361(A007947(n+1)*A053166(n+1))`
-/

namespace A365491.P500778973378335924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A007947 (n + 1) * A053166 (n + 1)).toNat

end

end A365491.P500778973378335924

namespace A365491

/-- `A005361(A007947(n+1)*A053166(n+1))` -/
def P500778973378335924.Spec : Prop :=
  ∀ n, P500778973378335924.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P13802140175552563012

`A365549(A053143(n+1))`
-/

namespace A365491.P13802140175552563012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365549 (A053143 (n + 1)).toNat

end

end A365491.P13802140175552563012

namespace A365491

/-- `A365549(A053143(n+1))` -/
def P13802140175552563012.Spec : Prop :=
  ∀ n, P13802140175552563012.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P18161661248598016026

`A046951(A053166(n+1)²)`
-/

namespace A365491.P18161661248598016026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A053166 (n + 1) ^ 2).toNat

end

end A365491.P18161661248598016026

namespace A365491

/-- `A046951(A053166(n+1)²)` -/
def P18161661248598016026.Spec : Prop :=
  ∀ n, P18161661248598016026.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P9834246787745047512

`A365171(A019555((n+1)²))`
-/

namespace A365491.P9834246787745047512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365171 (A019555 ((n + 1) ^ 2)).toNat

end

end A365491.P9834246787745047512

namespace A365491

/-- `A365171(A019555((n+1)²))` -/
def P9834246787745047512.Spec : Prop :=
  ∀ n, P9834246787745047512.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P16568062550669267390

`A365488(A053166(n+1)²)`
-/

namespace A365491.P16568062550669267390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365488 (A053166 (n + 1) ^ 2).toNat

end

end A365491.P16568062550669267390

namespace A365491

/-- `A365488(A053166(n+1)²)` -/
def P16568062550669267390.Spec : Prop :=
  ∀ n, P16568062550669267390.a n = A365491 (n + 1)

end A365491

/-! ## A365491.P7771552846843432324

`A293442(A015052(A019554(n+1)²))`
-/

namespace A365491.P7771552846843432324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (A015052 (A019554 (n + 1) ^ 2).toNat).toNat

end

end A365491.P7771552846843432324

namespace A365491

/-- `A293442(A015052(A019554(n+1)²))` -/
def P7771552846843432324.Spec : Prop :=
  ∀ n, P7771552846843432324.a n = A365491 (n + 1)

end A365491

/-!
# A365492: The number of divisors of the smallest 4th power divisible by n.

The programs for A365492, the canonical program `A365492.P7618387643998844160` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365492 has offset 1).

The definition of A365492 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365492.P7618387643998844160

`∏{e}[n+1, 4-or(3, -#)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A365492

/-- `∏{e}[n+1, 4-or(3, -#)]` -/
def P7618387643998844160.Spec : Prop :=
  ∀ n, P7618387643998844160.a n = A365492 (n + 1)

theorem P7618387643998844160.correct : P7618387643998844160.Spec := by
  intro n
  simp only [A365492, Nat.add_sub_cancel]

end A365492

/-! ## A365492.P7421667130872922170

`A344327(A053166(1+n))`
-/

namespace A365492.P7421667130872922170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344327 (A053166 (1 + n)).toNat

end

end A365492.P7421667130872922170

namespace A365492

/-- `A344327(A053166(1+n))` -/
def P7421667130872922170.Spec : Prop :=
  ∀ n, P7421667130872922170.a n = A365492 (n + 1)

end A365492

/-! ## A365492.P2192863793004707268

`A048691(A053166(1+n)²)`
-/

namespace A365492.P2192863793004707268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048691 (A053166 (1 + n) ^ 2).toNat

end

end A365492.P2192863793004707268

namespace A365492

/-- `A048691(A053166(1+n)²)` -/
def P2192863793004707268.Spec : Prop :=
  ∀ n, P2192863793004707268.a n = A365492 (n + 1)

end A365492

/-!
# A365493: a(n) is the smallest number which can be represented as the sum of n n-almost primes in exactly n ways, or -1 if no such number exists.

The programs for A365493, there is no canonical definition to state claims against.
-/

/-! ## A365493.P4720577419335183050

`A082527(A245079(n))*A315384(n)`
-/

namespace A365493.P4720577419335183050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082527 (A245079 n).toNat * A315384 n

end

end A365493.P4720577419335183050

/-!
# A365495: Square array read by ascending antidiagonals: T(n,k) is the parity of the k-th iterate of the 3x+1 function started at n, with n >= 1 and k >= 0.

The programs for A365495, there is no canonical definition to state claims against.
-/

/-! ## A365495.P14744637994081198018

`A365484(1+n)%2`
-/

namespace A365495.P14744637994081198018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365484 (1 + n)) 2

end

end A365495.P14744637994081198018

/-! ## A365495.P15647041310041998342

`and(1, A365484(n+1))`
-/

namespace A365495.P15647041310041998342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A365484 (n + 1))

end

end A365495.P15647041310041998342

/-! ## A365495.P14726450220910058275

`A000035(A365484(n+1))`
-/

namespace A365495.P14726450220910058275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A365484 (n + 1)).toNat

end

end A365495.P14726450220910058275

/-! ## A365495.P9454730179824576703

`A059841(A365484(n+1)+1)`
-/

namespace A365495.P9454730179824576703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A365484 (n + 1) + 1).toNat

end

end A365495.P9454730179824576703

/-! ## A365495.P15861091584104930943

`A035929(1-(-1)^(A365484(n+1)+4))`
-/

namespace A365495.P15861091584104930943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035929 (SequenceMachineLib.roundAway (1 - (-1 : ℚ) ^ (A365484 (n + 1) + 4 : ℤ))).toNat

end

end A365495.P15861091584104930943

/-! ## A365495.P12562620321892753018

`A010873(A365484(n+1)^2)`
-/

namespace A365495.P12562620321892753018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A365484 (n + 1) ^ 2).toNat

end

end A365495.P12562620321892753018

/-!
# A365496: Number of connected induced (non-null) subgraphs of the n-Lucas cube graph.

The programs for A365496, there is no canonical definition to state claims against.
-/

/-! ## A365496.P12875160990225988986

`A000040(A322011(n+1))-A005928(n)`
-/

namespace A365496.P12875160990225988986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A322011 (n + 1)).toNat - A005928 n

end

end A365496.P12875160990225988986

/-!
# A365498: Dirichlet g.f.: zeta(s) * Product_{p prime} (1 + 1/p^s - 1/p^(3*s)).

The programs for A365498, the canonical program `A365498.P11326829355514865455` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365498 has offset 1).

The definition of A365498 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368172, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A365498.P7087858789573897213

`A056671(n+1)*A368885(n+1)`
-/

namespace A365498.P7087858789573897213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056671 (n + 1) * A368885 (n + 1)

end

end A365498.P7087858789573897213

namespace A365498

/-- `A056671(n+1)*A368885(n+1)` -/
def P7087858789573897213.Spec : Prop :=
  ∀ n, P7087858789573897213.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P7428773678102222337

`A034444(n+1)/A368248(n+1)`
-/

namespace A365498.P7428773678102222337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034444 (n + 1) : ℚ) / (A368248 (n + 1) : ℚ)

end

end A365498.P7428773678102222337

namespace A365498

/-- `A034444(n+1)/A368248(n+1)` -/
def P7428773678102222337.Spec : Prop :=
  ∀ n, P7428773678102222337.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P2729999391708169603

`A158522(n+1)/A307428(n+1)`
-/

namespace A365498.P2729999391708169603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158522 (n + 1) : ℚ) / (A307428 (n + 1) : ℚ)

end

end A365498.P2729999391708169603

namespace A365498

/-- `A158522(n+1)/A307428(n+1)` -/
def P2729999391708169603.Spec : Prop :=
  ∀ n, P2729999391708169603.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P11821931698306635975

`A369310(n+1)/A190867(n+1)`
-/

namespace A365498.P11821931698306635975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369310 (n + 1) : ℚ) / (A190867 (n + 1) : ℚ)

end

end A365498.P11821931698306635975

namespace A365498

/-- `A369310(n+1)/A190867(n+1)` -/
def P11821931698306635975.Spec : Prop :=
  ∀ n, P11821931698306635975.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P11326829355514865455

`A286324(n+1)/A368172(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A365498

/-- `A286324(n+1)/A368172(n+1)` -/
def P11326829355514865455.Spec : Prop :=
  ∀ n, P11326829355514865455.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P18201020852451095711

`∏{e}[n+1, round(exp(acot(#)))]`
-/

namespace A365498.P18201020852451095711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (Real.exp (SequenceMachineLib.acot (Nat.factorization (f1 n) p : ℝ)))

end

end A365498.P18201020852451095711

namespace A365498

/-- `∏{e}[n+1, round(exp(acot(#)))]` -/
def P18201020852451095711.Spec : Prop :=
  ∀ n, P18201020852451095711.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P709569435378584323

`∏{e}[n+1, round(1/#)+1]`
-/

namespace A365498.P709569435378584323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ)) + 1)

end

end A365498.P709569435378584323

namespace A365498

/-- `∏{e}[n+1, round(1/#)+1]` -/
def P709569435378584323.Spec : Prop :=
  ∀ n, P709569435378584323.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P14817619274871983879

`2^∑{e}[n+1, round(1/#)]`
-/

namespace A365498.P14817619274871983879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway (1 / (Nat.factorization (f1 n) p : ℚ)) : ℤ)

end

end A365498.P14817619274871983879

namespace A365498

/-- `2^∑{e}[n+1, round(1/#)]` -/
def P14817619274871983879.Spec : Prop :=
  ∀ n, P14817619274871983879.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P12722405175235907836

`2^A366078(n+1)`
-/

namespace A365498.P12722405175235907836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A366078 (n + 1) : ℤ)

end

end A365498.P12722405175235907836

namespace A365498

/-- `2^A366078(n+1)` -/
def P12722405175235907836.Spec : Prop :=
  ∀ n, P12722405175235907836.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P9408850853652538851

`A056671(A019554(n+1))`
-/

namespace A365498.P9408850853652538851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056671 (A019554 (n + 1)).toNat

end

end A365498.P9408850853652538851

namespace A365498

/-- `A056671(A019554(n+1))` -/
def P9408850853652538851.Spec : Prop :=
  ∀ n, P9408850853652538851.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P659706213132972903

`A034444(A360539(n+1))`
-/

namespace A365498.P659706213132972903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A360539 (n + 1)).toNat

end

end A365498.P659706213132972903

namespace A365498

/-- `A034444(A360539(n+1))` -/
def P659706213132972903.Spec : Prop :=
  ∀ n, P659706213132972903.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P2491478359969717127

`A367515(A058035(n+1))`
-/

namespace A365498.P2491478359969717127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367515 (A058035 (n + 1)).toNat

end

end A365498.P2491478359969717127

namespace A365498

/-- `A367515(A058035(n+1))` -/
def P2491478359969717127.Spec : Prop :=
  ∀ n, P2491478359969717127.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P4240254730703423995

`A366147(A350390(n+1))`
-/

namespace A365498.P4240254730703423995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366147 (A350390 (n + 1)).toNat

end

end A365498.P4240254730703423995

namespace A365498

/-- `A366147(A350390(n+1))` -/
def P4240254730703423995.Spec : Prop :=
  ∀ n, P4240254730703423995.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P11341056334507871879

`gcd(A016938(n), A380922(n+1))`
-/

namespace A365498.P11341056334507871879
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016938 n) (A380922 (n + 1))

end

end A365498.P11341056334507871879

namespace A365498

/-- `gcd(A016938(n), A380922(n+1))` -/
def P11341056334507871879.Spec : Prop :=
  ∀ n, (P11341056334507871879.a n : ℤ) = A365498 (n + 1)

end A365498

/-! ## A365498.P6399825340566012233

`∑{d}[n+1, A271102(#)*A365551((n+1)/#)]`
-/

namespace A365498.P6399825340566012233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A271102 d * A365551 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A365498.P6399825340566012233

namespace A365498

/-- `∑{d}[n+1, A271102(#)*A365551((n+1)/#)]` -/
def P6399825340566012233.Spec : Prop :=
  ∀ n, P6399825340566012233.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P2571861878932835274

`A056671(A000189(n+1))*A056671(n+1)`
-/

namespace A365498.P2571861878932835274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056671 (A000189 (n + 1)).toNat * A056671 (n + 1)

end

end A365498.P2571861878932835274

namespace A365498

/-- `A056671(A000189(n+1))*A056671(n+1)` -/
def P2571861878932835274.Spec : Prop :=
  ∀ n, P2571861878932835274.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P6970560271242026322

`A286324(n+1)/A000005(A368170(n+1))`
-/

namespace A365498.P6970560271242026322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286324 (n + 1) : ℚ) / (A000005 (A368170 (n + 1)).toNat : ℚ)

end

end A365498.P6970560271242026322

namespace A365498

/-- `A286324(n+1)/A000005(A368170(n+1))` -/
def P6970560271242026322.Spec : Prop :=
  ∀ n, P6970560271242026322.a n = (A365498 (n + 1) : ℚ)

end A365498

/-! ## A365498.P5253442484179945766

`A372380(A401425(A353897(A372379(n+1))))`
-/

namespace A365498.P5253442484179945766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372380 (A401425 (A353897 (A372379 (n + 1)).toNat).toNat).toNat

end

end A365498.P5253442484179945766

namespace A365498

/-- `A372380(A401425(A353897(A372379(n+1))))` -/
def P5253442484179945766.Spec : Prop :=
  ∀ n, P5253442484179945766.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P7201896225157608727

`A368883(A356194(n+1))`
-/

namespace A365498.P7201896225157608727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368883 (A356194 (n + 1)).toNat

end

end A365498.P7201896225157608727

namespace A365498

/-- `A368883(A356194(n+1))` -/
def P7201896225157608727.Spec : Prop :=
  ∀ n, P7201896225157608727.a n = A365498 (n + 1)

end A365498

/-! ## A365498.P14251891914509478938

`gcd(A000079(n), A061389(n+1))`
-/

namespace A365498.P14251891914509478938
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000079 n) (A061389 (n + 1))

end

end A365498.P14251891914509478938

namespace A365498

/-- `gcd(A000079(n), A061389(n+1))` -/
def P14251891914509478938.Spec : Prop :=
  ∀ n, (P14251891914509478938.a n : ℤ) = A365498 (n + 1)

end A365498

/-!
# A365499: Dirichlet g.f.: zeta(s) * Product_{p prime} (1 + 1/p^s - 1/p^(4*s)).

The programs for A365499, the canonical program `A365499.P13962074422942829472` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A365499 has offset 1).

The definition of A365499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A365499.P2174991431779475118

`A034444(A385007(1+n))`
-/

namespace A365499.P2174991431779475118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A385007 (1 + n)).toNat

end

end A365499.P2174991431779475118

namespace A365499

/-- `A034444(A385007(1+n))` -/
def P2174991431779475118.Spec : Prop :=
  ∀ n, P2174991431779475118.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P9186601890017915142

`A056671(A402244(n+1))`
-/

namespace A365499.P9186601890017915142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056671 (A402244 (n + 1)).toNat

end

end A365499.P9186601890017915142

namespace A365499

/-- `A056671(A402244(n+1))` -/
def P9186601890017915142.Spec : Prop :=
  ∀ n, P9186601890017915142.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P13339531153894378150

`A365498(A353897(1+n))`
-/

namespace A365499.P13339531153894378150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365498 (A353897 (1 + n)).toNat

end

end A365499.P13339531153894378150

namespace A365499

/-- `A365498(A353897(1+n))` -/
def P13339531153894378150.Spec : Prop :=
  ∀ n, P13339531153894378150.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P12394891363209308890

`A368883(A353897(n+1))`
-/

namespace A365499.P12394891363209308890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368883 (A353897 (n + 1)).toNat

end

end A365499.P12394891363209308890

namespace A365499

/-- `A368883(A353897(n+1))` -/
def P12394891363209308890.Spec : Prop :=
  ∀ n, P12394891363209308890.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P16996800724416892007

`A383762(A385007(2*n+1-n))`
-/

namespace A365499.P16996800724416892007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383762 (A385007 (2 * n + 1 - n)).toNat

end

end A365499.P16996800724416892007

namespace A365499

/-- `A383762(A385007(2*n+1-n))` -/
def P16996800724416892007.Spec : Prop :=
  ∀ n, P16996800724416892007.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P5194136419290597719

`A366991(A383764(A386469(n+1)))`
-/

namespace A365499.P5194136419290597719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366991 (A383764 (A386469 (n + 1)).toNat).toNat

end

end A365499.P5194136419290597719

namespace A365499

/-- `A366991(A383764(A386469(n+1)))` -/
def P5194136419290597719.Spec : Prop :=
  ∀ n, P5194136419290597719.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P13962074422942829472

`A056671(A000188(n+1))*A056671(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A365499

/-- `A056671(A000188(n+1))*A056671(n+1)` -/
def P13962074422942829472.Spec : Prop :=
  ∀ n, P13962074422942829472.a n = A365499 (n + 1)

theorem P13962074422942829472.correct : P13962074422942829472.Spec := by
  intro n
  simp only [A365499, Nat.add_sub_cancel]

end A365499

/-! ## A365499.P7025033475353281052

`gcd(A223585(n+1), A386470(n+1))`
-/

namespace A365499.P7025033475353281052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A223585 (n + 1)) (A386470 (n + 1))

end

end A365499.P7025033475353281052

namespace A365499

/-- `gcd(A223585(n+1), A386470(n+1))` -/
def P7025033475353281052.Spec : Prop :=
  ∀ n, (P7025033475353281052.a n : ℤ) = A365499 (n + 1)

end A365499

/-! ## A365499.P10413483694411885207

`gcd(A004655(n), A386470(n+1))`
-/

namespace A365499.P10413483694411885207
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004655 n) (A386470 (n + 1))

end

end A365499.P10413483694411885207

namespace A365499

/-- `gcd(A004655(n), A386470(n+1))` -/
def P10413483694411885207.Spec : Prop :=
  ∀ n, (P10413483694411885207.a n : ℤ) = A365499 (n + 1)

end A365499

/-! ## A365499.P8801091554738671489

`A000005(A056552(A019555(A372329(n+1))))`
-/

namespace A365499.P8801091554738671489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A056552 (A019555 (A372329 (n + 1)).toNat).toNat).toNat

end

end A365499.P8801091554738671489

namespace A365499

/-- `A000005(A056552(A019555(A372329(n+1))))` -/
def P8801091554738671489.Spec : Prop :=
  ∀ n, P8801091554738671489.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P2450466076074402051

`gcd(A062267(n), A365488(n+1))`
-/

namespace A365499.P2450466076074402051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062267 n) (A365488 (n + 1))

end

end A365499.P2450466076074402051

namespace A365499

/-- `gcd(A062267(n), A365488(n+1))` -/
def P2450466076074402051.Spec : Prop :=
  ∀ n, (P2450466076074402051.a n : ℤ) = A365499 (n + 1)

end A365499

/-! ## A365499.P12814335672196168934

`A367515(A011262(n+1))`
-/

namespace A365499.P12814335672196168934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367515 (A011262 (n + 1)).toNat

end

end A365499.P12814335672196168934

namespace A365499

/-- `A367515(A011262(n+1))` -/
def P12814335672196168934.Spec : Prop :=
  ∀ n, P12814335672196168934.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P9528935112531189194

`A055076(A015053((n+1)²))`
-/

namespace A365499.P9528935112531189194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055076 (A015053 ((n + 1) ^ 2)).toNat

end

end A365499.P9528935112531189194

namespace A365499

/-- `A055076(A015053((n+1)²))` -/
def P9528935112531189194.Spec : Prop :=
  ∀ n, P9528935112531189194.a n = A365499 (n + 1)

end A365499

/-! ## A365499.P14675537832146536980

`A322483(A007913(A019555(n+1))²)`
-/

namespace A365499.P14675537832146536980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A007913 (A019555 (n + 1)).toNat ^ 2).toNat

end

end A365499.P14675537832146536980

namespace A365499

/-- `A322483(A007913(A019555(n+1))²)` -/
def P14675537832146536980.Spec : Prop :=
  ∀ n, P14675537832146536980.a n = A365499 (n + 1)

end A365499

