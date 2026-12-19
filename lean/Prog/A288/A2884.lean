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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288401: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 459", based on the 5-celled von Neumann neighborhood.

The programs for A288401, there is no canonical definition to state claims against.
-/

/-! ## A288401.P3301889854340746772

`A007088(A288403(n))`
-/

namespace A288401.P3301889854340746772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288403 n).toNat

end

end A288401.P3301889854340746772

/-! ## A288401.P8791777679772908453

`A185544(2*A288403(n))`
-/

namespace A288401.P8791777679772908453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288403 n).toNat

end

end A288401.P8791777679772908453

/-! ## A288401.P1227465741133155562

`or(∑{e}[A181356(n+2)+1, #]%2, A286668(n))`
-/

namespace A288401.P1227465741133155562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181356 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p) % 2 : ℕ) : ℤ) (A286668 n)

end

end A288401.P1227465741133155562

/-!
# A288402: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 459", based on the 5-celled von Neumann neighborhood.

The programs for A288402, there is no canonical definition to state claims against.
-/

/-! ## A288402.P3988623239679946499

`A007088(A288404(n))`
-/

namespace A288402.P3988623239679946499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288404 n).toNat

end

end A288402.P3988623239679946499

/-! ## A288402.P880999647552780748

`A185544(2*A288404(n))`
-/

namespace A288402.P880999647552780748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288404 n).toNat

end

end A288402.P880999647552780748

/-!
# A288403: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 459", based on the 5-celled von Neumann neighborhood.

The programs for A288403, there is no canonical definition to state claims against.
-/

/-! ## A288403.P11987871088130576779

`or(∑{e}[A181356(n+2)+1, #]%2, A286670(n))`
-/

namespace A288403.P11987871088130576779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181356 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p) % 2 : ℕ) : ℤ) (A286670 n)

end

end A288403.P11987871088130576779

/-! ## A288403.P6335877818540796763

`A286670(n)+A038219(A199475(n))`
-/

namespace A288403.P6335877818540796763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286670 n + A038219 (A199475 n).toNat

end

end A288403.P6335877818540796763

/-! ## A288403.P16626411486752319982

`A286670(n)+A286654(A006318(n))`
-/

namespace A288403.P16626411486752319982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286670 n + A286654 (A006318 n).toNat

end

end A288403.P16626411486752319982

/-! ## A288403.P16704281164379690668

`or(A000035(A001764(n)), A286670(n))`
-/

namespace A288403.P16704281164379690668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 (A001764 n).toNat) (A286670 n)

end

end A288403.P16704281164379690668

/-!
# A288405: Primes of the form k!2+4, where k!2 is the double factorial number (A006852).

The programs for A288405, there is no canonical definition to state claims against.
-/

/-! ## A288405.P12170632577950104709

`A006882(A076186(n+2))+4`
-/

namespace A288405.P12170632577950104709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (A076186 (n + 2)).toNat + 4

end

end A288405.P12170632577950104709

/-! ## A288405.P6745023964682215620

`A001497(lt[A319541(2*(n+1)), A134145(n+1)])+4`
-/

namespace A288405.P6745023964682215620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319541 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001497 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) + 4

end

end A288405.P6745023964682215620

/-!
# A288406: Primes of the form k!2+8, where k!2 is the double factorial number (A006852).

The programs for A288406, there is no canonical definition to state claims against.
-/

/-! ## A288406.P7963245768364387937

`A006882(A076188(n+1))+8`
-/

namespace A288406.P7963245768364387937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (A076188 (n + 1)).toNat + 8

end

end A288406.P7963245768364387937

/-! ## A288406.P4624593568397596679

`A216466(A076188(n+1)%A153512(3*(n+1)))+8`
-/

namespace A288406.P4624593568397596679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216466 (Int.tmod (A076188 (n + 1)) (A153512 (3 * (n + 1)))).toNat + 8

end

end A288406.P4624593568397596679

/-!
# A288408: Primes of the form k!2+32, where k!2 is the double factorial number (A006852).

The programs for A288408, there is no canonical definition to state claims against.
-/

/-! ## A288408.P5809242670099816430

`A006882(A076190(n+1))+32`
-/

namespace A288408.P5809242670099816430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (A076190 (n + 1)).toNat + 32

end

end A288408.P5809242670099816430

/-!
# A288409: Primes of the form k!2+64, where k!2 is the double factorial number (A006852).

The programs for A288409, there is no canonical definition to state claims against.
-/

/-! ## A288409.P8447565014976654570

`A006882(A076193(n+1))+64`
-/

namespace A288409.P8447565014976654570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (A076193 (n + 1)).toNat + 64

end

end A288409.P8447565014976654570

/-!
# A288411: Primes of the form k!2+256, where k!2 is the double factorial number (A006852).

The programs for A288411, there is no canonical definition to state claims against.
-/

/-! ## A288411.P17968594358266646966

`p?[A259456(n)+256]`
-/

namespace A288411.P17968594358266646966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259456 n + 256

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288411.P17968594358266646966

/-!
# A288414: Expansion of Product_{k>=1} (1 + x^k)^(sigma_2(k)).

The programs for A288414, there is no canonical definition to state claims against.
-/

/-! ## A288414.P12720882840935873601

`A321877(∑[n+3])`
-/

namespace A288414.P12720882840935873601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321877 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288414.P12720882840935873601

/-! ## A288414.P3700284183962129589

`A161329(a(n-1)+n)` with `a(0)=1, a(1)=1`
-/

namespace A288414.P3700284183962129589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A161329 (a (n - 1) + (n : ℤ)).toNat

end

end A288414.P3700284183962129589

/-!
# A288415: Expansion of Product_{k>=1} (1 + x^k)^(sigma_3(k)).

The programs for A288415, there is no canonical definition to state claims against.
-/

/-! ## A288415.P13996493116061772641

`A321877(∑[n+3]+n+3)`
-/

namespace A288415.P13996493116061772641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321877 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A288415.P13996493116061772641

/-!
# A288417: a(n) = Sum_{d|n} A000593(n/d).

The programs for A288417, the canonical program `A288417.P14365821876087022858` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288417 has offset 1).

The definition of A288417 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000593((n+1)/#)]` (program `A288417.P14365821876087022858`, by `A288417.P14365821876087022858.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288417.P14365821876087022858

`∑{d}[n+1, A000593((n+1)/#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288417

/-- `∑{d}[n+1, A000593((n+1)/#)]` -/
def P14365821876087022858.Spec : Prop :=
  ∀ n, P14365821876087022858.a n = A288417 (n + 1)

theorem P14365821876087022858.correct : P14365821876087022858.Spec := by
  intro n
  simp only [A288417, Nat.add_sub_cancel]

end A288417

/-! ## A288417.P15365708619304310638

`∑{d}[n+1, (-1)^((n+1)/#+1)*A000203(#)]`
-/

namespace A288417.P15365708619304310638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) + 1 : ℝ) * (A000203 d : ℝ)

end

end A288417.P15365708619304310638

namespace A288417

/-- `∑{d}[n+1, (-1)^((n+1)/#+1)*A000203(#)]` -/
def P15365708619304310638.Spec : Prop :=
  ∀ n, P15365708619304310638.a n = (A288417 (n + 1) : ℝ)

end A288417

/-! ## A288417.P854661651267819055

`∑{d}[n+1, A008683((n+1)/#)*A318845(#)]`
-/

namespace A288417.P854661651267819055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A318845 d

end

end A288417.P854661651267819055

namespace A288417

/-- `∑{d}[n+1, A008683((n+1)/#)*A318845(#)]` -/
def P854661651267819055.Spec : Prop :=
  ∀ n, P854661651267819055.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P14298790563758398313

`A001511(n+1)*A007429(A000265(n+1))`
-/

namespace A288417.P14298790563758398313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) * A007429 (A000265 (n + 1)).toNat

end

end A288417.P14298790563758398313

namespace A288417

/-- `A001511(n+1)*A007429(A000265(n+1))` -/
def P14298790563758398313.Spec : Prop :=
  ∀ n, P14298790563758398313.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P413390610316007944

`∑{d}[C(1+n, n), A000593(#)]`
-/

namespace A288417.P413390610316007944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000593 d

end

end A288417.P413390610316007944

namespace A288417

/-- `∑{d}[C(1+n, n), A000593(#)]` -/
def P413390610316007944.Spec : Prop :=
  ∀ n, P413390610316007944.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P2755116325948228198

`∑{d}[n+1, #*A048272((n+1)/#)]`
-/

namespace A288417.P2755116325948228198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A048272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P2755116325948228198

namespace A288417

/-- `∑{d}[n+1, #*A048272((n+1)/#)]` -/
def P2755116325948228198.Spec : Prop :=
  ∀ n, P2755116325948228198.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P7934914927589001121

`∑{d}[n+1, A000203(A000265(#))]`
-/

namespace A288417.P7934914927589001121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 (A000265 d).toNat

end

end A288417.P7934914927589001121

namespace A288417

/-- `∑{d}[n+1, A000203(A000265(#))]` -/
def P7934914927589001121.Spec : Prop :=
  ∀ n, P7934914927589001121.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P2325683920809098133

`A263827(n+1)-A007429(n+1)`
-/

namespace A288417.P2325683920809098133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263827 (n + 1) - A007429 (n + 1)

end

end A288417.P2325683920809098133

namespace A288417

/-- `A263827(n+1)-A007429(n+1)` -/
def P2325683920809098133.Spec : Prop :=
  ∀ n, P2325683920809098133.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P3233209594342339631

`2*A327096(n+1)-A007429(n+1)`
-/

namespace A288417.P3233209594342339631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A327096 (n + 1) - A007429 (n + 1)

end

end A288417.P3233209594342339631

namespace A288417

/-- `2*A327096(n+1)-A007429(n+1)` -/
def P3233209594342339631.Spec : Prop :=
  ∀ n, P3233209594342339631.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P13488929730006535052

`∑{d}[n+1, A000265(#)*A001227((n+1)/#)]`
-/

namespace A288417.P13488929730006535052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000265 d * A001227 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P13488929730006535052

namespace A288417

/-- `∑{d}[n+1, A000265(#)*A001227((n+1)/#)]` -/
def P13488929730006535052.Spec : Prop :=
  ∀ n, P13488929730006535052.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P14969427140182766146

`∑{d}[n+1, A035109(#)*A053866((n+1)/#)]`
-/

namespace A288417.P14969427140182766146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035109 d * A053866 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P14969427140182766146

namespace A288417

/-- `∑{d}[n+1, A035109(#)*A053866((n+1)/#)]` -/
def P14969427140182766146.Spec : Prop :=
  ∀ n, P14969427140182766146.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P5584674579573388369

`∑{d}[n+1, A002131(#)*A088705((n+1)/#)]`
-/

namespace A288417.P5584674579573388369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002131 d * A088705 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P5584674579573388369

namespace A288417

/-- `∑{d}[n+1, A002131(#)*A088705((n+1)/#)]` -/
def P5584674579573388369.Spec : Prop :=
  ∀ n, P5584674579573388369.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P9199492717636662497

`∑{d}[n+1, A023900(#)*A109386((n+1)/#)]`
-/

namespace A288417.P9199492717636662497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A109386 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P9199492717636662497

namespace A288417

/-- `∑{d}[n+1, A023900(#)*A109386((n+1)/#)]` -/
def P9199492717636662497.Spec : Prop :=
  ∀ n, P9199492717636662497.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P8635758332934179203

`∑{d}[n+1, A038712(#)*A115607((n+1)/#)]`
-/

namespace A288417.P8635758332934179203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038712 d * A115607 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P8635758332934179203

namespace A288417

/-- `∑{d}[n+1, A038712(#)*A115607((n+1)/#)]` -/
def P8635758332934179203.Spec : Prop :=
  ∀ n, P8635758332934179203.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P13035100281724692131

`∑{d}[n+1, A051064(#)*A121443((n+1)/#)]`
-/

namespace A288417.P13035100281724692131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A051064 d * A121443 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P13035100281724692131

namespace A288417

/-- `∑{d}[n+1, A051064(#)*A121443((n+1)/#)]` -/
def P13035100281724692131.Spec : Prop :=
  ∀ n, P13035100281724692131.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P8110028363536737417

`∑{d}[n+1, A060640(#)*A117212((n+1)/#)]`
-/

namespace A288417.P8110028363536737417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A060640 d * A117212 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P8110028363536737417

namespace A288417

/-- `∑{d}[n+1, A060640(#)*A117212((n+1)/#)]` -/
def P8110028363536737417.Spec : Prop :=
  ∀ n, P8110028363536737417.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P17610159811230198325

`∑{d}[n+1, A000005(#)*A193356((n+1)/#)]`
-/

namespace A288417.P17610159811230198325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P17610159811230198325

namespace A288417

/-- `∑{d}[n+1, A000005(#)*A193356((n+1)/#)]` -/
def P17610159811230198325.Spec : Prop :=
  ∀ n, P17610159811230198325.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P12146277276476379361

`∑{d}[n+1, A080278(#)*A186099((n+1)/#)]`
-/

namespace A288417.P12146277276476379361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A080278 d * A186099 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P12146277276476379361

namespace A288417

/-- `∑{d}[n+1, A080278(#)*A186099((n+1)/#)]` -/
def P12146277276476379361.Spec : Prop :=
  ∀ n, P12146277276476379361.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P8116287403039589312

`∑{d}[n+1, A002129(#)*A276391((n+1)/#)]`
-/

namespace A288417.P8116287403039589312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002129 d * A276391 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P8116287403039589312

namespace A288417

/-- `∑{d}[n+1, A002129(#)*A276391((n+1)/#)]` -/
def P8116287403039589312.Spec : Prop :=
  ∀ n, P8116287403039589312.a n = A288417 (n + 1)

end A288417

/-! ## A288417.P3467738970996326094

`∑{d}[n+1, A000010(#)*A288571((n+1)/#)]`
-/

namespace A288417.P3467738970996326094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A288571 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288417.P3467738970996326094

namespace A288417

/-- `∑{d}[n+1, A000010(#)*A288571((n+1)/#)]` -/
def P3467738970996326094.Spec : Prop :=
  ∀ n, P3467738970996326094.a n = A288417 (n + 1)

end A288417

/-!
# A288418: a(n) = Sum_{d|n} d^2*A000593(n/d).

The programs for A288418, the canonical program `A288418.P7421638198636028928` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288418 has offset 1).

The definition of A288418 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #²*A000593((n+1)/#)]` (program `A288418.P7421638198636028928`, by `A288418.P7421638198636028928.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288418.P14808170796872248510

`∑{d}[n+1, A228274(#)]`
-/

namespace A288418.P14808170796872248510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A228274 d

end

end A288418.P14808170796872248510

namespace A288418

/-- `∑{d}[n+1, A228274(#)]` -/
def P14808170796872248510.Spec : Prop :=
  ∀ n, P14808170796872248510.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P7421638198636028928

`∑{d}[n+1, #²*A000593((n+1)/#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288418

/-- `∑{d}[n+1, #²*A000593((n+1)/#)]` -/
def P7421638198636028928.Spec : Prop :=
  ∀ n, P7421638198636028928.a n = A288418 (n + 1)

theorem P7421638198636028928.correct : P7421638198636028928.Spec := by
  intro n
  simp only [A288418, Nat.add_sub_cancel]

end A288418

/-! ## A288418.P10733849037478597523

`∑{d}[n+1, (-1)^((n+1)/#+1)*#*A000203(#)]`
-/

namespace A288418.P10733849037478597523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) + 1 : ℝ) * (d : ℝ) * (A000203 d : ℝ)

end

end A288418.P10733849037478597523

namespace A288418

/-- `∑{d}[n+1, (-1)^((n+1)/#+1)*#*A000203(#)]` -/
def P10733849037478597523.Spec : Prop :=
  ∀ n, P10733849037478597523.a n = (A288418 (n + 1) : ℝ)

end A288418

/-! ## A288418.P6329864648949828672

`A296306(n+1)*A001001(A000265(n+1))`
-/

namespace A288418.P6329864648949828672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296306 (n + 1) * A001001 (A000265 (n + 1)).toNat

end

end A288418.P6329864648949828672

namespace A288418

/-- `A296306(n+1)*A001001(A000265(n+1))` -/
def P6329864648949828672.Spec : Prop :=
  ∀ n, P6329864648949828672.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P3929453735441385854

`∑{d}[1+n, #*A002131(#)]`
-/

namespace A288418.P3929453735441385854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A002131 d

end

end A288418.P3929453735441385854

namespace A288418

/-- `∑{d}[1+n, #*A002131(#)]` -/
def P3929453735441385854.Spec : Prop :=
  ∀ n, P3929453735441385854.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P13168611702558226874

`∑{d}[n+1, #*A078306((n+1)/#)]`
-/

namespace A288418.P13168611702558226874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A078306 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P13168611702558226874

namespace A288418

/-- `∑{d}[n+1, #*A078306((n+1)/#)]` -/
def P13168611702558226874.Spec : Prop :=
  ∀ n, P13168611702558226874.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P16389413928790574302

`∑{d}[n+1, A000265(#)*A076577((n+1)/#)]`
-/

namespace A288418.P16389413928790574302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000265 d * A076577 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P16389413928790574302

namespace A288418

/-- `∑{d}[n+1, A000265(#)*A076577((n+1)/#)]` -/
def P16389413928790574302.Spec : Prop :=
  ∀ n, P16389413928790574302.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P9449754357721740840

`∑{d}[n+1, A002618(#)*A109386((n+1)/#)]`
-/

namespace A288418.P9449754357721740840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A109386 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P9449754357721740840

namespace A288418

/-- `∑{d}[n+1, A002618(#)*A109386((n+1)/#)]` -/
def P9449754357721740840.Spec : Prop :=
  ∀ n, P9449754357721740840.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P4409178584228737756

`∑{d}[n+1, A038040(#)*A078747((n+1)/#)]`
-/

namespace A288418.P4409178584228737756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038040 d * A078747 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P4409178584228737756

namespace A288418

/-- `∑{d}[n+1, A038040(#)*A078747((n+1)/#)]` -/
def P4409178584228737756.Spec : Prop :=
  ∀ n, P4409178584228737756.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P14494537450861995570

`∑{d}[n+1, A048272(#)*A069097((n+1)/#)]`
-/

namespace A288418.P14494537450861995570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048272 d * A069097 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P14494537450861995570

namespace A288418

/-- `∑{d}[n+1, A048272(#)*A069097((n+1)/#)]` -/
def P14494537450861995570.Spec : Prop :=
  ∀ n, P14494537450861995570.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P8563084911977069390

`∑{d}[n+1, A001157(#)*A193356((n+1)/#)]`
-/

namespace A288418.P8563084911977069390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001157 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P8563084911977069390

namespace A288418

/-- `∑{d}[n+1, A001157(#)*A193356((n+1)/#)]` -/
def P8563084911977069390.Spec : Prop :=
  ∀ n, P8563084911977069390.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P10814326643278431686

`∑{d}[n+1, A091519(#)*A115607((n+1)/#)]`
-/

namespace A288418.P10814326643278431686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A091519 d * A115607 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P10814326643278431686

namespace A288418

/-- `∑{d}[n+1, A091519(#)*A115607((n+1)/#)]` -/
def P10814326643278431686.Spec : Prop :=
  ∀ n, P10814326643278431686.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P8465319490958541646

`∑{d}[n+1, A007434(#)*A288417((n+1)/#)]`
-/

namespace A288418.P8465319490958541646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007434 d * A288417 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P8465319490958541646

namespace A288418

/-- `∑{d}[n+1, A007434(#)*A288417((n+1)/#)]` -/
def P8465319490958541646.Spec : Prop :=
  ∀ n, P8465319490958541646.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P17298986587668602285

`∑{d}[n+1, A000082(#)*A300853((n+1)/#)]`
-/

namespace A288418.P17298986587668602285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000082 d * A300853 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P17298986587668602285

namespace A288418

/-- `∑{d}[n+1, A000082(#)*A300853((n+1)/#)]` -/
def P17298986587668602285.Spec : Prop :=
  ∀ n, P17298986587668602285.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P14666190634975782071

`∑{d}[n+1, A057660(#)*A245579((n+1)/#)]`
-/

namespace A288418.P14666190634975782071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A057660 d * A245579 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P14666190634975782071

namespace A288418

/-- `∑{d}[n+1, A057660(#)*A245579((n+1)/#)]` -/
def P14666190634975782071.Spec : Prop :=
  ∀ n, P14666190634975782071.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P6695042450934640450

`∑{d}[n+1, A007433(#)*A319997((n+1)/#)]`
-/

namespace A288418.P6695042450934640450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007433 d * A319997 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P6695042450934640450

namespace A288418

/-- `∑{d}[n+1, A007433(#)*A319997((n+1)/#)]` -/
def P6695042450934640450.Spec : Prop :=
  ∀ n, P6695042450934640450.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P11655612352443450830

`∑{d}[n+1, A065958(#)*A328373((n+1)/#)]`
-/

namespace A288418.P11655612352443450830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065958 d * A328373 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P11655612352443450830

namespace A288418

/-- `∑{d}[n+1, A065958(#)*A328373((n+1)/#)]` -/
def P11655612352443450830.Spec : Prop :=
  ∀ n, P11655612352443450830.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P4326978041471374834

`∑{d}[n+1, A264740(#)*A308422((n+1)/#)]`
-/

namespace A288418.P4326978041471374834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A264740 d * A308422 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P4326978041471374834

namespace A288418

/-- `∑{d}[n+1, A264740(#)*A308422((n+1)/#)]` -/
def P4326978041471374834.Spec : Prop :=
  ∀ n, P4326978041471374834.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P819275861016630071

`∑{d}[n+1, A276391(#)*A326125((n+1)/#)]`
-/

namespace A288418.P819275861016630071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A276391 d * A326125 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P819275861016630071

namespace A288418

/-- `∑{d}[n+1, A276391(#)*A326125((n+1)/#)]` -/
def P819275861016630071.Spec : Prop :=
  ∀ n, P819275861016630071.a n = A288418 (n + 1)

end A288418

/-! ## A288418.P9478701756168706660

`∑{d}[n+1, A288571(#)*A341772((n+1)/#)]`
-/

namespace A288418.P9478701756168706660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A288571 d * A341772 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288418.P9478701756168706660

namespace A288418

/-- `∑{d}[n+1, A288571(#)*A341772((n+1)/#)]` -/
def P9478701756168706660.Spec : Prop :=
  ∀ n, P9478701756168706660.a n = A288418 (n + 1)

end A288418

/-!
# A288419: a(n) = Sum_{d|n} d^3*A000593(n/d).

The programs for A288419, the canonical program `A288419.P9015911125275521270` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288419 has offset 1).

The definition of A288419 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #^3*A000593((n+1)/#)]` (program `A288419.P9015911125275521270`, by `A288419.P9015911125275521270.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288419.P3062089732794896662

`∑{d}[n+1, #*A076577(#)]`
-/

namespace A288419.P3062089732794896662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A076577 d

end

end A288419.P3062089732794896662

namespace A288419

/-- `∑{d}[n+1, #*A076577(#)]` -/
def P3062089732794896662.Spec : Prop :=
  ∀ n, P3062089732794896662.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P9015911125275521270

`∑{d}[n+1, #^3*A000593((n+1)/#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288419

/-- `∑{d}[n+1, #^3*A000593((n+1)/#)]` -/
def P9015911125275521270.Spec : Prop :=
  ∀ n, P9015911125275521270.a n = A288419 (n + 1)

theorem P9015911125275521270.correct : P9015911125275521270.Spec := by
  intro n
  simp only [A288419, Nat.add_sub_cancel]

end A288419

/-! ## A288419.P6770131142128206041

`∑{d}[n+1, (-1)^((n+1)/#+1)*#*A001157(#)]`
-/

namespace A288419.P6770131142128206041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) + 1 : ℝ) * (d : ℝ) * (A001157 d : ℝ)

end

end A288419.P6770131142128206041

namespace A288419

/-- `∑{d}[n+1, (-1)^((n+1)/#+1)*#*A001157(#)]` -/
def P6770131142128206041.Spec : Prop :=
  ∀ n, P6770131142128206041.a n = (A288419 (n + 1) : ℝ)

end A288419

/-! ## A288419.P983565688624550617

`A318935(n+1)*A027847(A000265(n+1))`
-/

namespace A288419.P983565688624550617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318935 (n + 1) * A027847 (A000265 (n + 1)).toNat

end

end A288419.P983565688624550617

namespace A288419

/-- `A318935(n+1)*A027847(A000265(n+1))` -/
def P983565688624550617.Spec : Prop :=
  ∀ n, P983565688624550617.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P4553516308183875900

`∑{d}[n+1, #*A078307((n+1)/#)]`
-/

namespace A288419.P4553516308183875900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A078307 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P4553516308183875900

namespace A288419

/-- `∑{d}[n+1, #*A078307((n+1)/#)]` -/
def P4553516308183875900.Spec : Prop :=
  ∀ n, P4553516308183875900.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P11658041377890492988

`∑{d}[n+1, A000265(#)*A007331((n+1)/#)]`
-/

namespace A288419.P11658041377890492988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000265 d * A007331 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P11658041377890492988

namespace A288419

/-- `∑{d}[n+1, A000265(#)*A007331((n+1)/#)]` -/
def P11658041377890492988.Spec : Prop :=
  ∀ n, P11658041377890492988.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P1166691321992794250

`∑{d}[n+1, A000056(#)*A109386((n+1)/#)]`
-/

namespace A288419.P1166691321992794250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000056 d * A109386 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P1166691321992794250

namespace A288419

/-- `∑{d}[n+1, A000056(#)*A109386((n+1)/#)]` -/
def P1166691321992794250.Spec : Prop :=
  ∀ n, P1166691321992794250.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P16600591299746920677

`∑{d}[n+1, A001158(#)*A193356((n+1)/#)]`
-/

namespace A288419.P16600591299746920677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001158 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P16600591299746920677

namespace A288419

/-- `∑{d}[n+1, A001158(#)*A193356((n+1)/#)]` -/
def P16600591299746920677.Spec : Prop :=
  ∀ n, P16600591299746920677.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P7961945674533865630

`∑{d}[n+1, A068963(#)*A228274((n+1)/#)]`
-/

namespace A288419.P7961945674533865630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A068963 d * A228274 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P7961945674533865630

namespace A288419

/-- `∑{d}[n+1, A068963(#)*A228274((n+1)/#)]` -/
def P7961945674533865630.Spec : Prop :=
  ∀ n, P7961945674533865630.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P10097648597725609593

`∑{d}[n+1, A000203(#)*A309337((n+1)/#)]`
-/

namespace A288419.P10097648597725609593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A309337 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P10097648597725609593

namespace A288419

/-- `∑{d}[n+1, A000203(#)*A309337((n+1)/#)]` -/
def P10097648597725609593.Spec : Prop :=
  ∀ n, P10097648597725609593.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P2926334036995034178

`∑{d}[n+1, A053191(#)*A288418((n+1)/#)]`
-/

namespace A288419.P2926334036995034178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A053191 d * A288418 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P2926334036995034178

namespace A288419

/-- `∑{d}[n+1, A053191(#)*A288418((n+1)/#)]` -/
def P2926334036995034178.Spec : Prop :=
  ∀ n, P2926334036995034178.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P4025687352091795035

`∑{d}[n+1, A059376(#)*A288417((n+1)/#)]`
-/

namespace A288419.P4025687352091795035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059376 d * A288417 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P4025687352091795035

namespace A288419

/-- `∑{d}[n+1, A059376(#)*A288417((n+1)/#)]` -/
def P4025687352091795035.Spec : Prop :=
  ∀ n, P4025687352091795035.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P10322798759642813313

`∑{d}[n+1, A048272(#)*A343497((n+1)/#)]`
-/

namespace A288419.P10322798759642813313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048272 d * A343497 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P10322798759642813313

namespace A288419

/-- `∑{d}[n+1, A048272(#)*A343497((n+1)/#)]` -/
def P10322798759642813313.Spec : Prop :=
  ∀ n, P10322798759642813313.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P11943673646000561263

`∑{d}[n+1, A065959(#)*A328373((n+1)/#)]`
-/

namespace A288419.P11943673646000561263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065959 d * A328373 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P11943673646000561263

namespace A288419

/-- `∑{d}[n+1, A065959(#)*A328373((n+1)/#)]` -/
def P11943673646000561263.Spec : Prop :=
  ∀ n, P11943673646000561263.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P3498122087015928849

`∑{d}[n+1, A264740(#)*A309335((n+1)/#)]`
-/

namespace A288419.P3498122087015928849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A264740 d * A309335 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P3498122087015928849

namespace A288419

/-- `∑{d}[n+1, A264740(#)*A309335((n+1)/#)]` -/
def P3498122087015928849.Spec : Prop :=
  ∀ n, P3498122087015928849.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P17634709723308738802

`∑{d}[n+1, A245579(#)*A350156((n+1)/#)]`
-/

namespace A288419.P17634709723308738802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A245579 d * A350156 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P17634709723308738802

namespace A288419

/-- `∑{d}[n+1, A245579(#)*A350156((n+1)/#)]` -/
def P17634709723308738802.Spec : Prop :=
  ∀ n, P17634709723308738802.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P8495555973420928287

`∑{d}[n+1, A319997(#)*A321140((n+1)/#)]`
-/

namespace A288419.P8495555973420928287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A319997 d * A321140 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P8495555973420928287

namespace A288419

/-- `∑{d}[n+1, A319997(#)*A321140((n+1)/#)]` -/
def P8495555973420928287.Spec : Prop :=
  ∀ n, P8495555973420928287.a n = A288419 (n + 1)

end A288419

/-! ## A288419.P6816386229762809638

`∑{d}[n+1, A033999(#-1)*A328259((n+1)/#)]`
-/

namespace A288419.P6816386229762809638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A033999 (d - 1) * A328259 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288419.P6816386229762809638

namespace A288419

/-- `∑{d}[n+1, A033999(#-1)*A328259((n+1)/#)]` -/
def P6816386229762809638.Spec : Prop :=
  ∀ n, P6816386229762809638.a n = A288419 (n + 1)

end A288419

/-!
# A288420: a(n) = Sum_{d|n} d^4*A000593(n/d).

The programs for A288420, the canonical program `A288420.P12052429712829655382` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288420 has offset 1).

The definition of A288420 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #^4*A000593((n+1)/#)]` (program `A288420.P12052429712829655382`, by `A288420.P12052429712829655382.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288420.P17718365369934289039

`∑{d}[n+1, #*A007331(#)]`
-/

namespace A288420.P17718365369934289039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A007331 d

end

end A288420.P17718365369934289039

namespace A288420

/-- `∑{d}[n+1, #*A007331(#)]` -/
def P17718365369934289039.Spec : Prop :=
  ∀ n, P17718365369934289039.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P12052429712829655382

`∑{d}[n+1, #^4*A000593((n+1)/#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288420

/-- `∑{d}[n+1, #^4*A000593((n+1)/#)]` -/
def P12052429712829655382.Spec : Prop :=
  ∀ n, P12052429712829655382.a n = A288420 (n + 1)

theorem P12052429712829655382.correct : P12052429712829655382.Spec := by
  intro n
  simp only [A288420, Nat.add_sub_cancel]

end A288420

/-! ## A288420.P3645765140758811197

`∑{d}[n+1, (-1)^((n+1)/#+1)*#*A001158(#)]`
-/

namespace A288420.P3645765140758811197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) + 1 : ℝ) * (d : ℝ) * (A001158 d : ℝ)

end

end A288420.P3645765140758811197

namespace A288420

/-- `∑{d}[n+1, (-1)^((n+1)/#+1)*#*A001158(#)]` -/
def P3645765140758811197.Spec : Prop :=
  ∀ n, P3645765140758811197.a n = (A288420 (n + 1) : ℝ)

end A288420

/-! ## A288420.P12654294581163361031

`∑{d}[n+1, #*A284900((n+1)/#)]`
-/

namespace A288420.P12654294581163361031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A284900 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P12654294581163361031

namespace A288420

/-- `∑{d}[n+1, #*A284900((n+1)/#)]` -/
def P12654294581163361031.Spec : Prop :=
  ∀ n, P12654294581163361031.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P2117759762223943276

`∑{d}[n+1, A001159(#)*A193356((n+1)/#)]`
-/

namespace A288420.P2117759762223943276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001159 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P2117759762223943276

namespace A288420

/-- `∑{d}[n+1, A001159(#)*A193356((n+1)/#)]` -/
def P2117759762223943276.Spec : Prop :=
  ∀ n, P2117759762223943276.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P14268340519991920847

`∑{d}[n+1, A000265(#)*A285989((n+1)/#)]`
-/

namespace A288420.P14268340519991920847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000265 d * A285989 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P14268340519991920847

namespace A288420

/-- `∑{d}[n+1, A000265(#)*A285989((n+1)/#)]` -/
def P14268340519991920847.Spec : Prop :=
  ∀ n, P14268340519991920847.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P2882530939781031141

`∑{d}[n+1, A000203(#)*A309338((n+1)/#)]`
-/

namespace A288420.P2882530939781031141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A309338 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P2882530939781031141

namespace A288420

/-- `∑{d}[n+1, A000203(#)*A309338((n+1)/#)]` -/
def P2882530939781031141.Spec : Prop :=
  ∀ n, P2882530939781031141.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P8141289218689480430

`∑{d}[n+1, A084218(#)*A228274((n+1)/#)]`
-/

namespace A288420.P8141289218689480430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A084218 d * A228274 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P8141289218689480430

namespace A288420

/-- `∑{d}[n+1, A084218(#)*A228274((n+1)/#)]` -/
def P8141289218689480430.Spec : Prop :=
  ∀ n, P8141289218689480430.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P5685555604653931531

`∑{d}[n+1, A059377(#)*A288417((n+1)/#)]`
-/

namespace A288420.P5685555604653931531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A059377 d * A288417 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P5685555604653931531

namespace A288420

/-- `∑{d}[n+1, A059377(#)*A288417((n+1)/#)]` -/
def P5685555604653931531.Spec : Prop :=
  ∀ n, P5685555604653931531.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P11083229526431784559

`∑{d}[n+1, A048272(#)*A343498((n+1)/#)]`
-/

namespace A288420.P11083229526431784559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048272 d * A343498 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P11083229526431784559

namespace A288420

/-- `∑{d}[n+1, A048272(#)*A343498((n+1)/#)]` -/
def P11083229526431784559.Spec : Prop :=
  ∀ n, P11083229526431784559.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P3953060689812471498

`∑{d}[n+1, A065960(#)*A328373((n+1)/#)]`
-/

namespace A288420.P3953060689812471498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065960 d * A328373 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P3953060689812471498

namespace A288420

/-- `∑{d}[n+1, A065960(#)*A328373((n+1)/#)]` -/
def P3953060689812471498.Spec : Prop :=
  ∀ n, P3953060689812471498.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P1744789984642249875

`∑{d}[n+1, A189393(#)*A288419((n+1)/#)]`
-/

namespace A288420.P1744789984642249875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A189393 d * A288419 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P1744789984642249875

namespace A288420

/-- `∑{d}[n+1, A189393(#)*A288419((n+1)/#)]` -/
def P1744789984642249875.Spec : Prop :=
  ∀ n, P1744789984642249875.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P5949616444780319018

`∑{d}[n+1, A264740(#)*A309336((n+1)/#)]`
-/

namespace A288420.P5949616444780319018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A264740 d * A309336 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P5949616444780319018

namespace A288420

/-- `∑{d}[n+1, A264740(#)*A309336((n+1)/#)]` -/
def P5949616444780319018.Spec : Prop :=
  ∀ n, P5949616444780319018.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P8900699461386019299

`∑{d}[n+1, A245579(#)*A372952((n+1)/#)]`
-/

namespace A288420.P8900699461386019299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A245579 d * A372952 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P8900699461386019299

namespace A288420

/-- `∑{d}[n+1, A245579(#)*A372952((n+1)/#)]` -/
def P8900699461386019299.Spec : Prop :=
  ∀ n, P8900699461386019299.a n = A288420 (n + 1)

end A288420

/-! ## A288420.P8554816789291071351

`∑{d}[n+1, A288418(#)*A379833((n+1)/#)]`
-/

namespace A288420.P8554816789291071351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A288418 d * A379833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A288420.P8554816789291071351

namespace A288420

/-- `∑{d}[n+1, A288418(#)*A379833((n+1)/#)]` -/
def P8554816789291071351.Spec : Prop :=
  ∀ n, P8554816789291071351.a n = A288420 (n + 1)

end A288420

/-!
# A288424: Partial sums of A288384.

The programs for A288424, there is no canonical definition to state claims against.
-/

/-! ## A288424.P16313084446143927669

`∑[A288384(n)]`
-/

namespace A288424.P16313084446143927669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288424.P16313084446143927669

/-! ## A288424.P3133000483469985998

`∑[A286294(n)-n]`
-/

namespace A288424.P3133000483469985998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288424.P3133000483469985998

/-! ## A288424.P11237395677834191153

`∑[A274650(∑[n])-n]`
-/

namespace A288424.P11237395677834191153
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274650 (∑ j ∈ Finset.range (n + 1), f2 j) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288424.P11237395677834191153

/-! ## A288424.P15511640878942603009

`∑[A308181(∑[ceil(n/2)])-n]`
-/

namespace A288424.P15511640878942603009
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308181 (∑ j ∈ Finset.range (n + 1), f2 j).toNat - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288424.P15511640878942603009

/-! ## A288424.P7692609913467592108

`∑[A274651(∑[n]+1)-(n+1)]`
-/

namespace A288424.P7692609913467592108
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274651 (∑ j ∈ Finset.range (n + 1), f2 j + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288424.P7692609913467592108

/-! ## A288424.P404199050701575799

`A275730(∑[A286294(n)])`
-/

namespace A288424.P404199050701575799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275730 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288424.P404199050701575799

/-! ## A288424.P13211132842437967248

`A051777(∑[A286294(n)]+1)`
-/

namespace A288424.P13211132842437967248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051777 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A288424.P13211132842437967248

/-! ## A288424.P11491209231016213927

`∑[A286294(n)]%A109613(n)`
-/

namespace A288424.P11491209231016213927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A109613 n)

end

end A288424.P11491209231016213927

/-! ## A288424.P14400064453657756850

`(∑[A286294(n)]+1)%A000124(n)`
-/

namespace A288424.P14400064453657756850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j + 1) (A000124 n)

end

end A288424.P14400064453657756850

/-! ## A288424.P2819052122995560320

`A061770(A288384(n)+a(n-1))` with `a(0)=0`
-/

namespace A288424.P2819052122995560320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A061770 (A288384 n + a (n - 1)).toNat

end

end A288424.P2819052122995560320

/-! ## A288424.P10121478273833503364

`A027633(A238392(∑[A286294(n)]))`
-/

namespace A288424.P10121478273833503364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027633 (A238392 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A288424.P10121478273833503364

/-!
# A288425: Minimal number of vertices that must be selected from an n X n square grid so that any square of 4 vertices, regardless of orientation, will include at least one selected vertex.

The programs for A288425, there is no canonical definition to state claims against.
-/

/-! ## A288425.P17409647025092674087

`(n+1)²-A240443(n+1)`
-/

namespace A288425.P17409647025092674087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A240443 (n + 1)

end

end A288425.P17409647025092674087

/-! ## A288425.P13463499820085189315

`∑[floor(n^log(3))]`
-/

namespace A288425.P13463499820085189315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) ^ (Real.log (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288425.P13463499820085189315

/-! ## A288425.P3691532254467185457

`∑[val(n!, 9)]+∑[n]`
-/

namespace A288425.P3691532254467185457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.factorial n) 9

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A288425.P3691532254467185457

/-! ## A288425.P14287201012862978938

`round(acot(1)²/acot(n²))`
-/

namespace A288425.P14287201012862978938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (1 : ℝ) ^ 2 / SequenceMachineLib.acot (n ^ 2 : ℝ))

end

end A288425.P14287201012862978938

/-!
# A288426: Fixed point of the mapping 00->0101, 10->100, starting with 00.

The programs for A288426, there is no canonical definition to state claims against.
-/

/-! ## A288426.P7493206212157286342

`Δ[fp[A288428(n+1)]]`
-/

namespace A288426.P7493206212157286342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288428 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288426.P7493206212157286342

/-! ## A288426.P8930579067746450775

`char[A288428(1+n)-1]`
-/

namespace A288426.P8930579067746450775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288428 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288426.P8930579067746450775

/-! ## A288426.P4749476298900851188

`char[comp[A288427(n+1)-1]]`
-/

namespace A288426.P4749476298900851188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288427 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288426.P4749476298900851188

/-! ## A288426.P12288485250008305735

`char[A023443(comp[A288427(n+1)])]`
-/

namespace A288426.P12288485250008305735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288427 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288426.P12288485250008305735

/-! ## A288426.P5422714814859634868

`A200244(A362782(n+1))`
-/

namespace A288426.P5422714814859634868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200244 (A362782 (n + 1)).toNat

end

end A288426.P5422714814859634868

/-!
# A288427: Positions of 0 in A288426; complement of A288428.

The programs for A288427, there is no canonical definition to state claims against.
-/

/-! ## A288427.P7278176914560303247

`comp[A288428(1+n)-1]+1`
-/

namespace A288427.P7278176914560303247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288428 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288427.P7278176914560303247

/-! ## A288427.P4248034729719808714

`eq[0, A288426(n+1)]+1`
-/

namespace A288427.P4248034729719808714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288426 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288427.P4248034729719808714

/-! ## A288427.P16893395801710992607

`record[n+1-A288426(n+1)*A288428(n+1)]`
-/

namespace A288427.P16893395801710992607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288426 (n + 1) * A288428 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288427.P16893395801710992607

/-! ## A288427.P1826656192416301736

`record[n+1-A288426(n+1)*A288695(n+1)]`
-/

namespace A288427.P1826656192416301736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288426 (n + 1) * A288695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288427.P1826656192416301736

/-! ## A288427.P4033062198205895380

`record[n+1-A288426(n+1)*A288696(n+1)]`
-/

namespace A288427.P4033062198205895380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A288426 (n + 1) * A288696 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288427.P4033062198205895380

/-! ## A288427.P6842335990765977993

`record[(n+1)/A288695(n*A288426(n+1)+1)]`
-/

namespace A288427.P6842335990765977993
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A288695 ((n : ℤ) * A288426 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288427.P6842335990765977993

/-!
# A288428: Positions of 1 in A288426; complement of A288427.

The programs for A288428, there is no canonical definition to state claims against.
-/

/-! ## A288428.P4668703845917721009

`comp[A288427(n+1)-1]+1`
-/

namespace A288428.P4668703845917721009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288427 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288428.P4668703845917721009

/-! ## A288428.P11936704969813142046

`eq[1, A288426(n+1)]+1`
-/

namespace A288428.P11936704969813142046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288426 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288428.P11936704969813142046

/-! ## A288428.P10218097075075158036

`record[(2+n)*A288426(n+2)]`
-/

namespace A288428.P10218097075075158036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + n : ℤ) * A288426 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288428.P10218097075075158036

/-! ## A288428.P15924365822621946426

`filter[A344180(n), A288426(#)]`
-/

namespace A288428.P15924365822621946426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P15924365822621946426

/-! ## A288428.P2997378486263545585

`eq[1, A288426(A000007(n)+n)]`
-/

namespace A288428.P2997378486263545585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288426 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288428.P2997378486263545585

/-! ## A288428.P15990970579568512752

`filter[A092942(n+1), A288426(#)]`
-/

namespace A288428.P15990970579568512752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P15990970579568512752

/-! ## A288428.P3277731404984951614

`filter[A152271(n), A288426(#)]`
-/

namespace A288428.P3277731404984951614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P3277731404984951614

/-! ## A288428.P2855520844119347476

`filter[A158416(n), A288426(#)]`
-/

namespace A288428.P2855520844119347476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P2855520844119347476

/-! ## A288428.P740280644673570166

`filter[A282738(n), A288426(#)]`
-/

namespace A288428.P740280644673570166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P740280644673570166

/-! ## A288428.P14593675402676893624

`eq[1, A288426(A065033(2*n))]`
-/

namespace A288428.P14593675402676893624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288426 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288428.P14593675402676893624

/-! ## A288428.P12240580147195771146

`eq[1, A288426(A123108(2*n))]`
-/

namespace A288428.P12240580147195771146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288426 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288428.P12240580147195771146

/-! ## A288428.P8386658469795392357

`filter[A133622(n+1), A288426(#)]`
-/

namespace A288428.P8386658469795392357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P8386658469795392357

/-! ## A288428.P16129719722304623888

`filter[A174571(n+1), A288426(#)]`
-/

namespace A288428.P16129719722304623888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P16129719722304623888

/-! ## A288428.P5014115611880646486

`filter[A065681(n+1), A288426(#)]`
-/

namespace A288428.P5014115611880646486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P5014115611880646486

/-! ## A288428.P10225968014150773292

`filter[A332864(n+1), A288426(#)]`
-/

namespace A288428.P10225968014150773292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288426 (f1 j).toNat = 1) n)

end

end A288428.P10225968014150773292

/-!
# A288429: a(n) = 2*a(n-1) - a(n-2) + a(n-3) - a(n-4), where a(0) = 2, a(1) = 4, a(2) = 5, a(3) = 6.

The programs for A288429, the canonical program `A288429.P6559755836762427597` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288429 has offset 0).

The definition of A288429 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` (program `A288429.P6559755836762427597`, by `A288429.P6559755836762427597.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288429.P15252477645852412551

`ogf((2-x^2-2x^3)/(1-2x+x^2-x^3+x^4))`
-/

namespace A288429.P15252477645852412551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1, -2] [1, -2, 1, -1, 1] n

end

end A288429.P15252477645852412551

namespace A288429

/-- `ogf((2-x^2-2x^3)/(1-2x+x^2-x^3+x^4))` -/
def P15252477645852412551.Spec : Prop :=
  ∀ n, P15252477645852412551.a n = A288429 n

/-- Found by the tactic `generating_function`. -/
theorem P15252477645852412551.correct : P15252477645852412551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288429, Nat.add_sub_cancel, A288429.P15252477645852412551.a, A288429.P6559755836762427597.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288429

/-! ## A288429.P2048468819963686252

`a(n-1)+a(n-3)-1` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A288429.P2048468819963686252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  a (n - 1) + a (n - 3) - 1

end

end A288429.P2048468819963686252

namespace A288429

/-- `a(n-1)+a(n-3)-1` -/
def P2048468819963686252.Spec : Prop :=
  ∀ n, P2048468819963686252.a n = A288429 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2048468819963686252.correct : P2048468819963686252.Spec := by
  sequence_tactic Tactics.keepers_merged [A288429] [A288429.P2048468819963686252.a, A288429.P6559755836762427597.a] []

end A288429

/-! ## A288429.P6559755836762427597

`2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` with `a(0)=2, a(1)=4, a(2)=5, a(3)=6`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288429

/-- `2*a(n-1)-a(n-2)+a(n-3)-a(n-4)` -/
def P6559755836762427597.Spec : Prop :=
  ∀ n, P6559755836762427597.a n = A288429 n

theorem P6559755836762427597.correct : P6559755836762427597.Spec := by
  intro n
  simp only [A288429]

end A288429

/-! ## A288429.P10863308117680805204

`a(n-1)-1+a(n-3)` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A288429.P10863308117680805204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  a (n - 1) - 1 + a (n - 3)

end

end A288429.P10863308117680805204

namespace A288429

/-- `a(n-1)-1+a(n-3)` -/
def P10863308117680805204.Spec : Prop :=
  ∀ n, P10863308117680805204.a n = A288429 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10863308117680805204.correct : P10863308117680805204.Spec := by
  sequence_tactic Tactics.keepers_merged [A288429] [A288429.P10863308117680805204.a, A288429.P6559755836762427597.a] []

end A288429

/-! ## A288429.P639193988896055105

`a(n-1)-(1-a(n-3))` with `a(0)=2, a(1)=4, a(2)=5`
-/

namespace A288429.P639193988896055105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 5] fun n a =>
  a (n - 1) - (1 - a (n - 3))

end

end A288429.P639193988896055105

namespace A288429

/-- `a(n-1)-(1-a(n-3))` -/
def P639193988896055105.Spec : Prop :=
  ∀ n, P639193988896055105.a n = A288429 n

/-- Found by the tactic `keepers_merged`. -/
theorem P639193988896055105.correct : P639193988896055105.Spec := by
  sequence_tactic Tactics.keepers_merged [A288429] [A288429.P639193988896055105.a, A288429.P6559755836762427597.a] []

end A288429

/-! ## A288429.P16528414730373914869

`A179070(n+3)+1`
-/

namespace A288429.P16528414730373914869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179070 (n + 3) + 1

end

end A288429.P16528414730373914869

namespace A288429

/-- `A179070(n+3)+1` -/
def P16528414730373914869.Spec : Prop :=
  ∀ n, P16528414730373914869.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16528414730373914869.correct : P16528414730373914869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P16528414730373914869.a, A288429.P6559755836762427597.a] [A179070, A179070.P6458830498881027693.a]

end A288429

/-! ## A288429.P15671879887716124240

`A196382(n+2)+2`
-/

namespace A288429.P15671879887716124240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196382 (n + 2) + 2

end

end A288429.P15671879887716124240

namespace A288429

/-- `A196382(n+2)+2` -/
def P15671879887716124240.Spec : Prop :=
  ∀ n, P15671879887716124240.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15671879887716124240.correct : P15671879887716124240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P15671879887716124240.a, A288429.P6559755836762427597.a] [A196382, A196382.P4423133540513963599.a]

end A288429

/-! ## A288429.P2400076801794308731

`A077868(n)+2-A078012(n)`
-/

namespace A288429.P2400076801794308731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077868 n + (2 - A078012 n)

end

end A288429.P2400076801794308731

namespace A288429

/-- `A077868(n)+2-A078012(n)` -/
def P2400076801794308731.Spec : Prop :=
  ∀ n, P2400076801794308731.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2400076801794308731.correct : P2400076801794308731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P2400076801794308731.a, A288429.P6559755836762427597.a] [A077868, A077868.P7634982257760008943.a, A078012, A078012.P4969154744621373532.a]

end A288429

/-! ## A288429.P1632131051012202133

`∑[A000930(n)]+2-A078012(n)`
-/

namespace A288429.P1632131051012202133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A078012 n)

end

end A288429.P1632131051012202133

namespace A288429

/-- `∑[A000930(n)]+2-A078012(n)` -/
def P1632131051012202133.Spec : Prop :=
  ∀ n, P1632131051012202133.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1632131051012202133.correct : P1632131051012202133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P1632131051012202133.f1, A288429.P1632131051012202133.a, A288429.P6559755836762427597.a] [A000930, A000930.P1809025983395262284.a, A078012, A078012.P4969154744621373532.a]

end A288429

/-! ## A288429.P17328041897877662303

`A003410(n+1)+1-A058278(n+1)`
-/

namespace A288429.P17328041897877662303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 (n + 1) + (1 - A058278 (n + 1))

end

end A288429.P17328041897877662303

namespace A288429

/-- `A003410(n+1)+1-A058278(n+1)` -/
def P17328041897877662303.Spec : Prop :=
  ∀ n, P17328041897877662303.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17328041897877662303.correct : P17328041897877662303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P17328041897877662303.a, A288429.P6559755836762427597.a] [A003410, A003410.P14524727469238702388.a, A058278, A058278.P13103122703430390268.a]

end A288429

/-! ## A288429.P2108948390089771231

`A038718(n+2)+2-A058278(n+1)`
-/

namespace A288429.P2108948390089771231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038718 (n + 2) + (2 - A058278 (n + 1))

end

end A288429.P2108948390089771231

namespace A288429

/-- `A038718(n+2)+2-A058278(n+1)` -/
def P2108948390089771231.Spec : Prop :=
  ∀ n, P2108948390089771231.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2108948390089771231.correct : P2108948390089771231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P2108948390089771231.a, A288429.P6559755836762427597.a] [A038718, A038718.P5241560716220405868.a, A058278, A058278.P13103122703430390268.a]

end A288429

/-! ## A288429.P16766731509534526474

`A003410(n+2)-A038718(n+1)`
-/

namespace A288429.P16766731509534526474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003410 (n + 2) - A038718 (n + 1)

end

end A288429.P16766731509534526474

namespace A288429

/-- `A003410(n+2)-A038718(n+1)` -/
def P16766731509534526474.Spec : Prop :=
  ∀ n, P16766731509534526474.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16766731509534526474.correct : P16766731509534526474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P16766731509534526474.a, A288429.P6559755836762427597.a] [A003410, A003410.P14524727469238702388.a, A038718, A038718.P5241560716220405868.a]

end A288429

/-! ## A288429.P11620230761548289922

`A097333(n+3)-A038718(n+1)`
-/

namespace A288429.P11620230761548289922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097333 (n + 3) - A038718 (n + 1)

end

end A288429.P11620230761548289922

namespace A288429

/-- `A097333(n+3)-A038718(n+1)` -/
def P11620230761548289922.Spec : Prop :=
  ∀ n, P11620230761548289922.a n = A288429 n

end A288429

/-! ## A288429.P2293313731710234123

`A226275(n+3)-A038718(n+1)`
-/

namespace A288429.P2293313731710234123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226275 (n + 3) - A038718 (n + 1)

end

end A288429.P2293313731710234123

namespace A288429

/-- `A226275(n+3)-A038718(n+1)` -/
def P2293313731710234123.Spec : Prop :=
  ∀ n, P2293313731710234123.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2293313731710234123.correct : P2293313731710234123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P2293313731710234123.a, A288429.P6559755836762427597.a] [A038718, A038718.P5241560716220405868.a, A226275, A226275.P10793750658135636758.a]

end A288429

/-! ## A288429.P11582720327815722961

`Δ[A170933(n+1)]+1`
-/

namespace A288429.P11582720327815722961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A288429.P11582720327815722961

namespace A288429

/-- `Δ[A170933(n+1)]+1` -/
def P11582720327815722961.Spec : Prop :=
  ∀ n, P11582720327815722961.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11582720327815722961.correct : P11582720327815722961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P11582720327815722961.f1, A288429.P11582720327815722961.a, A288429.P6559755836762427597.a] [A170933, A170933.P2332904652128649682.a, A000930, A000930.P1809025983395262284.a]

end A288429

/-! ## A288429.P9975576301635163565

`Δ[A069241(n+1)]+2`
-/

namespace A288429.P9975576301635163565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A288429.P9975576301635163565

namespace A288429

/-- `Δ[A069241(n+1)]+2` -/
def P9975576301635163565.Spec : Prop :=
  ∀ n, P9975576301635163565.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9975576301635163565.correct : P9975576301635163565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P9975576301635163565.f1, A288429.P9975576301635163565.a, A288429.P6559755836762427597.a] [A069241, A069241.P2240930364742614384.a]

end A288429

/-! ## A288429.P13169834662438147026

`A196204(n+1)-A001595(n)`
-/

namespace A288429.P13169834662438147026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196204 (n + 1) - A001595 n

end

end A288429.P13169834662438147026

namespace A288429

/-- `A196204(n+1)-A001595(n)` -/
def P13169834662438147026.Spec : Prop :=
  ∀ n, P13169834662438147026.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13169834662438147026.correct : P13169834662438147026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P13169834662438147026.a, A288429.P6559755836762427597.a] [A001595, A001595.P7415644279485961533.a, A196204, A196204.P7096902526240260792.a]

end A288429

/-! ## A288429.P14609720268386692414

`A000051(n+1)-(A118645(n+1)+A078012(n))`
-/

namespace A288429.P14609720268386692414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1) - (A118645 (n + 1) + A078012 n)

end

end A288429.P14609720268386692414

namespace A288429

/-- `A000051(n+1)-(A118645(n+1)+A078012(n))` -/
def P14609720268386692414.Spec : Prop :=
  ∀ n, P14609720268386692414.a n = A288429 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14609720268386692414.correct : P14609720268386692414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288429] [A288429.P14609720268386692414.a, A288429.P6559755836762427597.a] [A000051, A000051.P14067217022188782580.a, A078012, A078012.P4969154744621373532.a, A118645, A118645.P9988651607657554541.a, A000930, A000930.P1809025983395262284.a]

end A288429

/-!
# A288430: Total number of (undirected) graph paths in simple graphs on n nodes.

The programs for A288430, there is no canonical definition to state claims against.
-/

/-! ## A288430.P6586110550756384674

`floor(10^(n-1))-A023416(A191804(n))`
-/

namespace A288430.P6586110550756384674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A023416 (A191804 n).toNat

end

end A288430.P6586110550756384674

/-!
# A288431: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 461", based on the 5-celled von Neumann neighborhood.

The programs for A288431, there is no canonical definition to state claims against.
-/

/-! ## A288431.P1963829750027865225

`A007088(A288433(n))`
-/

namespace A288431.P1963829750027865225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288433 n).toNat

end

end A288431.P1963829750027865225

/-! ## A288431.P3234168876662760363

`A185544(2*A288433(n))`
-/

namespace A288431.P3234168876662760363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288433 n).toNat

end

end A288431.P3234168876662760363

/-!
# A288432: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 461", based on the 5-celled von Neumann neighborhood.

The programs for A288432, there is no canonical definition to state claims against.
-/

/-! ## A288432.P1114642200614871367

`A007088(A288434(n))`
-/

namespace A288432.P1114642200614871367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288434 n).toNat

end

end A288432.P1114642200614871367

/-! ## A288432.P15573444892708925234

`A185544(2*A288434(n))`
-/

namespace A288432.P15573444892708925234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288434 n).toNat

end

end A288432.P15573444892708925234

/-!
# A288434: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 461", based on the 5-celled von Neumann neighborhood.

The programs for A288434, there is no canonical definition to state claims against.
-/

/-! ## A288434.P11315104120261042164

`and(A288193(n), A317439(A150856(n)))`
-/

namespace A288434.P11315104120261042164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A288193 n) (A317439 (A150856 n).toNat)

end

end A288434.P11315104120261042164

/-!
# A288435: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 462", based on the 5-celled von Neumann neighborhood.

The programs for A288435, there is no canonical definition to state claims against.
-/

/-! ## A288435.P14155187634191343155

`A000042(n+1)%A289375(A028310(n))`
-/

namespace A288435.P14155187634191343155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289375 (A028310 n).toNat)

end

end A288435.P14155187634191343155

/-! ## A288435.P4295740393341280717

`A000042(n+1)+A000007(n)-A289375(n)`
-/

namespace A288435.P4295740393341280717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + (A000007 n - A289375 n)

end

end A288435.P4295740393341280717

/-! ## A288435.P7865793817532638393

`A000042(n+1)+A057428(n)*A289375(n)`
-/

namespace A288435.P7865793817532638393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A289375 n

end

end A288435.P7865793817532638393

/-! ## A288435.P16811404940615551487

`or(A000042(n+1)-A289375(n), A036987(n))`
-/

namespace A288435.P16811404940615551487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000042 (n + 1) - A289375 n) (A036987 n)

end

end A288435.P16811404940615551487

/-! ## A288435.P16057495717790959022

`A000042(A028310(n)+1)-A289375(A028310(n))`
-/

namespace A288435.P16057495717790959022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A028310 n + 1).toNat - A289375 (A028310 n).toNat

end

end A288435.P16057495717790959022

/-!
# A288436: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 462", based on the 5-celled von Neumann neighborhood.

The programs for A288436, there is no canonical definition to state claims against.
-/

/-! ## A288436.P8666974251446353584

`A289038(n)+A288050(n)-A289376(n)`
-/

namespace A288436.P8666974251446353584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A289376 n

end

end A288436.P8666974251446353584

/-! ## A288436.P14296937357067317155

`A289406(n)+A288012(n)-A289376(n)`
-/

namespace A288436.P14296937357067317155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A289376 n

end

end A288436.P14296937357067317155

/-! ## A288436.P3205018067060339284

`A289407(n)+A288013(n)-A289376(n)`
-/

namespace A288436.P3205018067060339284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A289376 n

end

end A288436.P3205018067060339284

/-! ## A288436.P991612201132577848

`A288435(n)+A289375(n)-A289376(n)`
-/

namespace A288436.P991612201132577848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288435 n + (A289375 n - A289376 n)

end

end A288436.P991612201132577848

/-! ## A288436.P10788609883296789134

`A000042(n+1)+A000007(n)-A289376(n)`
-/

namespace A288436.P10788609883296789134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + (A000007 n - A289376 n)

end

end A288436.P10788609883296789134

/-! ## A288436.P8878491772900883549

`A000042(n+1)+A057428(n)*A289376(n)`
-/

namespace A288436.P8878491772900883549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A289376 n

end

end A288436.P8878491772900883549

/-! ## A288436.P14551058693198151218

`A002275(n+1)+A057428(n)*A289376(n)`
-/

namespace A288436.P14551058693198151218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (n + 1) + A057428 n * A289376 n

end

end A288436.P14551058693198151218

/-! ## A288436.P304644649673960705

`A154272(n+3)+A000042(n+1)-A289376(n)`
-/

namespace A288436.P304644649673960705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 3) + A000042 (n + 1) - A289376 n

end

end A288436.P304644649673960705

/-!
# A288437: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 462", based on the 5-celled von Neumann neighborhood.

The programs for A288437, there is no canonical definition to state claims against.
-/

/-! ## A288437.P16530281662505506336

`A126646(n)%A289377(A028310(n))`
-/

namespace A288437.P16530281662505506336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126646 n) (A289377 (A028310 n).toNat)

end

end A288437.P16530281662505506336

/-! ## A288437.P3378490666167211413

`∑[A000079(n)]%A289377(A028310(n))`
-/

namespace A288437.P3378490666167211413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A289377 (A028310 n).toNat)

end

end A288437.P3378490666167211413

/-! ## A288437.P579195481092161919

`A000225(n+1)%A289377(A028310(n))`
-/

namespace A288437.P579195481092161919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000225 (n + 1)) (A289377 (A028310 n).toNat)

end

end A288437.P579195481092161919

/-! ## A288437.P3848682221121408754

`A000007(n)+A126646(n)-A289377(n)`
-/

namespace A288437.P3848682221121408754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289377 n)

end

end A288437.P3848682221121408754

/-! ## A288437.P5961945362270405900

`and(A057428(n)-A289377(n), A289378(n))`
-/

namespace A288437.P5961945362270405900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n - A289377 n) (A289378 n)

end

end A288437.P5961945362270405900

/-! ## A288437.P14883667016200217478

`or(A000225(n), A052531(n))-A289377(n)`
-/

namespace A288437.P14883667016200217478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 n) (A052531 n) - A289377 n

end

end A288437.P14883667016200217478

/-! ## A288437.P5549814844586586017

`A094024(2*n+1)%A289377(A028310(n))`
-/

namespace A288437.P5549814844586586017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094024 (2 * n + 1)) (A289377 (A028310 n).toNat)

end

end A288437.P5549814844586586017

/-! ## A288437.P18103767061702184698

`A111332(A034463(n+1))+A126646(n)-A289377(n)`
-/

namespace A288437.P18103767061702184698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111332 (A034463 (n + 1)).toNat + (A126646 n - A289377 n)

end

end A288437.P18103767061702184698

/-!
# A288438: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 462", based on the 5-celled von Neumann neighborhood.

The programs for A288438, there is no canonical definition to state claims against.
-/

/-! ## A288438.P10118662956576618664

`xor(xor(1, A095121(n)), A289378(n))`
-/

namespace A288438.P10118662956576618664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.xor 1 (A095121 n)) (A289378 n)

end

end A288438.P10118662956576618664

/-! ## A288438.P17372194084196991513

`A000007(n)+A126646(n)-A289378(n)`
-/

namespace A288438.P17372194084196991513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A126646 n - A289378 n)

end

end A288438.P17372194084196991513

/-! ## A288438.P12677480365237983117

`A288437(n)+A289377(n)-A289378(n)`
-/

namespace A288438.P12677480365237983117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288437 n + (A289377 n - A289378 n)

end

end A288438.P12677480365237983117

/-! ## A288438.P4998331298661291502

`A126646(n)+A057428(n)*A289378(n)`
-/

namespace A288438.P4998331298661291502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A057428 n * A289378 n

end

end A288438.P4998331298661291502

/-! ## A288438.P10682861710450884385

`and(A057428(n)-A289378(n), A289377(n))`
-/

namespace A288438.P10682861710450884385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n - A289378 n) (A289377 n)

end

end A288438.P10682861710450884385

/-! ## A288438.P6727339666204600666

`or(A000225(n), A052531(n))-A289378(n)`
-/

namespace A288438.P6727339666204600666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 n) (A052531 n) - A289378 n

end

end A288438.P6727339666204600666

/-! ## A288438.P18123680763759117941

`A126646(n)-A289378(n)%A289375(n)`
-/

namespace A288438.P18123680763759117941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A289378 n) (A289375 n)

end

end A288438.P18123680763759117941

/-!
# A288439: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A288439, there is no canonical definition to state claims against.
-/

/-! ## A288439.P11193147768396346353

`A007088(A288441(n))`
-/

namespace A288439.P11193147768396346353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288441 n).toNat

end

end A288439.P11193147768396346353

/-! ## A288439.P8344069852068035890

`A185544(2*A288441(n))`
-/

namespace A288439.P8344069852068035890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288441 n).toNat

end

end A288439.P8344069852068035890

/-!
# A288440: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A288440, there is no canonical definition to state claims against.
-/

/-! ## A288440.P11259822613034435270

`A007088(A288442(n))`
-/

namespace A288440.P11259822613034435270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288442 n).toNat

end

end A288440.P11259822613034435270

/-! ## A288440.P15614617797055609209

`A185544(2*A288442(n))`
-/

namespace A288440.P15614617797055609209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288442 n).toNat

end

end A288440.P15614617797055609209

/-!
# A288442: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the 5-celled von Neumann neighborhood.

The programs for A288442, there is no canonical definition to state claims against.
-/

/-! ## A288442.P7103980645643083179

`A028310(xor(A277929(n), A286866(n)))`
-/

namespace A288442.P7103980645643083179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.xor (A277929 n) (A286866 n)).toNat

end

end A288442.P7103980645643083179

/-! ## A288442.P817769308056995145

`or(A013584(A014327(n)), A287955(n))`
-/

namespace A288442.P817769308056995145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A013584 (A014327 n).toNat) (A287955 n)

end

end A288442.P817769308056995145

/-! ## A288442.P7120601178061783371

`or(A054054(A013451(n)), A287955(n))`
-/

namespace A288442.P7120601178061783371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A054054 (A013451 n).toNat) (A287955 n)

end

end A288442.P7120601178061783371

/-!
# A288443: a(n) = (2n + 1)*2^(2n + 1); numbers k such that v(k)*2^v(k) = k, where v(n) = A007814(n) is 2-adic valuation of n.

The programs for A288443, the canonical program `A288443.P14337261787851716347` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288443 has offset 0).

The definition of A288443 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*2^(2*n+1)` (program `A288443.P14337261787851716347`, by `A288443.P14337261787851716347.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288443.P14337261787851716347

`(2*n+1)*2^(2*n+1)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288443

/-- `(2*n+1)*2^(2*n+1)` -/
def P14337261787851716347.Spec : Prop :=
  ∀ n, (P14337261787851716347.a n : ℤ) = A288443 n

theorem P14337261787851716347.correct : P14337261787851716347.Spec := by
  intro n
  simp only [A288443]

end A288443

/-! ## A288443.P8888011884785379116

`A098713(n)+1`
-/

namespace A288443.P8888011884785379116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098713 n + 1

end

end A288443.P8888011884785379116

namespace A288443

/-- `A098713(n)+1` -/
def P8888011884785379116.Spec : Prop :=
  ∀ n, P8888011884785379116.a n = A288443 n

/-- Found by the tactic `unfold_references`. -/
theorem P8888011884785379116.correct : P8888011884785379116.Spec := by
  intro n
  simp only [A288443, Nat.add_sub_cancel, A288443.P8888011884785379116.a, A288443.P14337261787851716347.a, A098713, A098713.P5472546529657205857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288443

/-! ## A288443.P15800412810636830558

`A036289(2*n+1)`
-/

namespace A288443.P15800412810636830558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 (2 * n + 1)

end

end A288443.P15800412810636830558

namespace A288443

/-- `A036289(2*n+1)` -/
def P15800412810636830558.Spec : Prop :=
  ∀ n, P15800412810636830558.a n = A288443 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15800412810636830558.correct : P15800412810636830558.Spec := by
  sequence_tactic Tactics.offset_window_closers [A288443] [A288443.P15800412810636830558.a, A288443.P14337261787851716347.a] []

end A288443

/-! ## A288443.P8606835118448143713

`ogf((2+8x)/(1-8x+16x^2))`
-/

namespace A288443.P8606835118448143713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 8] [1, -8, 16] n

end

end A288443.P8606835118448143713

namespace A288443

/-- `ogf((2+8x)/(1-8x+16x^2))` -/
def P8606835118448143713.Spec : Prop :=
  ∀ n, P8606835118448143713.a n = A288443 n

/-- Found by the tactic `generating_function`. -/
theorem P8606835118448143713.correct : P8606835118448143713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288443, Nat.add_sub_cancel, A288443.P8606835118448143713.a, A288443.P14337261787851716347.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288443

/-! ## A288443.P18066055833457343010

`4^n*or(2, 4*n)`
-/

namespace A288443.P18066055833457343010
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * Nat.lor 2 (4 * n)

end

end A288443.P18066055833457343010

namespace A288443

/-- `4^n*or(2, 4*n)` -/
def P18066055833457343010.Spec : Prop :=
  ∀ n, (P18066055833457343010.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P7792517068481232873

`xor(2, 4*n)*4^n`
-/

namespace A288443.P7792517068481232873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n) * 4 ^ n

end

end A288443.P7792517068481232873

namespace A288443

/-- `xor(2, 4*n)*4^n` -/
def P7792517068481232873.Spec : Prop :=
  ∀ n, (P7792517068481232873.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P468905802497230289

`2*lcm(4^n, Δ[n²])`
-/

namespace A288443.P468905802497230289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Int.lcm (4 ^ n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A288443.P468905802497230289

namespace A288443

/-- `2*lcm(4^n, Δ[n²])` -/
def P468905802497230289.Spec : Prop :=
  ∀ n, (P468905802497230289.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P10996204464824534129

`4^n*record[lcm(2, n+1)]`
-/

namespace A288443.P10996204464824534129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288443.P10996204464824534129

namespace A288443

/-- `4^n*record[lcm(2, n+1)]` -/
def P10996204464824534129.Spec : Prop :=
  ∀ n, (P10996204464824534129.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P9554064770020380815

`record[lcm(2^(n+1), xor(1, n))]`
-/

namespace A288443.P9554064770020380815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ (n + 1)) (Nat.xor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288443.P9554064770020380815

namespace A288443

/-- `record[lcm(2^(n+1), xor(1, n))]` -/
def P9554064770020380815.Spec : Prop :=
  ∀ n, (P9554064770020380815.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P2463957436188465557

`lcm(2*n+1, 2*4^n)`
-/

namespace A288443.P2463957436188465557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * 4 ^ n)

end

end A288443.P2463957436188465557

namespace A288443

/-- `lcm(2*n+1, 2*4^n)` -/
def P2463957436188465557.Spec : Prop :=
  ∀ n, (P2463957436188465557.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P13084514563457210240

`∑{#}[2*n, (#+2)*2^#]`
-/

namespace A288443.P13084514563457210240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 2) * 2 ^ k

end

end A288443.P13084514563457210240

namespace A288443

/-- `∑{#}[2*n, (#+2)*2^#]` -/
def P13084514563457210240.Spec : Prop :=
  ∀ n, (P13084514563457210240.a n : ℤ) = A288443 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13084514563457210240.correct : P13084514563457210240.Spec := by
  sequence_tactic Tactics.keepers_merged [A288443] [A288443.P13084514563457210240.f1, A288443.P13084514563457210240.a, A288443.P14337261787851716347.a] []

end A288443

/-! ## A288443.P8424495820684170182

`record[-((n+1)*(-2)^(n+1))]`
-/

namespace A288443.P8424495820684170182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℤ) * (-2) ^ (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288443.P8424495820684170182

namespace A288443

/-- `record[-((n+1)*(-2)^(n+1))]` -/
def P8424495820684170182.Spec : Prop :=
  ∀ n, P8424495820684170182.a n = A288443 n

end A288443

/-! ## A288443.P9290976648367121092

`(2*n+1)*record[4*a(n-2)]` with `a(0)=2, a(1)=0`
-/

namespace A288443.P9290976648367121092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0] fun n f1 =>
  4 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288443.P9290976648367121092

namespace A288443

/-- `(2*n+1)*record[4*a(n-2)]` -/
def P9290976648367121092.Spec : Prop :=
  ∀ n, (P9290976648367121092.a n : ℤ) = A288443 n

end A288443

/-! ## A288443.P11045384101783759825

`A134401(Δ[n²])`
-/

namespace A288443.P11045384101783759825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134401 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A288443.P11045384101783759825

namespace A288443

/-- `A134401(Δ[n²])` -/
def P11045384101783759825.Spec : Prop :=
  ∀ n, P11045384101783759825.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11045384101783759825.correct : P11045384101783759825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P11045384101783759825.f1, A288443.P11045384101783759825.a, A288443.P14337261787851716347.a] [A134401, A134401.P5250710606957478691.a]

end A288443

/-! ## A288443.P5775953738802515332

`A097064(2*(n+1))`
-/

namespace A288443.P5775953738802515332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (2 * (n + 1))

end

end A288443.P5775953738802515332

namespace A288443

/-- `A097064(2*(n+1))` -/
def P5775953738802515332.Spec : Prop :=
  ∀ n, P5775953738802515332.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5775953738802515332.correct : P5775953738802515332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P5775953738802515332.a, A288443.P14337261787851716347.a] [A097064, A097064.P2572803576421402787.a]

end A288443

/-! ## A288443.P8763320708628618558

`A093968(4*n+2)`
-/

namespace A288443.P8763320708628618558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093968 (4 * n + 2)

end

end A288443.P8763320708628618558

namespace A288443

/-- `A093968(4*n+2)` -/
def P8763320708628618558.Spec : Prop :=
  ∀ n, P8763320708628618558.a n = A288443 n

end A288443

/-! ## A288443.P6123159147861753706

`A171647(4*n+2)`
-/

namespace A288443.P6123159147861753706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171647 (4 * n + 2)

end

end A288443.P6123159147861753706

namespace A288443

/-- `A171647(4*n+2)` -/
def P6123159147861753706.Spec : Prop :=
  ∀ n, P6123159147861753706.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6123159147861753706.correct : P6123159147861753706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P6123159147861753706.a, A288443.P14337261787851716347.a] [A171647, A171647.P6323104523762788519.a]

end A288443

/-! ## A288443.P4416146184282819955

`A003261(Δ[n²])+1`
-/

namespace A288443.P4416146184282819955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003261 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A288443.P4416146184282819955

namespace A288443

/-- `A003261(Δ[n²])+1` -/
def P4416146184282819955.Spec : Prop :=
  ∀ n, P4416146184282819955.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4416146184282819955.correct : P4416146184282819955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P4416146184282819955.f1, A288443.P4416146184282819955.a, A288443.P14337261787851716347.a] [A003261, A003261.P10775905742820185947.a]

end A288443

/-! ## A288443.P12915621301791676642

`A002064(Δ[n²])-1`
-/

namespace A288443.P12915621301791676642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002064 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A288443.P12915621301791676642

namespace A288443

/-- `A002064(Δ[n²])-1` -/
def P12915621301791676642.Spec : Prop :=
  ∀ n, P12915621301791676642.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12915621301791676642.correct : P12915621301791676642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P12915621301791676642.f1, A288443.P12915621301791676642.a, A288443.P14337261787851716347.a] [A002064, A002064.P16424863031535762998.a]

end A288443

/-! ## A288443.P4443511697847015220

`∑[2*A339252(2*n)]`
-/

namespace A288443.P4443511697847015220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A339252 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288443.P4443511697847015220

namespace A288443

/-- `∑[2*A339252(2*n)]` -/
def P4443511697847015220.Spec : Prop :=
  ∀ n, P4443511697847015220.a n = A288443 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4443511697847015220.correct : P4443511697847015220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288443] [A288443.P4443511697847015220.f1, A288443.P4443511697847015220.a, A288443.P14337261787851716347.a] [A339252, A339252.P11751569909095406909.a]

end A288443

/-!
# A288444: Numbers k such that k!6 + 16 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288444, there is no canonical definition to state claims against.
-/

/-! ## A288444.P9734621793452287488

`∑[A063086(A288209(n+1)+∑[n])]`
-/

namespace A288444.P9734621793452287488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063086 (A288209 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288444.P9734621793452287488

/-! ## A288444.P11035360492664966069

`record[or(A035517(n), A112377(n))]`
-/

namespace A288444.P11035360492664966069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035517 n) (A112377 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288444.P11035360492664966069

/-! ## A288444.P4126957575137714406

`∑[A035096(Δ[A339855(n+1)])]`
-/

namespace A288444.P4126957575137714406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339855 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035096 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288444.P4126957575137714406

/-! ## A288444.P282202157291990769

`eq[A083382(n+4), A083912(n+1)]`
-/

namespace A288444.P282202157291990769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083382 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083912 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288444.P282202157291990769

/-! ## A288444.P5891470414646433037

`lt[A267562(A000040(n+1)), 4^(n%2)]`
-/

namespace A288444.P5891470414646433037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267562 (A000040 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288444.P5891470414646433037

/-!
# A288445: Numbers k such that k!6 + 18 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288445, there is no canonical definition to state claims against.
-/

/-! ## A288445.P9215448503504581414

`eq[A043537(A176744(n)+1), A077462(n)]`
-/

namespace A288445.P9215448503504581414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043537 (A176744 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288445.P9215448503504581414

/-! ## A288445.P364462167803410446

`lt[A326083(A307048(n+1)), A269075(n+1)]`
-/

namespace A288445.P364462167803410446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326083 (A307048 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269075 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288445.P364462167803410446

/-! ## A288445.P6415819448862852028

`eq[2, A000001(7*7*n)]`
-/

namespace A288445.P6415819448862852028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (7 * (7 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288445.P6415819448862852028

/-! ## A288445.P8028648044637665347

`p?[A346129(n+1)]-floor(acot(n))`
-/

namespace A288445.P8028648044637665347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A288445.P8028648044637665347

/-! ## A288445.P16736917688618033055

`eq[A040456(n), A327766(n)]`
-/

namespace A288445.P16736917688618033055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040456 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288445.P16736917688618033055

/-!
# A288446: Numbers k such that k!6 + 24 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288446, there is no canonical definition to state claims against.
-/

/-! ## A288446.P11409367258046453858

`p?[∑[A028902(A122618(3*n+4))%6]]`
-/

namespace A288446.P11409367258046453858
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028902 (A122618 (3 * n + 4)).toNat) 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288446.P11409367258046453858

/-!
# A288447: Numbers k such that k!6 + 27 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288447, there is no canonical definition to state claims against.
-/

/-! ## A288447.P1761340722289096582

`∑[(2*(col(n)+1))%A114249(n+3)]`
-/

namespace A288447.P1761340722289096582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * (SequenceMachineLib.triCol n + 1) : ℤ) (A114249 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288447.P1761340722289096582

/-! ## A288447.P16255006005336636286

`∑[(A351170(3*n+5)²+1)%5*(col(n)+1)]`
-/

namespace A288447.P16255006005336636286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351170 (3 * n + 5) ^ 2 + 1) 5 * (SequenceMachineLib.triCol n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288447.P16255006005336636286

/-! ## A288447.P2329469624639814827

`∑[(A057427(C(2*n, n)/(n+1))+1)*(col(n)+1)]`
-/

namespace A288447.P2329469624639814827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 (SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ))).toNat + 1) * (SequenceMachineLib.triCol n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288447.P2329469624639814827

/-! ## A288447.P6500452857623122549

`A077253(A110380(n+1))`
-/

namespace A288447.P6500452857623122549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077253 (A110380 (n + 1)).toNat

end

end A288447.P6500452857623122549

/-! ## A288447.P8995719805766853669

`∑[A331118(A175012(∑[n]))]`
-/

namespace A288447.P8995719805766853669
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331118 (A175012 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288447.P8995719805766853669

/-!
# A288449: Numbers k such that k!6 + 36 is prime, where k!6 is the sextuple factorial number (A085158 ).

The programs for A288449, there is no canonical definition to state claims against.
-/

/-! ## A288449.P7815896081454935007

`A335075(∑[A277536(n)!])`
-/

namespace A288449.P7815896081454935007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A277536 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335075 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288449.P7815896081454935007

/-! ## A288449.P4202010265317409256

`record[A171968(p?[A230631(n)])]`
-/

namespace A288449.P4202010265317409256
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230631 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171968 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288449.P4202010265317409256

/-! ## A288449.P5714714016679159998

`or(A001223(A309861(n)), A048297(n))`
-/

namespace A288449.P5714714016679159998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001223 (A309861 n).toNat) (A048297 n)

end

end A288449.P5714714016679159998

/-! ## A288449.P5005714049524775117

`or(A048297(n), A291168(A319628(n)))`
-/

namespace A288449.P5005714049524775117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048297 n) (A291168 (A319628 n).toNat)

end

end A288449.P5005714049524775117

/-! ## A288449.P14647676482774429727

`or(A048297(n), A064793(A129116(n+1)))`
-/

namespace A288449.P14647676482774429727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048297 n) (A064793 (A129116 (n + 1)).toNat)

end

end A288449.P14647676482774429727

/-!
# A288451: Numbers n such that !n + 7 is prime.

The programs for A288451, there is no canonical definition to state claims against.
-/

/-! ## A288451.P9065377118855334295

`eq[A029406(n+2), A029411(A029395(2*n))]`
-/

namespace A288451.P9065377118855334295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029406 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029411 (A029395 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288451.P9065377118855334295

/-! ## A288451.P5529805273518614270

`eq[A112798(n+2), A143974(A007947(2*n+5))]`
-/

namespace A288451.P5529805273518614270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143974 (A007947 (2 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288451.P5529805273518614270

/-!
# A288452: Pseudoperfect totient numbers: numbers n such that equal the sum of a subset of their iterated phi(n).

The programs for A288452, there is no canonical definition to state claims against.
-/

/-! ## A288452.P3346738603288656752

`lt[A001223(A316239(n+1)), A340793(n+1)]`
-/

namespace A288452.P3346738603288656752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A316239 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288452.P3346738603288656752

/-! ## A288452.P5241597087941754967

`lt[A335132(A335105(3*n+1)), A335153(n+1)]`
-/

namespace A288452.P5241597087941754967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335132 (A335105 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335153 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288452.P5241597087941754967

/-! ## A288452.P2430609491158384396

`lt[A100922(A002349(n+1)), A124625(n)]`
-/

namespace A288452.P2430609491158384396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100922 (A002349 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124625 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288452.P2430609491158384396

/-! ## A288452.P11518635877901144766

`lt[A257990(A243288(n+1)), A183063(n+1)]`
-/

namespace A288452.P11518635877901144766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A243288 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288452.P11518635877901144766

/-!
# A288454: Chebyshev coefficients of density of states of square lattice.

The programs for A288454, there is no canonical definition to state claims against.
-/

/-! ## A288454.P15282550806552872812

`A009117(n)*A092266(n)`
-/

namespace A288454.P15282550806552872812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009117 n * A092266 n

end

end A288454.P15282550806552872812

/-! ## A288454.P6709882370037317138

`A063886(n)²*A009117(n)`
-/

namespace A288454.P6709882370037317138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 n ^ 2 * A009117 n

end

end A288454.P6709882370037317138

/-! ## A288454.P12663093000446521438

`A304940(n)²/A280560(n)`
-/

namespace A288454.P12663093000446521438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304940 n ^ 2 : ℚ) / (A280560 n : ℚ)

end

end A288454.P12663093000446521438

/-! ## A288454.P1589723849947318684

`A092266(n)*A347596(2*n)`
-/

namespace A288454.P1589723849947318684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092266 n * A347596 (2 * n)

end

end A288454.P1589723849947318684

/-! ## A288454.P13897925259897088006

`A063886(n)²*A347596(2*n)`
-/

namespace A288454.P13897925259897088006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 n ^ 2 * A347596 (2 * n)

end

end A288454.P13897925259897088006

/-!
# A288460: Chebyshev coefficients of density of states of triangular lattice.

The programs for A288460, there is no canonical definition to state claims against.
-/

/-! ## A288460.P1723360557912943041

`A259657((p?[4*n+1]+p?[4*n-1])*A101478(n))`
-/

namespace A288460.P1723360557912943041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259657 (((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)) * A101478 n).toNat

end

end A288460.P1723360557912943041

/-!
# A288462: Fixed point of the mapping 00->0101, 1->10, starting with 00.

The programs for A288462, the canonical program `A288462.P17086845130910843858` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288462 has offset 1).

The definition of A288462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288462.P8436275992083835832

`Δ[fp[A288464(n+1)]]`
-/

namespace A288462.P8436275992083835832
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288464 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288462.P8436275992083835832

namespace A288462

/-- `Δ[fp[A288464(n+1)]]` -/
def P8436275992083835832.Spec : Prop :=
  ∀ n, P8436275992083835832.a n = A288462 (n + 1)

end A288462

/-! ## A288462.P14856860442104539673

`char[A288464(1+n)-1]`
-/

namespace A288462.P14856860442104539673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288464 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288462.P14856860442104539673

namespace A288462

/-- `char[A288464(1+n)-1]` -/
def P14856860442104539673.Spec : Prop :=
  ∀ n, (P14856860442104539673.a n : ℤ) = A288462 (n + 1)

end A288462

/-! ## A288462.P17086845130910843858

`1-char[A288463(n+1)-1]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A288462

/-- `1-char[A288463(n+1)-1]` -/
def P17086845130910843858.Spec : Prop :=
  ∀ n, P17086845130910843858.a n = A288462 (n + 1)

theorem P17086845130910843858.correct : P17086845130910843858.Spec := by
  intro n
  simp only [A288462, Nat.add_sub_cancel]

end A288462

/-! ## A288462.P16584625943476449429

`A276794(A351631(n+2)-2)`
-/

namespace A288462.P16584625943476449429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276794 (A351631 (n + 2) - 2).toNat

end

end A288462.P16584625943476449429

namespace A288462

/-- `A276794(A351631(n+2)-2)` -/
def P16584625943476449429.Spec : Prop :=
  ∀ n, P16584625943476449429.a n = A288462 (n + 1)

end A288462

/-! ## A288462.P16423879559932133007

`4%A277745(lt[0, A080843(n)])`
-/

namespace A288462.P16423879559932133007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 4 (A277745 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n))

end

end A288462.P16423879559932133007

namespace A288462

/-- `4%A277745(lt[0, A080843(n)])` -/
def P16423879559932133007.Spec : Prop :=
  ∀ n, P16423879559932133007.a n = A288462 (n + 1)

end A288462

/-!
# A288463: Positions of 0 in A288462; complement of A288464.

The programs for A288463, the canonical program `A288463.P14445574240156194646` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288463 has offset 1).

The definition of A288463 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288463.P11838368780359228274

`eq[2, A059832(n)]-n`
-/

namespace A288463.P11838368780359228274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059832 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A288463.P11838368780359228274

namespace A288463

/-- `eq[2, A059832(n)]-n` -/
def P11838368780359228274.Spec : Prop :=
  ∀ n, P11838368780359228274.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P9423968731156729561

`comp[A288464(n+1)-1]+1`
-/

namespace A288463.P9423968731156729561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288464 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288463.P9423968731156729561

namespace A288463

/-- `comp[A288464(n+1)-1]+1` -/
def P9423968731156729561.Spec : Prop :=
  ∀ n, (P9423968731156729561.a n : ℤ) = A288463 (n + 1)

end A288463

/-! ## A288463.P12628826436761427359

`A001489(n)+eq[2, A059832(n)]`
-/

namespace A288463.P12628826436761427359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059832 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A288463.P12628826436761427359

namespace A288463

/-- `A001489(n)+eq[2, A059832(n)]` -/
def P12628826436761427359.Spec : Prop :=
  ∀ n, P12628826436761427359.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P14445574240156194646

`A351631(n+1)-A385533(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A288463

/-- `A351631(n+1)-A385533(n+1)` -/
def P14445574240156194646.Spec : Prop :=
  ∀ n, P14445574240156194646.a n = A288463 (n + 1)

theorem P14445574240156194646.correct : P14445574240156194646.Spec := by
  intro n
  simp only [A288463, Nat.add_sub_cancel]

end A288463

/-! ## A288463.P14302736023829151529

`A140100(eq[(n+1)*A276791(n), A276791(n)]+1)`
-/

namespace A288463.P14302736023829151529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A276791 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276791 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140100 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A288463.P14302736023829151529

namespace A288463

/-- `A140100(eq[(n+1)*A276791(n), A276791(n)]+1)` -/
def P14302736023829151529.Spec : Prop :=
  ∀ n, P14302736023829151529.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P17970910546367312069

`record[xor(n+1, -A288462(n+1))]`
-/

namespace A288463.P17970910546367312069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (-A288462 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288463.P17970910546367312069

namespace A288463

/-- `record[xor(n+1, -A288462(n+1))]` -/
def P17970910546367312069.Spec : Prop :=
  ∀ n, P17970910546367312069.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P6711806737919109810

`A003144(A351631(n+1)+1)-A351631(n+1)`
-/

namespace A288463.P6711806737919109810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003144 (A351631 (n + 1) + 1).toNat - A351631 (n + 1)

end

end A288463.P6711806737919109810

namespace A288463

/-- `A003144(A351631(n+1)+1)-A351631(n+1)` -/
def P6711806737919109810.Spec : Prop :=
  ∀ n, P6711806737919109810.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P8055848358390538463

`eq[1, A059835(n)]-n`
-/

namespace A288463.P8055848358390538463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059835 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A288463.P8055848358390538463

namespace A288463

/-- `eq[1, A059835(n)]-n` -/
def P8055848358390538463.Spec : Prop :=
  ∀ n, P8055848358390538463.a n = A288463 (n + 1)

end A288463

/-! ## A288463.P358141660396717069

`A351631(n+1)+1-A353090(n+1)`
-/

namespace A288463.P358141660396717069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351631 (n + 1) + (1 - A353090 (n + 1))

end

end A288463.P358141660396717069

namespace A288463

/-- `A351631(n+1)+1-A353090(n+1)` -/
def P358141660396717069.Spec : Prop :=
  ∀ n, P358141660396717069.a n = A288463 (n + 1)

end A288463

/-!
# A288464: Positions of 1 in A288462; complement of A288463.

The programs for A288464, the canonical program `A288464.P6763049980737922959` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288464 has offset 1).

The definition of A288464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288464.P6763049980737922959

`record[(A140100(n+1)+1)/A305393(n+1)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A288464

/-- `record[(A140100(n+1)+1)/A305393(n+1)]` -/
def P6763049980737922959.Spec : Prop :=
  ∀ n, P6763049980737922959.a n = (A288464 (n + 1) : ℚ)

end A288464

/-! ## A288464.P9721648112121874169

`record[A140100(n+1)+A305393(n+1)-A276794(n)]`
-/

namespace A288464.P9721648112121874169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140100 (n + 1) + (A305393 (n + 1) - A276794 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288464.P9721648112121874169

namespace A288464

/-- `record[A140100(n+1)+A305393(n+1)-A276794(n)]` -/
def P9721648112121874169.Spec : Prop :=
  ∀ n, P9721648112121874169.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P4141934056418656803

`record[(n+2)*A288462(n+2)]`
-/

namespace A288464.P4141934056418656803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288462 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288464.P4141934056418656803

namespace A288464

/-- `record[(n+2)*A288462(n+2)]` -/
def P4141934056418656803.Spec : Prop :=
  ∀ n, P4141934056418656803.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P10943032362387130935

`lt[n*char[A288463(n+1)], n]`
-/

namespace A288464.P10943032362387130935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288463 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A288464.P10943032362387130935

namespace A288464

/-- `lt[n*char[A288463(n+1)], n]` -/
def P10943032362387130935.Spec : Prop :=
  ∀ n, (P10943032362387130935.a n : ℤ) = A288464 (n + 1)

end A288464

/-! ## A288464.P12824627159782408707

`filter[A344180(n), A288462(#)]`
-/

namespace A288464.P12824627159782408707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P12824627159782408707

namespace A288464

/-- `filter[A344180(n), A288462(#)]` -/
def P12824627159782408707.Spec : Prop :=
  ∀ n, P12824627159782408707.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P18266266876087093079

`eq[char[A288463(n+1)], A000007(n)]`
-/

namespace A288464.P18266266876087093079
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288463 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288464.P18266266876087093079

namespace A288464

/-- `eq[char[A288463(n+1)], A000007(n)]` -/
def P18266266876087093079.Spec : Prop :=
  ∀ n, (P18266266876087093079.a n : ℤ) = A288464 (n + 1)

end A288464

/-! ## A288464.P16684002552808116959

`eq[char[A288463(n+1)], A000038(n)]`
-/

namespace A288464.P16684002552808116959
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288463 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288464.P16684002552808116959

namespace A288464

/-- `eq[char[A288463(n+1)], A000038(n)]` -/
def P16684002552808116959.Spec : Prop :=
  ∀ n, (P16684002552808116959.a n : ℤ) = A288464 (n + 1)

end A288464

/-! ## A288464.P7587720092397093491

`lt[char[A288463(n+1)], A057427(n)]`
-/

namespace A288464.P7587720092397093491
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288463 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A288464.P7587720092397093491

namespace A288464

/-- `lt[char[A288463(n+1)], A057427(n)]` -/
def P7587720092397093491.Spec : Prop :=
  ∀ n, (P7587720092397093491.a n : ℤ) = A288464 (n + 1)

end A288464

/-! ## A288464.P10711893265448445073

`filter[A092942(n+1), A288462(#)]`
-/

namespace A288464.P10711893265448445073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P10711893265448445073

namespace A288464

/-- `filter[A092942(n+1), A288462(#)]` -/
def P10711893265448445073.Spec : Prop :=
  ∀ n, P10711893265448445073.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P5809077929687644890

`filter[A282738(n), A288462(#)]`
-/

namespace A288464.P5809077929687644890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P5809077929687644890

namespace A288464

/-- `filter[A282738(n), A288462(#)]` -/
def P5809077929687644890.Spec : Prop :=
  ∀ n, P5809077929687644890.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P7019242883583599387

`filter[A152271(n), A288462(#)]`
-/

namespace A288464.P7019242883583599387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P7019242883583599387

namespace A288464

/-- `filter[A152271(n), A288462(#)]` -/
def P7019242883583599387.Spec : Prop :=
  ∀ n, P7019242883583599387.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P11281873292969989206

`filter[A158416(n), A288462(#)]`
-/

namespace A288464.P11281873292969989206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P11281873292969989206

namespace A288464

/-- `filter[A158416(n), A288462(#)]` -/
def P11281873292969989206.Spec : Prop :=
  ∀ n, P11281873292969989206.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P7674126401845659964

`filter[A038459(n+1), A288462(#)]`
-/

namespace A288464.P7674126401845659964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P7674126401845659964

namespace A288464

/-- `filter[A038459(n+1), A288462(#)]` -/
def P7674126401845659964.Spec : Prop :=
  ∀ n, P7674126401845659964.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P2097527558618571765

`filter[A133622(n+1), A288462(#)]`
-/

namespace A288464.P2097527558618571765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P2097527558618571765

namespace A288464

/-- `filter[A133622(n+1), A288462(#)]` -/
def P2097527558618571765.Spec : Prop :=
  ∀ n, P2097527558618571765.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P6823775455098934495

`filter[A174571(n+1), A288462(#)]`
-/

namespace A288464.P6823775455098934495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P6823775455098934495

namespace A288464

/-- `filter[A174571(n+1), A288462(#)]` -/
def P6823775455098934495.Spec : Prop :=
  ∀ n, P6823775455098934495.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P11590842952265577193

`filter[A332864(n+1), A288462(#)]`
-/

namespace A288464.P11590842952265577193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288462 (f1 j).toNat = 1) n)

end

end A288464.P11590842952265577193

namespace A288464

/-- `filter[A332864(n+1), A288462(#)]` -/
def P11590842952265577193.Spec : Prop :=
  ∀ n, P11590842952265577193.a n = A288464 (n + 1)

end A288464

/-! ## A288464.P3102598583515047898

`eq[1, A288462(A088917(n²)+n)]`
-/

namespace A288464.P3102598583515047898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288462 (A088917 (n ^ 2) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288464.P3102598583515047898

namespace A288464

/-- `eq[1, A288462(A088917(n²)+n)]` -/
def P3102598583515047898.Spec : Prop :=
  ∀ n, (P3102598583515047898.a n : ℤ) = A288464 (n + 1)

end A288464

/-! ## A288464.P16324252401694167185

`eq[1, A288462(xor(n, A088917(n²)))]`
-/

namespace A288464.P16324252401694167185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288462 (Int.xor (n : ℤ) (A088917 (n ^ 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288464.P16324252401694167185

namespace A288464

/-- `eq[1, A288462(xor(n, A088917(n²)))]` -/
def P16324252401694167185.Spec : Prop :=
  ∀ n, (P16324252401694167185.a n : ℤ) = A288464 (n + 1)

end A288464

/-!
# A288465: a(n) = 2*a(n-1) - a(n-4), where a(0) = 2, a(1) = 4, a(2) = 6, a(3) = 10.

The programs for A288465, the canonical program `A288465.P10766072589659846593` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288465 has offset 0).

The definition of A288465 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-a(n-4)` (program `A288465.P10766072589659846593`, by `A288465.P10766072589659846593.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288465.P11272619680864042623

`ogf((2-2x^2-2x^3)/(1-2x+x^4))`
-/

namespace A288465.P11272619680864042623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -2, -2] [1, -2, 0, 0, 1] n

end

end A288465.P11272619680864042623

namespace A288465

/-- `ogf((2-2x^2-2x^3)/(1-2x+x^4))` -/
def P11272619680864042623.Spec : Prop :=
  ∀ n, P11272619680864042623.a n = A288465 n

/-- Found by the tactic `generating_function`. -/
theorem P11272619680864042623.correct : P11272619680864042623.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288465, Nat.add_sub_cancel, A288465.P11272619680864042623.a, A288465.P10766072589659846593.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288465

/-! ## A288465.P10766072589659846593

`2*a(n-1)-a(n-4)` with `a(0)=2, a(1)=4, a(2)=6, a(3)=10`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288465

/-- `2*a(n-1)-a(n-4)` -/
def P10766072589659846593.Spec : Prop :=
  ∀ n, P10766072589659846593.a n = A288465 n

theorem P10766072589659846593.correct : P10766072589659846593.Spec := by
  intro n
  simp only [A288465]

end A288465

/-! ## A288465.P13035979105717070127

`A000073(n+1)+A000073(n+3)+1`
-/

namespace A288465.P13035979105717070127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 1) + A000073 (n + 3) + 1

end

end A288465.P13035979105717070127

namespace A288465

/-- `A000073(n+1)+A000073(n+3)+1` -/
def P13035979105717070127.Spec : Prop :=
  ∀ n, P13035979105717070127.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13035979105717070127.correct : P13035979105717070127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P13035979105717070127.a, A288465.P10766072589659846593.a] [A000073, A000073.P7141908421961241923.a]

end A288465

/-! ## A288465.P9825788772858775587

`a(n-1)+a(n-2)+a(n-3)-2` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A288465.P9825788772858775587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3) - 2

end

end A288465.P9825788772858775587

namespace A288465

/-- `a(n-1)+a(n-2)+a(n-3)-2` -/
def P9825788772858775587.Spec : Prop :=
  ∀ n, P9825788772858775587.a n = A288465 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9825788772858775587.correct : P9825788772858775587.Spec := by
  sequence_tactic Tactics.keepers_merged [A288465] [A288465.P9825788772858775587.a, A288465.P10766072589659846593.a] []

end A288465

/-! ## A288465.P10299219529556401563

`1+A000213(2+n)`
-/

namespace A288465.P10299219529556401563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000213 (2 + n)

end

end A288465.P10299219529556401563

namespace A288465

/-- `1+A000213(2+n)` -/
def P10299219529556401563.Spec : Prop :=
  ∀ n, P10299219529556401563.a n = A288465 n

end A288465

/-! ## A288465.P15368175834248068882

`2*(A008937(n)+1)`
-/

namespace A288465.P15368175834248068882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008937 n + 1)

end

end A288465.P15368175834248068882

namespace A288465

/-- `2*(A008937(n)+1)` -/
def P15368175834248068882.Spec : Prop :=
  ∀ n, P15368175834248068882.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15368175834248068882.correct : P15368175834248068882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P15368175834248068882.a, A288465.P10766072589659846593.a] [A008937, A008937.P15076862289702076287.a]

end A288465

/-! ## A288465.P4253202333628219165

`2*A192804(n+2)`
-/

namespace A288465.P4253202333628219165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192804 (n + 2)

end

end A288465.P4253202333628219165

namespace A288465

/-- `2*A192804(n+2)` -/
def P4253202333628219165.Spec : Prop :=
  ∀ n, P4253202333628219165.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4253202333628219165.correct : P4253202333628219165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P4253202333628219165.a, A288465.P10766072589659846593.a] [A192804, A192804.P8468806043529360004.a]

end A288465

/-! ## A288465.P10382502686552082502

`∑[A354784(n+1)]+2`
-/

namespace A288465.P10382502686552082502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A288465.P10382502686552082502

namespace A288465

/-- `∑[A354784(n+1)]+2` -/
def P10382502686552082502.Spec : Prop :=
  ∀ n, P10382502686552082502.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10382502686552082502.correct : P10382502686552082502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P10382502686552082502.f1, A288465.P10382502686552082502.a, A288465.P10766072589659846593.a] [A354784, A354784.P12902616897900981970.a]

end A288465

/-! ## A288465.P370980269568100102

`2*(A317200(n+2)-1)`
-/

namespace A288465.P370980269568100102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A317200 (n + 2) - 1)

end

end A288465.P370980269568100102

namespace A288465

/-- `2*(A317200(n+2)-1)` -/
def P370980269568100102.Spec : Prop :=
  ∀ n, P370980269568100102.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P370980269568100102.correct : P370980269568100102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P370980269568100102.a, A288465.P10766072589659846593.a] [A317200, A317200.P13391794210511876373.a]

end A288465

/-! ## A288465.P1294430674279954047

`2*(∑[∑[A001590(n)]]+1)`
-/

namespace A288465.P1294430674279954047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A288465.P1294430674279954047

namespace A288465

/-- `2*(∑[∑[A001590(n)]]+1)` -/
def P1294430674279954047.Spec : Prop :=
  ∀ n, P1294430674279954047.a n = A288465 n

end A288465

/-! ## A288465.P9990868058605188967

`2*(∑[A000073(n+1)]+1)`
-/

namespace A288465.P9990868058605188967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A288465.P9990868058605188967

namespace A288465

/-- `2*(∑[A000073(n+1)]+1)` -/
def P9990868058605188967.Spec : Prop :=
  ∀ n, P9990868058605188967.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9990868058605188967.correct : P9990868058605188967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P9990868058605188967.f1, A288465.P9990868058605188967.a, A288465.P10766072589659846593.a] [A000073, A000073.P7141908421961241923.a]

end A288465

/-! ## A288465.P481265688516301682

`A054668(n+1)+A040000(n)`
-/

namespace A288465.P481265688516301682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054668 (n + 1) + A040000 n

end

end A288465.P481265688516301682

namespace A288465

/-- `A054668(n+1)+A040000(n)` -/
def P481265688516301682.Spec : Prop :=
  ∀ n, P481265688516301682.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P481265688516301682.correct : P481265688516301682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P481265688516301682.a, A288465.P10766072589659846593.a] [A040000, A040000.P13981935369101830614.a, A054668, A054668.P2809592471669321277.a]

end A288465

/-! ## A288465.P2590276096442012596

`A354080(n)+1-A001590(n)`
-/

namespace A288465.P2590276096442012596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354080 n + (1 - A001590 n)

end

end A288465.P2590276096442012596

namespace A288465

/-- `A354080(n)+1-A001590(n)` -/
def P2590276096442012596.Spec : Prop :=
  ∀ n, P2590276096442012596.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2590276096442012596.correct : P2590276096442012596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P2590276096442012596.a, A288465.P10766072589659846593.a] [A001590, A001590.P10373931554695472874.a, A354080, A354080.P15343182891076839286.a]

end A288465

/-! ## A288465.P3956913769425709916

`∑[2*A000073(A254667(n+1))]`
-/

namespace A288465.P3956913769425709916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000073 (A254667 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288465.P3956913769425709916

namespace A288465

/-- `∑[2*A000073(A254667(n+1))]` -/
def P3956913769425709916.Spec : Prop :=
  ∀ n, P3956913769425709916.a n = A288465 n

end A288465

/-! ## A288465.P17086529671244410263

`2*(A000073(n)+∑[A081172(n)])`
-/

namespace A288465.P17086529671244410263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000073 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288465.P17086529671244410263

namespace A288465

/-- `2*(A000073(n)+∑[A081172(n)])` -/
def P17086529671244410263.Spec : Prop :=
  ∀ n, P17086529671244410263.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17086529671244410263.correct : P17086529671244410263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P17086529671244410263.f1, A288465.P17086529671244410263.a, A288465.P10766072589659846593.a] [A000073, A000073.P7141908421961241923.a, A081172, A081172.P8597232712458185604.a]

end A288465

/-! ## A288465.P1933001148942091964

`2*(∑[A141036(n)]-A000213(n))`
-/

namespace A288465.P1933001148942091964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A000213 n)

end

end A288465.P1933001148942091964

namespace A288465

/-- `2*(∑[A141036(n)]-A000213(n))` -/
def P1933001148942091964.Spec : Prop :=
  ∀ n, P1933001148942091964.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1933001148942091964.correct : P1933001148942091964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P1933001148942091964.f1, A288465.P1933001148942091964.a, A288465.P10766072589659846593.a] [A000213, A000213.P15684087444544399495.a, A141036, A141036.P12016863932233638323.a]

end A288465

/-! ## A288465.P12576935010857336790

`A007486(n+1)+A000073(n)+1`
-/

namespace A288465.P12576935010857336790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007486 (n + 1) + (A000073 n + 1)

end

end A288465.P12576935010857336790

namespace A288465

/-- `A007486(n+1)+A000073(n)+1` -/
def P12576935010857336790.Spec : Prop :=
  ∀ n, P12576935010857336790.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12576935010857336790.correct : P12576935010857336790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P12576935010857336790.a, A288465.P10766072589659846593.a] [A000073, A000073.P7141908421961241923.a, A007486, A007486.P6508023998789392467.a]

end A288465

/-! ## A288465.P9161564741168439307

`A054668(n+1)+A036453(n+1)`
-/

namespace A288465.P9161564741168439307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054668 (n + 1) + A036453 (n + 1)

end

end A288465.P9161564741168439307

namespace A288465

/-- `A054668(n+1)+A036453(n+1)` -/
def P9161564741168439307.Spec : Prop :=
  ∀ n, P9161564741168439307.a n = A288465 n

end A288465

/-! ## A288465.P4106772082665927526

`A106524(A038573(n))+A054668(n+1)`
-/

namespace A288465.P4106772082665927526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106524 (A038573 n).toNat + A054668 (n + 1)

end

end A288465.P4106772082665927526

namespace A288465

/-- `A106524(A038573(n))+A054668(n+1)` -/
def P4106772082665927526.Spec : Prop :=
  ∀ n, P4106772082665927526.a n = A288465 n

end A288465

/-! ## A288465.P1390872131369125065

`A288599(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A288465.P1390872131369125065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A288599 (n + 1) - a (n - 1)

end

end A288465.P1390872131369125065

namespace A288465

/-- `A288599(n+1)-a(n-1)` -/
def P1390872131369125065.Spec : Prop :=
  ∀ n, P1390872131369125065.a n = A288465 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1390872131369125065.correct : P1390872131369125065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288465] [A288465.P1390872131369125065.a, A288465.P10766072589659846593.a] [A288599, A288599.P15833561674118319308.a]

end A288465

/-!
# A288466: Fixed point of the mapping 00->0101, 1->010, starting with 00.

The programs for A288466, there is no canonical definition to state claims against.
-/

/-! ## A288466.P47079607537022275

`Δ[fp[A288468(n+1)]]`
-/

namespace A288466.P47079607537022275
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288468 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288466.P47079607537022275

/-! ## A288466.P248351646453343054

`char[A288468(1+n)-1]`
-/

namespace A288466.P248351646453343054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288468 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288466.P248351646453343054

/-! ## A288466.P954671623665607495

`A180198(n)%A245920(A069907(n))`
-/

namespace A288466.P954671623665607495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A180198 n) (A245920 (A069907 n).toNat)

end

end A288466.P954671623665607495

/-! ## A288466.P10456555843760068812

`A079944(∑[5+A000041(n)])`
-/

namespace A288466.P10456555843760068812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 + A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079944 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288466.P10456555843760068812

/-! ## A288466.P11845344818163812224

`A341334(A239110(n)*A284684(n+1)+1)`
-/

namespace A288466.P11845344818163812224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341334 (A239110 n * A284684 (n + 1) + 1).toNat

end

end A288466.P11845344818163812224

/-!
# A288467: Positions of 0 in A288466; complement of A288468.

The programs for A288467, there is no canonical definition to state claims against.
-/

/-! ## A288467.P6599054001285657386

`comp[A288468(n+1)-1]+1`
-/

namespace A288467.P6599054001285657386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288468 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288467.P6599054001285657386

/-! ## A288467.P16659851962508615058

`a(n-1)+A288466(a(n-1)+1)+1` with `a(0)=1`
-/

namespace A288467.P16659851962508615058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A288466 (a (n - 1) + 1).toNat + 1)

end

end A288467.P16659851962508615058

/-! ## A288467.P13928001511642279774

`record[or(n+1, -A288466(n+1))]`
-/

namespace A288467.P13928001511642279774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (-A288466 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288467.P13928001511642279774

/-! ## A288467.P11630971141759254846

`record[A020703(A020703(n+1)-A288466(n+1))]`
-/

namespace A288467.P11630971141759254846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (A020703 (n + 1) - A288466 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288467.P11630971141759254846

/-! ## A288467.P10441550420034604864

`eq[A172336(n)*A288466(n+1), A288466(n+1)]+1`
-/

namespace A288467.P10441550420034604864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172336 n * A288466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288467.P10441550420034604864

/-! ## A288467.P15780601643371809140

`eq[A288466(n+1)+A099774(n+1), A099774(n+1)]+1`
-/

namespace A288467.P15780601643371809140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1) + A099774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099774 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288467.P15780601643371809140

/-! ## A288467.P13454019435135427035

`eq[A288466(n+1)+A288257(n+1), A288257(n+1)]+1`
-/

namespace A288467.P13454019435135427035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1) + A288257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288257 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288467.P13454019435135427035

/-! ## A288467.P13861053703323894379

`eq[A052220(n+1)*A288466(n+1), A288466(n+1)]+1`
-/

namespace A288467.P13861053703323894379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052220 (n + 1) * A288466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A288467.P13861053703323894379

/-! ## A288467.P9648677183813866313

`A000720(p?[A288466(n+1)+A000040(n+1)])`
-/

namespace A288467.P9648677183813866313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288467.P9648677183813866313

/-! ## A288467.P8376939711536967553

`comp[(n+1)*A288466(n+1)]`
-/

namespace A288467.P8376939711536967553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A288466 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288467.P8376939711536967553

/-!
# A288468: Positions of 1 in A288466; complement of A288467.

The programs for A288468, there is no canonical definition to state claims against.
-/

/-! ## A288468.P2476559327051924149

`comp[A288467(n+1)-1]+1`
-/

namespace A288468.P2476559327051924149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288467 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288468.P2476559327051924149

/-! ## A288468.P5927033338429729761

`comp[A288466(n+1)+n]+1`
-/

namespace A288468.P5927033338429729761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288466 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288468.P5927033338429729761

/-! ## A288468.P13379652076419887526

`filter[A116966(n), A288466(#)]`
-/

namespace A288468.P13379652076419887526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P13379652076419887526

/-! ## A288468.P2929107276901599219

`filter[A344180(n), A288466(#)]`
-/

namespace A288468.P2929107276901599219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P2929107276901599219

/-! ## A288468.P6442019788470720658

`filter[A014681(n+1), A288466(#)]`
-/

namespace A288468.P6442019788470720658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P6442019788470720658

/-! ## A288468.P92291157149652636

`filter[A080782(n+1), A288466(#)]`
-/

namespace A288468.P92291157149652636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P92291157149652636

/-! ## A288468.P5731916507702824199

`filter[A103889(n+1), A288466(#)]`
-/

namespace A288468.P5731916507702824199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P5731916507702824199

/-! ## A288468.P12373167187522567341

`filter[A109451(n+1), A288466(#)]`
-/

namespace A288468.P12373167187522567341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P12373167187522567341

/-! ## A288468.P6224786817020292163

`filter[A113790(n+1), A288466(#)]`
-/

namespace A288468.P6224786817020292163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113790 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P6224786817020292163

/-! ## A288468.P5820660444668061635

`filter[A064429(n+1), A288466(#)]`
-/

namespace A288468.P5820660444668061635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P5820660444668061635

/-! ## A288468.P17493753996988214326

`filter[A065190(n+1), A288466(#)]`
-/

namespace A288468.P17493753996988214326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P17493753996988214326

/-! ## A288468.P1847025921101686282

`filter[A080412(n+1), A288466(#)]`
-/

namespace A288468.P1847025921101686282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P1847025921101686282

/-! ## A288468.P3717004439829171365

`A000720(p?[A000040(n+1)*A288466(n+1)])`
-/

namespace A288468.P3717004439829171365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A288466 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288468.P3717004439829171365

/-! ## A288468.P9294325081796568994

`filter[A092942(n+1), A288466(#)]`
-/

namespace A288468.P9294325081796568994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P9294325081796568994

/-! ## A288468.P10155827115245017502

`filter[A282738(n), A288466(#)]`
-/

namespace A288468.P10155827115245017502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P10155827115245017502

/-! ## A288468.P17245315230722476005

`filter[A152271(n), A288466(#)]`
-/

namespace A288468.P17245315230722476005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P17245315230722476005

/-! ## A288468.P3810977889810354250

`filter[A158416(n), A288466(#)]`
-/

namespace A288468.P3810977889810354250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P3810977889810354250

/-! ## A288468.P6015651682083435001

`filter[A038459(n+1), A288466(#)]`
-/

namespace A288468.P6015651682083435001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P6015651682083435001

/-! ## A288468.P5978104656138877801

`filter[A006085(2*n+1), A288466(#)]`
-/

namespace A288468.P5978104656138877801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006085 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P5978104656138877801

/-! ## A288468.P1671770895417613585

`filter[A332864(n+1), A288466(#)]`
-/

namespace A288468.P1671770895417613585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288466 (f1 j).toNat = 1) n)

end

end A288468.P1671770895417613585

/-!
# A288469: a(n) = n if n is a nonprime, otherwise take the prime index of n and repeat until you get a nonprime which is then a(n).

The programs for A288469, the canonical program `A288469.P18109802138600122928` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288469 has offset 1).

The definition of A288469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288469.P18109802138600122928

`n+1+A010051(n+1)*(a(A000720(n+1)-1)-(n+1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288469

/-- `n+1+A010051(n+1)*(a(A000720(n+1)-1)-(n+1))` -/
def P18109802138600122928.Spec : Prop :=
  ∀ n, P18109802138600122928.a n = A288469 (n + 1)

theorem P18109802138600122928.correct : P18109802138600122928.Spec := by
  intro n
  simp only [A288469, Nat.add_sub_cancel]

end A288469

/-! ## A288469.P8692121757100567732

`A018252(A022447(1+n))`
-/

namespace A288469.P8692121757100567732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A022447 (1 + n)).toNat

end

end A288469.P8692121757100567732

namespace A288469

/-- `A018252(A022447(1+n))` -/
def P8692121757100567732.Spec : Prop :=
  ∀ n, P8692121757100567732.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P2510513187645613040

`A141468(A022447(1+n)+1)`
-/

namespace A288469.P2510513187645613040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A022447 (1 + n) + 1).toNat

end

end A288469.P2510513187645613040

namespace A288469

/-- `A141468(A022447(1+n)+1)` -/
def P2510513187645613040.Spec : Prop :=
  ∀ n, P2510513187645613040.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P6689387831127835628

`Δ[A101203(n)+a(A000720(n))]` with `a(0)=1`
-/

namespace A288469.P6689387831127835628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A101203 n + f1 (A000720 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288469.P6689387831127835628

namespace A288469

/-- `Δ[A101203(n)+a(A000720(n))]` -/
def P6689387831127835628.Spec : Prop :=
  ∀ n, P6689387831127835628.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P16661342620932483443

`A227413(A000265(A135141(n+1)))`
-/

namespace A288469.P16661342620932483443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227413 (A000265 (A135141 (n + 1)).toNat).toNat

end

end A288469.P16661342620932483443

namespace A288469

/-- `A227413(A000265(A135141(n+1)))` -/
def P16661342620932483443.Spec : Prop :=
  ∀ n, P16661342620932483443.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P340210159581041473

`A175027(A175027(A175027(A175027(A175027(n+1)))))`
-/

namespace A288469.P340210159581041473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175027 (A175027 (A175027 (A175027 (A175027 (n + 1)).toNat).toNat).toNat).toNat

end

end A288469.P340210159581041473

namespace A288469

/-- `A175027(A175027(A175027(A175027(A175027(n+1)))))` -/
def P340210159581041473.Spec : Prop :=
  ∀ n, P340210159581041473.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P10989802944478395246

`A104741(A101184(n+1))`
-/

namespace A288469.P10989802944478395246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104741 (A101184 (n + 1)).toNat

end

end A288469.P10989802944478395246

namespace A288469

/-- `A104741(A101184(n+1))` -/
def P10989802944478395246.Spec : Prop :=
  ∀ n, P10989802944478395246.a n = A288469 (n + 1)

end A288469

/-! ## A288469.P7116333010470747214

`filter[A104741(n+1), A005171(#)]`
-/

namespace A288469.P7116333010470747214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104741 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A288469.P7116333010470747214

namespace A288469

/-- `filter[A104741(n+1), A005171(#)]` -/
def P7116333010470747214.Spec : Prop :=
  ∀ n, P7116333010470747214.a n = A288469 (n + 1)

end A288469

/-!
# A288470: a(n) = Sum_{k=0..n} binomial(n,k)*binomial(2*n,2*k).

The programs for A288470, the canonical program `A288470.P1357531485107721779` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288470 has offset 0).

The definition of A288470 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(2*n, 2*#)]` (program `A288470.P1357531485107721779`, by `A288470.P1357531485107721779.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288470.P1357531485107721779

`∑{#}[n, C(n, #)*C(2*n, 2*#)]`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288470

/-- `∑{#}[n, C(n, #)*C(2*n, 2*#)]` -/
def P1357531485107721779.Spec : Prop :=
  ∀ n, (P1357531485107721779.a n : ℤ) = A288470 n

theorem P1357531485107721779.correct : P1357531485107721779.Spec := by
  intro n
  simp only [A288470]

end A288470

/-! ## A288470.P8714958773200901220

`A047194(A008486(n))+1`
-/

namespace A288470.P8714958773200901220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047194 (A008486 n).toNat + 1

end

end A288470.P8714958773200901220

namespace A288470

/-- `A047194(A008486(n))+1` -/
def P8714958773200901220.Spec : Prop :=
  ∀ n, P8714958773200901220.a n = A288470 n

end A288470

/-! ## A288470.P12058559165424294144

`A040000(n)*A071943(A001105(n))`
-/

namespace A288470.P12058559165424294144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A071943 (A001105 n).toNat

end

end A288470.P12058559165424294144

namespace A288470

/-- `A040000(n)*A071943(A001105(n))` -/
def P12058559165424294144.Spec : Prop :=
  ∀ n, P12058559165424294144.a n = A288470 n

end A288470

/-! ## A288470.P5135608255652948937

`(A178334(n)+1)*A071943(A001105(n))`
-/

namespace A288470.P5135608255652948937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A178334 n + 1) * A071943 (A001105 n).toNat

end

end A288470.P5135608255652948937

namespace A288470

/-- `(A178334(n)+1)*A071943(A001105(n))` -/
def P5135608255652948937.Spec : Prop :=
  ∀ n, P5135608255652948937.a n = A288470 n

end A288470

/-! ## A288470.P7200111078994102084

`(2-A000007(n))*A071943(A001105(n))`
-/

namespace A288470.P7200111078994102084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A071943 (A001105 n).toNat

end

end A288470.P7200111078994102084

namespace A288470

/-- `(2-A000007(n))*A071943(A001105(n))` -/
def P7200111078994102084.Spec : Prop :=
  ∀ n, P7200111078994102084.a n = A288470 n

end A288470

/-! ## A288470.P5151254864015590941

`gcd(2, A000079(n))*A071943(A001105(n))`
-/

namespace A288470.P5151254864015590941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000079 n) : ℤ) * A071943 (A001105 n).toNat

end

end A288470.P5151254864015590941

namespace A288470

/-- `gcd(2, A000079(n))*A071943(A001105(n))` -/
def P5151254864015590941.Spec : Prop :=
  ∀ n, P5151254864015590941.a n = A288470 n

end A288470

/-! ## A288470.P4717399041862693526

`A103458(n)%3*A071943(A001105(n))`
-/

namespace A288470.P4717399041862693526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103458 n) 3 * A071943 (A001105 n).toNat

end

end A288470.P4717399041862693526

namespace A288470

/-- `A103458(n)%3*A071943(A001105(n))` -/
def P4717399041862693526.Spec : Prop :=
  ∀ n, P4717399041862693526.a n = A288470 n

end A288470

/-! ## A288470.P252807717813232894

`A071943(A001105(n))*A117625(A178334(n))`
-/

namespace A288470.P252807717813232894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071943 (A001105 n).toNat * A117625 (A178334 n).toNat

end

end A288470.P252807717813232894

namespace A288470

/-- `A071943(A001105(n))*A117625(A178334(n))` -/
def P252807717813232894.Spec : Prop :=
  ∀ n, P252807717813232894.a n = A288470 n

end A288470

/-!
# A288471: Exponents a(1), a(2), ... such that E_8, 1 + 480*q + 61920*q^2 + ... (A008410) is equal to (1-q)^a(1) (1-q^2)^a(2) (1-q^3)^a(3) ... .

The programs for A288471, there is no canonical definition to state claims against.
-/

/-! ## A288471.P8639420728051003047

`2*A110163(n+1)`
-/

namespace A288471.P8639420728051003047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110163 (n + 1)

end

end A288471.P8639420728051003047

/-! ## A288471.P18429973160539665590

`4*4*A289395(n+1)`
-/

namespace A288471.P18429973160539665590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (4 * A289395 (n + 1))

end

end A288471.P18429973160539665590

/-! ## A288471.P1914817229329254284

`2*(A192731(n+1)/3+8)`
-/

namespace A288471.P1914817229329254284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A192731 (n + 1) : ℚ) / 3 + 8)

end

end A288471.P1914817229329254284

/-! ## A288471.P11714516402826845582

`A110163(n+1)+A192731(n+1)/3+8`
-/

namespace A288471.P11714516402826845582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110163 (n + 1) : ℚ) + ((A192731 (n + 1) : ℚ) / 3 + 8)

end

end A288471.P11714516402826845582

/-! ## A288471.P1769825632804080461

`A110163(A000027(n+1))+A110163(n+1)`
-/

namespace A288471.P1769825632804080461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110163 (A000027 (n + 1)).toNat + A110163 (n + 1)

end

end A288471.P1769825632804080461

/-!
# A288473: 1-limiting word of the mapping 00->0101, 1->011, starting with 00.

The programs for A288473, there is no canonical definition to state claims against.
-/

/-! ## A288473.P11722157776717945879

`Δ[fp[A288475(n+1)]]`
-/

namespace A288473.P11722157776717945879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288475 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288473.P11722157776717945879

/-! ## A288473.P14191561749614128989

`char[A288475(1+n)-1]`
-/

namespace A288473.P14191561749614128989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288475 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288473.P14191561749614128989

/-! ## A288473.P16367246940449479064

`char[comp[A288474(n+1)-1]]`
-/

namespace A288473.P16367246940449479064
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288474 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288473.P16367246940449479064

/-! ## A288473.P1721936362699053096

`1-char[A288474(1+n)-1]`
-/

namespace A288473.P1721936362699053096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288474 (1 + n) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288473.P1721936362699053096

/-! ## A288473.P2927504918288045541

`4%Δ[A288552(1+n)]`
-/

namespace A288473.P2927504918288045541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 4 (f1 (n + 1) - f1 n)

end

end A288473.P2927504918288045541

/-! ## A288473.P17227616408970043431

`floor(Δ[A288552(n+1)]/3)`
-/

namespace A288473.P17227616408970043431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / 3⌋

end

end A288473.P17227616408970043431

/-! ## A288473.P6380866635390663710

`A006505(Δ[A288552(n+1)])`
-/

namespace A288473.P6380866635390663710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006505 (f1 (n + 1) - f1 n).toNat

end

end A288473.P6380866635390663710

/-! ## A288473.P15083035389249402607

`A006765(Δ[A288552(1+n)])`
-/

namespace A288473.P15083035389249402607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006765 (f1 (n + 1) - f1 n).toNat

end

end A288473.P15083035389249402607

/-! ## A288473.P3884223541681642071

`A049820(Δ[A288552(n+1)])`
-/

namespace A288473.P3884223541681642071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (f1 (n + 1) - f1 n).toNat

end

end A288473.P3884223541681642071

/-! ## A288473.P2278104958915018713

`A066602(Δ[A288552(n+1)])`
-/

namespace A288473.P2278104958915018713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066602 (f1 (n + 1) - f1 n).toNat

end

end A288473.P2278104958915018713

/-! ## A288473.P5456902396750414743

`A077608(Δ[A288552(n+1)])`
-/

namespace A288473.P5456902396750414743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077608 (f1 (n + 1) - f1 n).toNat

end

end A288473.P5456902396750414743

/-! ## A288473.P18400068387344317492

`A286059(Δ[A288552(n+1)])`
-/

namespace A288473.P18400068387344317492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286059 (f1 (n + 1) - f1 n).toNat

end

end A288473.P18400068387344317492

/-! ## A288473.P17366132680449380517

`A288520(Δ[A288552(n+1)])`
-/

namespace A288473.P17366132680449380517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288520 (f1 (n + 1) - f1 n).toNat

end

end A288473.P17366132680449380517

/-! ## A288473.P402333160358612807

`A288551(Δ[A288552(n+1)])`
-/

namespace A288473.P402333160358612807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288551 (f1 (n + 1) - f1 n).toNat

end

end A288473.P402333160358612807

/-! ## A288473.P4287948234900151161

`A288596(Δ[A288552(n+1)]²)`
-/

namespace A288473.P4287948234900151161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288596 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A288473.P4287948234900151161

/-! ## A288473.P5035412544993340417

`A037269(Δ[A288552(n+1)]+1)`
-/

namespace A288473.P5035412544993340417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037269 (f1 (n + 1) - f1 n + 1).toNat

end

end A288473.P5035412544993340417

/-! ## A288473.P12073835669190581826

`A065803(Δ[A288552(n+1)]+1)`
-/

namespace A288473.P12073835669190581826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065803 (f1 (n + 1) - f1 n + 1).toNat

end

end A288473.P12073835669190581826

/-! ## A288473.P7173925241624409845

`A135328(Δ[A288552(n+1)]-1)-1`
-/

namespace A288473.P7173925241624409845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135328 (f1 (n + 1) - f1 n - 1).toNat - 1

end

end A288473.P7173925241624409845

/-! ## A288473.P4839718455307986719

`2-A059268(Δ[2*A288552(n+1)])`
-/

namespace A288473.P4839718455307986719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288552 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A059268 (f1 (n + 1) - f1 n).toNat

end

end A288473.P4839718455307986719

/-!
# A288474: Positions of 0 in A288473; complement of A288475.

The programs for A288474, there is no canonical definition to state claims against.
-/

/-! ## A288474.P17844141541192477299

`eq[0, A288473(1+n)]+1`
-/

namespace A288474.P17844141541192477299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288474.P17844141541192477299

/-! ## A288474.P14119420628206577538

`lt[A288473(n+1), 1]+1`
-/

namespace A288474.P14119420628206577538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288474.P14119420628206577538

/-! ## A288474.P18206917106604879827

`lt[n*A288473(A028310(n)), n]`
-/

namespace A288474.P18206917106604879827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288473 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288474.P18206917106604879827

/-! ## A288474.P9721041365530632107

`record[(n+1)/A028242((n+1)*A288473(n+1))]`
-/

namespace A288474.P9721041365530632107
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A028242 ((n + 1 : ℤ) * A288473 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288474.P9721041365530632107

/-! ## A288474.P6286189729450876734

`A061395(p?[A288473(n+1)+A000040(n+1)])`
-/

namespace A288474.P6286189729450876734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288474.P6286189729450876734

/-! ## A288474.P5436876691617702759

`comp[n*A288473(A028310(n))]`
-/

namespace A288474.P5436876691617702759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288473 (A028310 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288474.P5436876691617702759

/-! ## A288474.P4129932474780600685

`comp[A000027(n+1)*A288473(n+1)]`
-/

namespace A288474.P4129932474780600685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A288473 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A288474.P4129932474780600685

/-! ## A288474.P15277868516164450575

`record[A028242(2*n-A288473(n+1))]`
-/

namespace A288474.P15277868516164450575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 ((2 * n : ℤ) - A288473 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288474.P15277868516164450575

/-! ## A288474.P10514552403410852095

`record[A028242(n-A288473(n+1)+n)]`
-/

namespace A288474.P10514552403410852095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 ((n : ℤ) - A288473 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288474.P10514552403410852095

/-!
# A288475: Positions of 1 in A288473; complement of A288474.

The programs for A288475, there is no canonical definition to state claims against.
-/

/-! ## A288475.P16267690685498641122

`comp[A288474(n+1)-1]+1`
-/

namespace A288475.P16267690685498641122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288474 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288475.P16267690685498641122

/-! ## A288475.P12274204092030373304

`lt[0, A288473(1+n)]+1`
-/

namespace A288475.P12274204092030373304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288475.P12274204092030373304

/-! ## A288475.P11101549610372058061

`record[(n+2)*A288473(n+2)]`
-/

namespace A288475.P11101549610372058061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288473 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288475.P11101549610372058061

/-! ## A288475.P18098083276299189707

`lt[0, A288473(A028310(n))]`
-/

namespace A288475.P18098083276299189707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288475.P18098083276299189707

/-! ## A288475.P12576457060047267174

`filter[A344180(n), A288473(#)]`
-/

namespace A288475.P12576457060047267174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P12576457060047267174

/-! ## A288475.P7006854447092271002

`eq[1, A288473(A000007(n)+n)]`
-/

namespace A288475.P7006854447092271002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288475.P7006854447092271002

/-! ## A288475.P7289834436348929000

`eq[char[A288474(n+1)], A000007(n)]`
-/

namespace A288475.P7289834436348929000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288474 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288475.P7289834436348929000

/-! ## A288475.P15493005947113661172

`A061395(p?[A000040(n+1)*A288473(n+1)])`
-/

namespace A288475.P15493005947113661172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A288473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288475.P15493005947113661172

/-! ## A288475.P6598687450540677545

`filter[A092942(n+1), A288473(#)]`
-/

namespace A288475.P6598687450540677545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P6598687450540677545

/-! ## A288475.P9630659615402584709

`filter[A282738(n), A288473(#)]`
-/

namespace A288475.P9630659615402584709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P9630659615402584709

/-! ## A288475.P2993920865927037158

`filter[A152271(n), A288473(#)]`
-/

namespace A288475.P2993920865927037158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P2993920865927037158

/-! ## A288475.P3414720103913970258

`filter[A158416(n), A288473(#)]`
-/

namespace A288475.P3414720103913970258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P3414720103913970258

/-! ## A288475.P3747872848979167407

`filter[A133622(n+1), A288473(#)]`
-/

namespace A288475.P3747872848979167407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P3747872848979167407

/-! ## A288475.P6420165911267403893

`filter[A248182(n), A288473(#)]`
-/

namespace A288475.P6420165911267403893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248182 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288473 (f1 j).toNat = 1) n)

end

end A288475.P6420165911267403893

/-! ## A288475.P6744636153335126093

`eq[3, Δ[A288552(A233583(n+1))]]`
-/

namespace A288475.P6744636153335126093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288552 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288475.P6744636153335126093

/-!
# A288476: a(n) = a(n-1) + 4*a(n-2) - 2*a(n-3), where a(0) = 2, a(1) = 4, a(2) = 8.

The programs for A288476, the canonical program `A288476.P13630088843723702482` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288476 has offset 0).

The definition of A288476 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+4*a(n-2)-2*a(n-3)` (program `A288476.P13630088843723702482`, by `A288476.P13630088843723702482.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288476.P8848790041341129449

`ogf((2+2x-4x^2)/(1-x-4x^2+2x^3))`
-/

namespace A288476.P8848790041341129449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -4] [1, -1, -4, 2] n

end

end A288476.P8848790041341129449

namespace A288476

/-- `ogf((2+2x-4x^2)/(1-x-4x^2+2x^3))` -/
def P8848790041341129449.Spec : Prop :=
  ∀ n, P8848790041341129449.a n = A288476 n

/-- Found by the tactic `generating_function`. -/
theorem P8848790041341129449.correct : P8848790041341129449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288476, Nat.add_sub_cancel, A288476.P8848790041341129449.a, A288476.P13630088843723702482.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288476

/-! ## A288476.P13630088843723702482

`a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=2, a(1)=4, a(2)=8`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288476

/-- `a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P13630088843723702482.Spec : Prop :=
  ∀ n, P13630088843723702482.a n = A288476 n

theorem P13630088843723702482.correct : P13630088843723702482.Spec := by
  intro n
  simp only [A288476]

end A288476

/-! ## A288476.P15036724059965782811

`A172305((C(n, n²)+1)*A289935(n))/2`
-/

namespace A288476.P15036724059965782811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172305 ((Nat.choose n (n ^ 2) + 1 : ℤ) * A289935 n).toNat : ℚ) / 2

end

end A288476.P15036724059965782811

namespace A288476

/-- `A172305((C(n, n²)+1)*A289935(n))/2` -/
def P15036724059965782811.Spec : Prop :=
  ∀ n, P15036724059965782811.a n = (A288476 n : ℚ)

end A288476

/-!
# A288478: Fixed point of the mapping 00->0101, 1->110, starting with 00.

The programs for A288478, there is no canonical definition to state claims against.
-/

/-! ## A288478.P12780409621019637986

`Δ[fp[A288480(n+1)]]`
-/

namespace A288478.P12780409621019637986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288480 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288478.P12780409621019637986

/-! ## A288478.P12752658668500429737

`char[comp[A288479(1+n)-1]]`
-/

namespace A288478.P12752658668500429737
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288479 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288478.P12752658668500429737

/-! ## A288478.P10693341653402765800

`1-char[A288479(n+1)-1]`
-/

namespace A288478.P10693341653402765800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288479 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288478.P10693341653402765800

/-! ## A288478.P3438044901022365269

`char[comp[A288479(∑[((2-n)%4)²%3])]-1]`
-/

namespace A288478.P3438044901022365269
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (2 - (n : ℤ)) 4 ^ 2) 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288479 (∑ j ∈ Finset.range (n + 1), f3 j).toNat

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288478.P3438044901022365269

/-! ## A288478.P15059300846024075511

`char[comp[A023443(A288479(n+1))]]`
-/

namespace A288478.P15059300846024075511
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A288479 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288478.P15059300846024075511

/-!
# A288479: Positions of 0 in A288478; complement of A288480.

The programs for A288479, there is no canonical definition to state claims against.
-/

/-! ## A288479.P15318905879955948079

`eq[0, n*A288478(n+1)]+1`
-/

namespace A288479.P15318905879955948079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288478 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288479.P15318905879955948079

/-! ## A288479.P14406696868375045600

`eq[char[A288480(n+1)], A000007(n)]`
-/

namespace A288479.P14406696868375045600
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288480 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288479.P14406696868375045600

/-! ## A288479.P1224942177464273110

`record[or(-A288478(n+1), A000027(n+1))]`
-/

namespace A288479.P1224942177464273110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A288478 (n + 1)) (A000027 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288479.P1224942177464273110

/-! ## A288479.P3934099476332956369

`lt[(A288478(n+1)-A000007(n))%5, 1]+1`
-/

namespace A288479.P3934099476332956369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288478 (n + 1) - A000007 n) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A288479.P3934099476332956369

/-! ## A288479.P5590682686920052002

`record[gcd(n+1, A288478(n+1)*A288480(n+1))]`
-/

namespace A288479.P5590682686920052002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A288478 (n + 1) * A288480 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288479.P5590682686920052002

/-! ## A288479.P1496089223639429611

`eq[A000007(n), A288478(A000007(n)+n)]`
-/

namespace A288479.P1496089223639429611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288479.P1496089223639429611

/-! ## A288479.P1299166401151225470

`record[or(-A288478(n+1), A008619(2*n))]`
-/

namespace A288479.P1299166401151225470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A288478 (n + 1)) (A008619 (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288479.P1299166401151225470

/-! ## A288479.P3009849780494854446

`record[A008619(A005843(n))-n*A288478(n+1)]`
-/

namespace A288479.P3009849780494854446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A005843 n).toNat - (n : ℤ) * A288478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288479.P3009849780494854446

/-!
# A288480: Positions of 1 in A288478; complement of A288479.

The programs for A288480, there is no canonical definition to state claims against.
-/

/-! ## A288480.P13078516662976674426

`comp[A288479(1+n)-1]+1`
-/

namespace A288480.P13078516662976674426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288479 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288480.P13078516662976674426

/-! ## A288480.P8030230724235385323

`eq[1, A288478(n+1)]+1`
-/

namespace A288480.P8030230724235385323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288480.P8030230724235385323

/-! ## A288480.P13521314480126936242

`record[(n+2)*A288478(n+2)]`
-/

namespace A288480.P13521314480126936242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288478 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288480.P13521314480126936242

/-! ## A288480.P17760241246965102678

`filter[A344180(n), A288478(#)]`
-/

namespace A288480.P17760241246965102678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P17760241246965102678

/-! ## A288480.P1161423495849354276

`A020725(eq[1, A288478(n+1)])`
-/

namespace A288480.P1161423495849354276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288480.P1161423495849354276

/-! ## A288480.P1917349436620849671

`eq[1, A288478(gcd(n, A022144(n)))]`
-/

namespace A288480.P1917349436620849671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (Int.gcd (n : ℤ) (A022144 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288480.P1917349436620849671

/-! ## A288480.P6690150112599665780

`A344180(eq[1, A288478(A344180(n))])`
-/

namespace A288480.P6690150112599665780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (A344180 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288480.P6690150112599665780

/-! ## A288480.P13711113496093228328

`eq[1, A288478(A000007(n)+n)]`
-/

namespace A288480.P13711113496093228328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288478 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288480.P13711113496093228328

/-! ## A288480.P16176403499084361842

`filter[A092942(n+1), A288478(#)]`
-/

namespace A288480.P16176403499084361842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P16176403499084361842

/-! ## A288480.P7921720422349774686

`filter[A133622(n+1), A288478(#)]`
-/

namespace A288480.P7921720422349774686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P7921720422349774686

/-! ## A288480.P3622913556583396130

`filter[A152271(n), A288478(#)]`
-/

namespace A288480.P3622913556583396130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P3622913556583396130

/-! ## A288480.P13426615537974558511

`filter[A158416(n), A288478(#)]`
-/

namespace A288480.P13426615537974558511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P13426615537974558511

/-! ## A288480.P4633009889103573369

`filter[A174571(n+1), A288478(#)]`
-/

namespace A288480.P4633009889103573369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P4633009889103573369

/-! ## A288480.P12553246845553204352

`filter[A056926(n+1), A288478(#)]`
-/

namespace A288480.P12553246845553204352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288478 (f1 j).toNat = 1) n)

end

end A288480.P12553246845553204352

/-!
# A288486: Square rings obtained by adding four identical cuboids from A169938, a(n) = 4*n*(n+1)*(n*(n+1)+1).

The programs for A288486, the canonical program `A288486.P17561168282274558050` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288486 has offset 0).

The definition of A288486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*n*(n+1)*(n*(n+1)+1)` (program `A288486.P17561168282274558050`, by `A288486.P17561168282274558050.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288486.P4168365777942915143

`ogf((24x+48x^2+24x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A288486.P4168365777942915143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24, 48, 24] [1, -5, 10, -10, 5, -1] n

end

end A288486.P4168365777942915143

namespace A288486

/-- `ogf((24x+48x^2+24x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4168365777942915143.Spec : Prop :=
  ∀ n, P4168365777942915143.a n = A288486 n

/-- Found by the tactic `generating_function`. -/
theorem P4168365777942915143.correct : P4168365777942915143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288486, Nat.add_sub_cancel, A288486.P4168365777942915143.a, A288486.P17561168282274558050.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288486

/-! ## A288486.P17805220443647287255

`4*n*(n+1)*(n²+n+1)`
-/

namespace A288486.P17805220443647287255
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n * (n + 1) * (n ^ 2 + n + 1)

end

end A288486.P17805220443647287255

namespace A288486

/-- `4*n*(n+1)*(n²+n+1)` -/
def P17805220443647287255.Spec : Prop :=
  ∀ n, (P17805220443647287255.a n : ℤ) = A288486 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17805220443647287255.correct : P17805220443647287255.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P17805220443647287255.a, A288486.P17561168282274558050.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A288486

/-! ## A288486.P17561168282274558050

`4*n*(n+1)*(n*(n+1)+1)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288486

/-- `4*n*(n+1)*(n*(n+1)+1)` -/
def P17561168282274558050.Spec : Prop :=
  ∀ n, (P17561168282274558050.a n : ℤ) = A288486 n

theorem P17561168282274558050.correct : P17561168282274558050.Spec := by
  intro n
  simp only [A288486]

end A288486

/-! ## A288486.P18416771340413344122

`A007204(n)-1`
-/

namespace A288486.P18416771340413344122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007204 n - 1

end

end A288486.P18416771340413344122

namespace A288486

/-- `A007204(n)-1` -/
def P18416771340413344122.Spec : Prop :=
  ∀ n, P18416771340413344122.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P18416771340413344122.correct : P18416771340413344122.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P18416771340413344122.a, A288486.P17561168282274558050.a, A007204, A007204.P4435489401006619676.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P11000925284429944409

`A001844(n)²-1`
-/

namespace A288486.P11000925284429944409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n ^ 2 - 1

end

end A288486.P11000925284429944409

namespace A288486

/-- `A001844(n)²-1` -/
def P11000925284429944409.Spec : Prop :=
  ∀ n, P11000925284429944409.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P11000925284429944409.correct : P11000925284429944409.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P11000925284429944409.a, A288486.P17561168282274558050.a, A001844, A001844.P5037395199076350534.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P14769952393715920190

`xor(1, (∑[4*n]+1)²)`
-/

namespace A288486.P14769952393715920190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((∑ j ∈ Finset.range (n + 1), f1 j + 1) ^ 2)

end

end A288486.P14769952393715920190

namespace A288486

/-- `xor(1, (∑[4*n]+1)²)` -/
def P14769952393715920190.Spec : Prop :=
  ∀ n, (P14769952393715920190.a n : ℤ) = A288486 n

end A288486

/-! ## A288486.P6246949994887382937

`∑[a(n-1)+4]²-1` with `a(0)=1, a(1)=4`
-/

namespace A288486.P6246949994887382937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 1

end

end A288486.P6246949994887382937

namespace A288486

/-- `∑[a(n-1)+4]²-1` -/
def P6246949994887382937.Spec : Prop :=
  ∀ n, P6246949994887382937.a n = A288486 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6246949994887382937.correct : P6246949994887382937.Spec := by
  sequence_tactic Tactics.keepers_merged [A288486] [A288486.P6246949994887382937.f1, A288486.P6246949994887382937.a, A288486.P17561168282274558050.a] []

end A288486

/-! ## A288486.P4918519549154624001

`((2*n+1)²+3)*lcm(n, n+1)`
-/

namespace A288486.P4918519549154624001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 + 3) * Nat.lcm n (n + 1)

end

end A288486.P4918519549154624001

namespace A288486

/-- `((2*n+1)²+3)*lcm(n, n+1)` -/
def P4918519549154624001.Spec : Prop :=
  ∀ n, (P4918519549154624001.a n : ℤ) = A288486 n

end A288486

/-! ## A288486.P1701061249752489803

`A248698(n)+n`
-/

namespace A288486.P1701061249752489803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248698 n + (n : ℤ)

end

end A288486.P1701061249752489803

namespace A288486

/-- `A248698(n)+n` -/
def P1701061249752489803.Spec : Prop :=
  ∀ n, P1701061249752489803.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P1701061249752489803.correct : P1701061249752489803.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P1701061249752489803.a, A288486.P17561168282274558050.a, A248698, A248698.P17768782674993239299.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P7322498582541749033

`∑[A007900(n)]-1`
-/

namespace A288486.P7322498582541749033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A288486.P7322498582541749033

namespace A288486

/-- `∑[A007900(n)]-1` -/
def P7322498582541749033.Spec : Prop :=
  ∀ n, P7322498582541749033.a n = A288486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7322498582541749033.correct : P7322498582541749033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288486] [A288486.P7322498582541749033.f1, A288486.P7322498582541749033.a, A288486.P17561168282274558050.a] [A007900, A007900.P7399224632115445586.a]

end A288486

/-! ## A288486.P11015872852215238245

`∑[4*A061804(n)]`
-/

namespace A288486.P11015872852215238245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A061804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288486.P11015872852215238245

namespace A288486

/-- `∑[4*A061804(n)]` -/
def P11015872852215238245.Spec : Prop :=
  ∀ n, P11015872852215238245.a n = A288486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11015872852215238245.correct : P11015872852215238245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288486] [A288486.P11015872852215238245.f1, A288486.P11015872852215238245.a, A288486.P17561168282274558050.a] [A061804, A061804.P16305426185761710400.a]

end A288486

/-! ## A288486.P14240101914056236239

`A374489(n)-(n+1)`
-/

namespace A288486.P14240101914056236239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374489 n - (n + 1 : ℤ)

end

end A288486.P14240101914056236239

namespace A288486

/-- `A374489(n)-(n+1)` -/
def P14240101914056236239.Spec : Prop :=
  ∀ n, P14240101914056236239.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P14240101914056236239.correct : P14240101914056236239.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P14240101914056236239.a, A288486.P17561168282274558050.a, A374489, A374489.P13292996333695838344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P6492065844047859603

`(A046092(n)+1)²-1`
-/

namespace A288486.P6492065844047859603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A046092 n + 1) ^ 2 - 1

end

end A288486.P6492065844047859603

namespace A288486

/-- `(A046092(n)+1)²-1` -/
def P6492065844047859603.Spec : Prop :=
  ∀ n, P6492065844047859603.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P6492065844047859603.correct : P6492065844047859603.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P6492065844047859603.a, A288486.P17561168282274558050.a, A046092, A046092.P16411658895297056450.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P7289241650634696093

`(A365206(n+1)-1)/2`
-/

namespace A288486.P7289241650634696093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A365206 (n + 1) - 1 : ℚ) / 2

end

end A288486.P7289241650634696093

namespace A288486

/-- `(A365206(n+1)-1)/2` -/
def P7289241650634696093.Spec : Prop :=
  ∀ n, P7289241650634696093.a n = (A288486 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7289241650634696093.correct : P7289241650634696093.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P7289241650634696093.a, A288486.P17561168282274558050.a, A365206, A365206.P12264015237008943708.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P2480984341786942030

`A060300(n)+A033996(n)`
-/

namespace A288486.P2480984341786942030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060300 n + A033996 n

end

end A288486.P2480984341786942030

namespace A288486

/-- `A060300(n)+A033996(n)` -/
def P2480984341786942030.Spec : Prop :=
  ∀ n, P2480984341786942030.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P2480984341786942030.correct : P2480984341786942030.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P2480984341786942030.a, A288486.P17561168282274558050.a, A033996, A033996.P3972738276246908348.a, A060300, A060300.P1314956441552645560.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P4191428756564346229

`A384288(n)+A384288(n)`
-/

namespace A288486.P4191428756564346229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384288 n + A384288 n

end

end A288486.P4191428756564346229

namespace A288486

/-- `A384288(n)+A384288(n)` -/
def P4191428756564346229.Spec : Prop :=
  ∀ n, P4191428756564346229.a n = A288486 n

/-- Found by the tactic `unfold_references`. -/
theorem P4191428756564346229.correct : P4191428756564346229.Spec := by
  intro n
  simp only [A288486, Nat.add_sub_cancel, A288486.P4191428756564346229.a, A288486.P17561168282274558050.a, A384288, A384288.P14524936850200947228.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288486

/-! ## A288486.P14840480602240428860

`lcm(A027444(n), A033996(n))`
-/

namespace A288486.P14840480602240428860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A027444 n) (A033996 n)

end

end A288486.P14840480602240428860

namespace A288486

/-- `lcm(A027444(n), A033996(n))` -/
def P14840480602240428860.Spec : Prop :=
  ∀ n, (P14840480602240428860.a n : ℤ) = A288486 n

end A288486

/-! ## A288486.P12277384379105040406

`lcm(A110450(n), A145909(n))`
-/

namespace A288486.P12277384379105040406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A110450 n) (A145909 n)

end

end A288486.P12277384379105040406

namespace A288486

/-- `lcm(A110450(n), A145909(n))` -/
def P12277384379105040406.Spec : Prop :=
  ∀ n, (P12277384379105040406.a n : ℤ) = A288486 n

end A288486

/-! ## A288486.P17965107280888031220

`A069129(n+1)+A057769(n)`
-/

namespace A288486.P17965107280888031220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (n + 1) + A057769 n

end

end A288486.P17965107280888031220

namespace A288486

/-- `A069129(n+1)+A057769(n)` -/
def P17965107280888031220.Spec : Prop :=
  ∀ n, P17965107280888031220.a n = A288486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17965107280888031220.correct : P17965107280888031220.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288486] [A288486.P17965107280888031220.a, A288486.P17561168282274558050.a] [A057769, A057769.P4527469839372896610.a, A069129, A069129.P16591082131829992890.a]

end A288486

/-! ## A288486.P8304491051080399588

`A365206(n+1)%A007204(n)`
-/

namespace A288486.P8304491051080399588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365206 (n + 1)) (A007204 n)

end

end A288486.P8304491051080399588

namespace A288486

/-- `A365206(n+1)%A007204(n)` -/
def P8304491051080399588.Spec : Prop :=
  ∀ n, P8304491051080399588.a n = A288486 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8304491051080399588.correct : P8304491051080399588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288486] [A288486.P8304491051080399588.a, A288486.P17561168282274558050.a] [A007204, A007204.P4435489401006619676.a, A365206, A365206.P12264015237008943708.a]

end A288486

/-!
# A288487: Cuboids that fit in square rings from A288486 obtaining a fifth power.

The programs for A288487, the canonical program `A288487.P821755446579765649` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288487 has offset 0).

The definition of A288487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288487.P821755446579765649

`(1+n)*(1+n²)²`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288487

/-- `(1+n)*(1+n²)²` -/
def P821755446579765649.Spec : Prop :=
  ∀ n, (P821755446579765649.a n : ℤ) = A288487 n

theorem P821755446579765649.correct : P821755446579765649.Spec := by
  intro n
  simp only [A288487]

end A288487

/-! ## A288487.P17865578290933000257

`ogf((1+2x+42x^2+50x^3+25x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A288487.P17865578290933000257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 42, 50, 25] [1, -6, 15, -20, 15, -6, 1] n

end

end A288487.P17865578290933000257

namespace A288487

/-- `ogf((1+2x+42x^2+50x^3+25x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P17865578290933000257.Spec : Prop :=
  ∀ n, P17865578290933000257.a n = A288487 n

/-- Found by the tactic `generating_function`. -/
theorem P17865578290933000257.correct : P17865578290933000257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288487, Nat.add_sub_cancel, A288487.P17865578290933000257.a, A288487.P821755446579765649.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288487

/-! ## A288487.P8685099473541230249

`A000584(n+1)-A288486(n)`
-/

namespace A288487.P8685099473541230249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 (n + 1) - A288486 n

end

end A288487.P8685099473541230249

namespace A288487

/-- `A000584(n+1)-A288486(n)` -/
def P8685099473541230249.Spec : Prop :=
  ∀ n, P8685099473541230249.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P8685099473541230249.correct : P8685099473541230249.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P8685099473541230249.a, A288487.P821755446579765649.a, A000584, A000584.P5477385692209315495.a, A288486, A288486.P17561168282274558050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P4792880772989223651

`n^5+A002061(A002061(n+1))`
-/

namespace A288487.P4792880772989223651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 5 : ℤ) + A002061 (A002061 (n + 1)).toNat

end

end A288487.P4792880772989223651

namespace A288487

/-- `n^5+A002061(A002061(n+1))` -/
def P4792880772989223651.Spec : Prop :=
  ∀ n, P4792880772989223651.a n = A288487 n

end A288487

/-! ## A288487.P18170839219682453007

`(n+1)/sin(acot(n))^4`
-/

namespace A288487.P18170839219682453007
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.sin (SequenceMachineLib.acot (n : ℝ)) ^ 4

end

end A288487.P18170839219682453007

namespace A288487

/-- `(n+1)/sin(acot(n))^4` -/
def P18170839219682453007.Spec : Prop :=
  ∀ n, P18170839219682453007.a n = (A288487 n : ℝ)

end A288487

/-! ## A288487.P7388981498872306227

`(n+1)/sin(acot(n))²²`
-/

namespace A288487.P7388981498872306227
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / (Real.sin (SequenceMachineLib.acot (n : ℝ)) ^ 2) ^ 2

end

end A288487.P7388981498872306227

namespace A288487

/-- `(n+1)/sin(acot(n))²²` -/
def P7388981498872306227.Spec : Prop :=
  ∀ n, P7388981498872306227.a n = (A288487 n : ℝ)

end A288487

/-! ## A288487.P7507976331273592977

`(lcm(n+1, n²)+n+1)²/(n+1)`
-/

namespace A288487.P7507976331273592977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm (n + 1) (n ^ 2) + (n + 1)) ^ 2 : ℚ) / (n + 1 : ℚ)

end

end A288487.P7507976331273592977

namespace A288487

/-- `(lcm(n+1, n²)+n+1)²/(n+1)` -/
def P7507976331273592977.Spec : Prop :=
  ∀ n, P7507976331273592977.a n = (A288487 n : ℚ)

end A288487

/-! ## A288487.P14517840229137475179

`(n+1)/∑[a(n-1)+2]^(-2)` with `a(0)=1, a(1)=1`
-/

namespace A288487.P14517840229137475179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (-2 : ℤ)

end

end A288487.P14517840229137475179

namespace A288487

/-- `(n+1)/∑[a(n-1)+2]^(-2)` -/
def P14517840229137475179.Spec : Prop :=
  ∀ n, P14517840229137475179.a n = (A288487 n : ℚ)

end A288487

/-! ## A288487.P11168861035116995651

`A053698(n)²/(n+1)`
-/

namespace A288487.P11168861035116995651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053698 n ^ 2 : ℚ) / (n + 1 : ℚ)

end

end A288487.P11168861035116995651

namespace A288487

/-- `A053698(n)²/(n+1)` -/
def P11168861035116995651.Spec : Prop :=
  ∀ n, P11168861035116995651.a n = (A288487 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11168861035116995651.correct : P11168861035116995651.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P11168861035116995651.a, A288487.P821755446579765649.a, A053698, A053698.P17380684271159484773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P10578208935417158675

`∑[A056106(n)]²/(n+1)`
-/

namespace A288487.P10578208935417158675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056106 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A288487.P10578208935417158675

namespace A288487

/-- `∑[A056106(n)]²/(n+1)` -/
def P10578208935417158675.Spec : Prop :=
  ∀ n, P10578208935417158675.a n = (A288487 n : ℚ)

end A288487

/-! ## A288487.P5988670114138421016

`(n+1)/(1/A002522(n))²`
-/

namespace A288487.P5988670114138421016
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (1 / (A002522 n : ℚ)) ^ 2

end

end A288487.P5988670114138421016

namespace A288487

/-- `(n+1)/(1/A002522(n))²` -/
def P5988670114138421016.Spec : Prop :=
  ∀ n, P5988670114138421016.a n = (A288487 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5988670114138421016.correct : P5988670114138421016.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P5988670114138421016.a, A288487.P821755446579765649.a, A002522, A002522.P3778392011853271743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P3623799485361243005

`(n+1)*A178390(n)-(n+1)`
-/

namespace A288487.P3623799485361243005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A178390 n - (n + 1 : ℤ)

end

end A288487.P3623799485361243005

namespace A288487

/-- `(n+1)*A178390(n)-(n+1)` -/
def P3623799485361243005.Spec : Prop :=
  ∀ n, P3623799485361243005.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P3623799485361243005.correct : P3623799485361243005.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P3623799485361243005.a, A288487.P821755446579765649.a, A178390, A178390.P15794302857108467485.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P11913242258018798880

`A133073(n)+A053699(n)`
-/

namespace A288487.P11913242258018798880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133073 n + A053699 n

end

end A288487.P11913242258018798880

namespace A288487

/-- `A133073(n)+A053699(n)` -/
def P11913242258018798880.Spec : Prop :=
  ∀ n, P11913242258018798880.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P11913242258018798880.correct : P11913242258018798880.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P11913242258018798880.a, A288487.P821755446579765649.a, A053699, A053699.P12401549741545410249.a, A133073, A133073.P6249455800542436986.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P14736348542989981798

`A152031(n)+A098547(n)`
-/

namespace A288487.P14736348542989981798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152031 n + A098547 n

end

end A288487.P14736348542989981798

namespace A288487

/-- `A152031(n)+A098547(n)` -/
def P14736348542989981798.Spec : Prop :=
  ∀ n, P14736348542989981798.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P14736348542989981798.correct : P14736348542989981798.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P14736348542989981798.a, A288487.P821755446579765649.a, A098547, A098547.P2884746087904860817.a, A152031, A152031.P4813536305443447541.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P10413932793445560022

`A128091(n+1)+A061167(n)`
-/

namespace A288487.P10413932793445560022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128091 (n + 1) + A061167 n

end

end A288487.P10413932793445560022

namespace A288487

/-- `A128091(n+1)+A061167(n)` -/
def P10413932793445560022.Spec : Prop :=
  ∀ n, P10413932793445560022.a n = A288487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10413932793445560022.correct : P10413932793445560022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288487] [A288487.P10413932793445560022.a, A288487.P821755446579765649.a] [A061167, A061167.P10314290942309870978.a, A128091, A128091.P11153367906362083789.a]

end A288487

/-! ## A288487.P5734403192448435412

`A053698(n)+n*A027445(n)`
-/

namespace A288487.P5734403192448435412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053698 n + (n : ℤ) * A027445 n

end

end A288487.P5734403192448435412

namespace A288487

/-- `A053698(n)+n*A027445(n)` -/
def P5734403192448435412.Spec : Prop :=
  ∀ n, P5734403192448435412.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P5734403192448435412.correct : P5734403192448435412.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P5734403192448435412.a, A288487.P821755446579765649.a, A027445, A027445.P2062535294747488403.a, A053698, A053698.P17380684271159484773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P11943542806311379931

`A002522(n)+A002522(n)*A027444(n)`
-/

namespace A288487.P11943542806311379931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n + A002522 n * A027444 n

end

end A288487.P11943542806311379931

namespace A288487

/-- `A002522(n)+A002522(n)*A027444(n)` -/
def P11943542806311379931.Spec : Prop :=
  ∀ n, P11943542806311379931.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P11943542806311379931.correct : P11943542806311379931.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P11943542806311379931.a, A288487.P821755446579765649.a, A002522, A002522.P3778392011853271743.a, A027444, A027444.P13486811862535796769.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P3345014745928578887

`A053698(n)+A000290(n)*A053698(n)`
-/

namespace A288487.P3345014745928578887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053698 n + A000290 n * A053698 n

end

end A288487.P3345014745928578887

namespace A288487

/-- `A053698(n)+A000290(n)*A053698(n)` -/
def P3345014745928578887.Spec : Prop :=
  ∀ n, P3345014745928578887.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P3345014745928578887.correct : P3345014745928578887.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P3345014745928578887.a, A288487.P821755446579765649.a, A000290, A000290.P12206242496348924484.a, A053698, A053698.P17380684271159484773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P10405387181121715408

`A002522(n)*A188947(n+1)-A002522(n)`
-/

namespace A288487.P10405387181121715408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n * A188947 (n + 1) - A002522 n

end

end A288487.P10405387181121715408

namespace A288487

/-- `A002522(n)*A188947(n+1)-A002522(n)` -/
def P10405387181121715408.Spec : Prop :=
  ∀ n, P10405387181121715408.a n = A288487 n

/-- Found by the tactic `unfold_references`. -/
theorem P10405387181121715408.correct : P10405387181121715408.Spec := by
  intro n
  simp only [A288487, Nat.add_sub_cancel, A288487.P10405387181121715408.a, A288487.P821755446579765649.a, A002522, A002522.P3778392011853271743.a, A188947, A188947.P13044450238604799921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288487

/-! ## A288487.P17126966460434974874

`Δ[A228394(n+1)]²/(n+1)`
-/

namespace A288487.P17126966460434974874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228394 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2 : ℚ) / (n + 1 : ℚ)

end

end A288487.P17126966460434974874

namespace A288487

/-- `Δ[A228394(n+1)]²/(n+1)` -/
def P17126966460434974874.Spec : Prop :=
  ∀ n, P17126966460434974874.a n = (A288487 n : ℚ)

end A288487

/-!
# A288488: Theta series of the 12-dimensional lattice of hyper-roots D_3(SU(3)).

The programs for A288488, there is no canonical definition to state claims against.
-/

/-! ## A288488.P6911393971116096148

`A278085(A001941(n)+n)`
-/

namespace A288488.P6911393971116096148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278085 (A001941 n + (n : ℤ)).toNat

end

end A288488.P6911393971116096148

/-!
# A288491: Numbers k such that k^k*prime(k) - 1 is prime.

The programs for A288491, there is no canonical definition to state claims against.
-/

/-! ## A288491.P5275689956401117973

`(∑{digits}[n, #]+1+n)*A164196(∏[gcd(2, n)]-1)`
-/

namespace A288491.P5275689956401117973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + 1 + n : ℕ) : ℤ) * A164196 (∏ j ∈ Finset.range (n + 1), f2 j - 1)

end

end A288491.P5275689956401117973

/-!
# A288492: Indices of terms of A288349 that are powers of 2.

The programs for A288492, the canonical program `A288492.P3900815359378501533` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288492 has offset 1).

The definition of A288492 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288492.P18296973073283003391

`ogf((1-6x+8x^2+14x^3-22x^4+8x^5)/(1-8x+21x^2-22x^3+8x^4))`
-/

namespace A288492.P18296973073283003391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 8, 14, -22, 8] [1, -8, 21, -22, 8] n

end

end A288492.P18296973073283003391

namespace A288492

/-- `ogf((1-6x+8x^2+14x^3-22x^4+8x^5)/(1-8x+21x^2-22x^3+8x^4))` -/
def P18296973073283003391.Spec : Prop :=
  ∀ n, P18296973073283003391.a n = A288492 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18296973073283003391.correct : P18296973073283003391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288492, Nat.add_sub_cancel, A288492.P18296973073283003391.a, A288492.P3900815359378501533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288492

/-! ## A288492.P3900815359378501533

`8*a(n-1)-21*a(n-2)+22*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=18, a(4)=95, a(5)=440`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288492

/-- `8*a(n-1)-21*a(n-2)+22*a(n-3)-8*a(n-4)` -/
def P3900815359378501533.Spec : Prop :=
  ∀ n, P3900815359378501533.a n = A288492 (n + 1)

theorem P3900815359378501533.correct : P3900815359378501533.Spec := by
  intro n
  simp only [A288492, Nat.add_sub_cancel]

end A288492

/-! ## A288492.P15496987908242262346

`4^(n-1)+2*a(n-1)-1-n` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A288492.P15496987908242262346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 2 * a (n - 1) - 1 - (n : ℚ)

end

end A288492.P15496987908242262346

namespace A288492

/-- `4^(n-1)+2*a(n-1)-1-n` -/
def P15496987908242262346.Spec : Prop :=
  ∀ n, P15496987908242262346.a n = (A288492 (n + 1) : ℚ)

end A288492

/-! ## A288492.P4290877787775145116

`A394960(A254667(n))+n`
-/

namespace A288492.P4290877787775145116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394960 (A254667 n).toNat + (n : ℤ)

end

end A288492.P4290877787775145116

namespace A288492

/-- `A394960(A254667(n))+n` -/
def P4290877787775145116.Spec : Prop :=
  ∀ n, P4290877787775145116.a n = A288492 (n + 1)

end A288492

/-! ## A288492.P13948596512794269448

`C(lcm(4, 2^n)-2, 2)+n`
-/

namespace A288492.P13948596512794269448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((Nat.lcm 4 (2 ^ n) : ℤ) - 2).toNat 2 + n

end

end A288492.P13948596512794269448

namespace A288492

/-- `C(lcm(4, 2^n)-2, 2)+n` -/
def P13948596512794269448.Spec : Prop :=
  ∀ n, (P13948596512794269448.a n : ℤ) = A288492 (n + 1)

end A288492

/-! ## A288492.P13889727015995793858

`C(floor(atan(2-n²))+2^n, 2)+n`
-/

namespace A288492.P13889727015995793858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌊Real.arctan (2 - (n ^ 2 : ℤ) : ℝ)⌋ + (2 ^ n : ℤ)).toNat 2 + n

end

end A288492.P13889727015995793858

namespace A288492

/-- `C(floor(atan(2-n²))+2^n, 2)+n` -/
def P13889727015995793858.Spec : Prop :=
  ∀ n, (P13889727015995793858.a n : ℤ) = A288492 (n + 1)

end A288492

/-! ## A288492.P12830868891173124649

`C(∑[2*a(n-1)], 2)+n` with `a(0)=2, a(1)=0, a(2)=0, a(3)=4`
-/

namespace A288492.P12830868891173124649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 0, 4] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + n

end

end A288492.P12830868891173124649

namespace A288492

/-- `C(∑[2*a(n-1)], 2)+n` -/
def P12830868891173124649.Spec : Prop :=
  ∀ n, (P12830868891173124649.a n : ℤ) = A288492 (n + 1)

end A288492

/-! ## A288492.P5164454989540987607

`C(A088041(n+2)-1, 2)+n`
-/

namespace A288492.P5164454989540987607
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A088041 (n + 2) - 1).toNat 2 + n

end

end A288492.P5164454989540987607

namespace A288492

/-- `C(A088041(n+2)-1, 2)+n` -/
def P5164454989540987607.Spec : Prop :=
  ∀ n, (P5164454989540987607.a n : ℤ) = A288492 (n + 1)

end A288492

/-!
# A288493: First differences of A006878 (record new trajectory lengths of Collatz function) (Hailstone sequence).

The programs for A288493, there is no canonical definition to state claims against.
-/

/-! ## A288493.P6281255726023065950

`Δ[A006878(1+n)]`
-/

namespace A288493.P6281255726023065950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006878 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288493.P6281255726023065950

/-! ## A288493.P4098059632507062427

`Δ[record[A006878(A324347(n))]]`
-/

namespace A288493.P4098059632507062427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006878 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288493.P4098059632507062427

/-! ## A288493.P5961518965371666010

`A006878(2+n)-A006878(n+1)`
-/

namespace A288493.P5961518965371666010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006878 (2 + n) - A006878 (n + 1)

end

end A288493.P5961518965371666010

/-! ## A288493.P17871855584592771311

`runs[A375094(n)]`
-/

namespace A288493.P17871855584592771311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A288493.P17871855584592771311

/-! ## A288493.P2908919143567326257

`Δ[A033492(1+n)]`
-/

namespace A288493.P2908919143567326257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033492 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288493.P2908919143567326257

/-! ## A288493.P13839208978808891218

`Δ[record[A033492(A117910(n))]]`
-/

namespace A288493.P13839208978808891218
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033492 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288493.P13839208978808891218

/-! ## A288493.P16984942009688783381

`A033492(n+2)-A033492(n+1)`
-/

namespace A288493.P16984942009688783381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033492 (n + 2) - A033492 (n + 1)

end

end A288493.P16984942009688783381

/-! ## A288493.P15814825599788400082

`Δ[record[A337150(n+1)]]`
-/

namespace A288493.P15814825599788400082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337150 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A288493.P15814825599788400082

/-!
# A288494: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A288494, there is no canonical definition to state claims against.
-/

/-! ## A288494.P15228331157382447013

`A000042(n+1)%A289577(A028310(n))`
-/

namespace A288494.P15228331157382447013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000042 (n + 1)) (A289577 (A028310 n).toNat)

end

end A288494.P15228331157382447013

/-! ## A288494.P10950292684454496122

`A000042(n+1)*A054977(n)-A289577(n)`
-/

namespace A288494.P10950292684454496122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) * A054977 n - A289577 n

end

end A288494.P10950292684454496122

/-! ## A288494.P4714520845874734258

`A000042(A028310(n)+1)-A289577(A028310(n))`
-/

namespace A288494.P4714520845874734258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A028310 n + 1).toNat - A289577 (A028310 n).toNat

end

end A288494.P4714520845874734258

/-! ## A288494.P11735931477726735436

`A007088(A288496(n))`
-/

namespace A288494.P11735931477726735436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288496 n).toNat

end

end A288494.P11735931477726735436

/-! ## A288494.P9301006947180147884

`A185544(2*A288496(n))`
-/

namespace A288494.P9301006947180147884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288496 n).toNat

end

end A288494.P9301006947180147884

/-!
# A288495: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A288495, there is no canonical definition to state claims against.
-/

/-! ## A288495.P11182557494524101821

`A289406(n)+A288012(n)-A289578(n)`
-/

namespace A288495.P11182557494524101821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A289578 n

end

end A288495.P11182557494524101821

/-! ## A288495.P15687861637249576597

`A289407(n)+A288013(n)-A289578(n)`
-/

namespace A288495.P15687861637249576597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A289578 n

end

end A288495.P15687861637249576597

/-! ## A288495.P12510450221596653439

`A289376(n)+A288436(n)-A289578(n)`
-/

namespace A288495.P12510450221596653439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289376 n + A288436 n - A289578 n

end

end A288495.P12510450221596653439

/-! ## A288495.P7282523963895381317

`A289527(n)+A288300(n)-A289578(n)`
-/

namespace A288495.P7282523963895381317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A289578 n

end

end A288495.P7282523963895381317

/-! ## A288495.P12449657182791736019

`A289528(n)+A288301(n)-A289578(n)`
-/

namespace A288495.P12449657182791736019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289528 n + A288301 n - A289578 n

end

end A288495.P12449657182791736019

/-! ## A288495.P12762866484909452247

`A289462(n)+A288765(n)-A289578(n)`
-/

namespace A288495.P12762866484909452247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289462 n + A288765 n - A289578 n

end

end A288495.P12762866484909452247

/-! ## A288495.P5445031788050550869

`A000042(n+1)+A000007(n)-A289578(n)`
-/

namespace A288495.P5445031788050550869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A000007 n - A289578 n

end

end A288495.P5445031788050550869

/-! ## A288495.P14096094432768001499

`A000042(n+1)-A289578(n)%A289150(n)`
-/

namespace A288495.P14096094432768001499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A289578 n) (A289150 n)

end

end A288495.P14096094432768001499

/-! ## A288495.P8135362331743491328

`A154272(n+3)+A000042(n+1)-A289578(n)`
-/

namespace A288495.P8135362331743491328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 3) + A000042 (n + 1) - A289578 n

end

end A288495.P8135362331743491328

/-!
# A288496: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A288496, there is no canonical definition to state claims against.
-/

/-! ## A288496.P5325525305009447843

`A095121(n)+1-A289579(n)`
-/

namespace A288496.P5325525305009447843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + 1 - A289579 n

end

end A288496.P5325525305009447843

/-! ## A288496.P6165859868911048608

`xor(record[A324713(n+1)], A289579(n))`
-/

namespace A288496.P6165859868911048608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289579 n)

end

end A288496.P6165859868911048608

/-! ## A288496.P6953611088204720493

`xor(record[A324821(n+1)], A289579(n))`
-/

namespace A288496.P6953611088204720493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A289579 n)

end

end A288496.P6953611088204720493

/-! ## A288496.P8049213820447403481

`xor(A289579(n), A324821(A008578(n+1)))`
-/

namespace A288496.P8049213820447403481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A289579 n) (A324821 (A008578 (n + 1)).toNat)

end

end A288496.P8049213820447403481

/-! ## A288496.P15157188332018051596

`A126646(n)+A000007(n)-A289579(n)`
-/

namespace A288496.P15157188332018051596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A000007 n - A289579 n

end

end A288496.P15157188332018051596

/-! ## A288496.P4518338289082755357

`A289040(n)+A288052(n)-A289579(n)`
-/

namespace A288496.P4518338289082755357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289040 n + A288052 n - A289579 n

end

end A288496.P4518338289082755357

/-! ## A288496.P7143953574554920463

`A288897(n)+A288338(n)-A289579(n)`
-/

namespace A288496.P7143953574554920463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288897 n + A288338 n - A289579 n

end

end A288496.P7143953574554920463

/-! ## A288496.P12840671351482257006

`A288905(n)+A288505(n)-A289579(n)`
-/

namespace A288496.P12840671351482257006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288905 n + A288505 n - A289579 n

end

end A288496.P12840671351482257006

/-! ## A288496.P14075983278875063028

`A289408(n)+A288014(n)-A289579(n)`
-/

namespace A288496.P14075983278875063028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289408 n + A288014 n - A289579 n

end

end A288496.P14075983278875063028

/-! ## A288496.P11127911607531151967

`A289377(n)+A288437(n)-A289579(n)`
-/

namespace A288496.P11127911607531151967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289377 n + A288437 n - A289579 n

end

end A288496.P11127911607531151967

/-! ## A288496.P10185981213574310990

`A289529(n)+A288302(n)-A289579(n)`
-/

namespace A288496.P10185981213574310990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289529 n + A288302 n - A289579 n

end

end A288496.P10185981213574310990

/-! ## A288496.P3247166934684217213

`A127330(A000124(n))-A289579(n)`
-/

namespace A288496.P3247166934684217213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A289579 n

end

end A288496.P3247166934684217213

/-!
# A288497: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 470", based on the 5-celled von Neumann neighborhood.

The programs for A288497, there is no canonical definition to state claims against.
-/

/-! ## A288497.P17830063008874920318

`and(-A289580(n), A095121(n))`
-/

namespace A288497.P17830063008874920318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A289580 n) (A095121 n)

end

end A288497.P17830063008874920318

/-! ## A288497.P484745411289957612

`xor(A289580(n), A324821(A008578(n+1)))`
-/

namespace A288497.P484745411289957612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A289580 n) (A324821 (A008578 (n + 1)).toNat)

end

end A288497.P484745411289957612

/-! ## A288497.P11733244486913557140

`A288496(n)+A289579(n)-A289580(n)`
-/

namespace A288497.P11733244486913557140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288496 n + (A289579 n - A289580 n)

end

end A288497.P11733244486913557140

/-! ## A288497.P3521882897553978814

`A095121(n)-and(A095121(n+1), A289580(n))`
-/

namespace A288497.P3521882897553978814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n - Int.land (A095121 (n + 1)) (A289580 n)

end

end A288497.P3521882897553978814

/-! ## A288497.P2633176092451534441

`A127330(A000124(n))-A289580(n)`
-/

namespace A288497.P2633176092451534441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (A000124 n).toNat - A289580 n

end

end A288497.P2633176092451534441

/-!
# A288498: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A288498, there is no canonical definition to state claims against.
-/

/-! ## A288498.P13586264849943617071

`A007088(A288500(n))`
-/

namespace A288498.P13586264849943617071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288500 n).toNat

end

end A288498.P13586264849943617071

/-! ## A288498.P2825337237594660238

`A185544(2*A288500(n))`
-/

namespace A288498.P2825337237594660238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288500 n).toNat

end

end A288498.P2825337237594660238

/-!
# A288499: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 475", based on the 5-celled von Neumann neighborhood.

The programs for A288499, there is no canonical definition to state claims against.
-/

/-! ## A288499.P8461105564070561320

`A007088(A288501(n))`
-/

namespace A288499.P8461105564070561320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288501 n).toNat

end

end A288499.P8461105564070561320

/-! ## A288499.P16526955906246451274

`A185544(2*A288501(n))`
-/

namespace A288499.P16526955906246451274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288501 n).toNat

end

end A288499.P16526955906246451274

