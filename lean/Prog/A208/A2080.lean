import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C003
import Seq.B005.C000
import Seq.B006.C000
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
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A208000: Number of nX4 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any knight-move neighbor (colorings ignoring permutations of colors).

The programs for A208000, there is no canonical definition to state claims against.
-/

/-! ## A208000.P16950251117566339041

`A208001(A141214(n+1))`
-/

namespace A208000.P16950251117566339041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208001 (A141214 (n + 1)).toNat

end

end A208000.P16950251117566339041

/-!
# A208001: T(n,k)=Number of n X k nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any knight-move neighbor (colorings ignoring permutations of colors).

The programs for A208001, there is no canonical definition to state claims against.
-/

/-! ## A208001.P6362837489800142365

`A208788(n+1)-A088194(A297073(n+1))`
-/

namespace A208001.P6362837489800142365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208788 (n + 1) - A088194 (A297073 (n + 1)).toNat

end

end A208001.P6362837489800142365

/-! ## A208001.P15173468324596842479

`A321694(A006720(n))+A199655(n+1)`
-/

namespace A208001.P15173468324596842479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321694 (A006720 n).toNat + A199655 (n + 1)

end

end A208001.P15173468324596842479

/-! ## A208001.P12867920457987819278

`A208788(A001104(n+1)*A307433(n))`
-/

namespace A208001.P12867920457987819278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208788 (A001104 (n + 1) * A307433 n).toNat

end

end A208001.P12867920457987819278

/-! ## A208001.P15033629325007314458

`A223062(A001104(n+1)*A307433(n))`
-/

namespace A208001.P15033629325007314458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223062 (A001104 (n + 1) * A307433 n).toNat

end

end A208001.P15033629325007314458

/-!
# A208002: Number of n X n 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208002, there is no canonical definition to state claims against.
-/

/-! ## A208002.P2844862640892883430

`A208007((n+1)²+n²)`
-/

namespace A208002.P2844862640892883430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 ((n + 1) ^ 2 + n ^ 2)

end

end A208002.P2844862640892883430

/-! ## A208002.P7345013396883923603

`record[A003982(n)*A208007(n+1)]`
-/

namespace A208002.P7345013396883923603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A208007 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208002.P7345013396883923603

/-! ## A208002.P14631058363711686565

`record[root(A208007(n+1), A027420(n))]`
-/

namespace A208002.P14631058363711686565
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A208007 (n + 1) : ℝ) ^ (1 / (A027420 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208002.P14631058363711686565

/-! ## A208002.P6238695839069539568

`record[gcd(A049581(n), A208007(n+1))]`
-/

namespace A208002.P6238695839069539568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A208007 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208002.P6238695839069539568

/-!
# A208003: Number of n X 4 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208003, there is no canonical definition to state claims against.
-/

/-! ## A208003.P15533246315558011685

`A208007(A374004(n+1))`
-/

namespace A208003.P15533246315558011685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 (A374004 (n + 1)).toNat

end

end A208003.P15533246315558011685

/-! ## A208003.P5083842209770073219

`A208007(A141214(n+1))`
-/

namespace A208003.P5083842209770073219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 (A141214 (n + 1)).toNat

end

end A208003.P5083842209770073219

/-!
# A208004: Number of nX5 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208004, there is no canonical definition to state claims against.
-/

/-! ## A208004.P3995687155353465850

`A208007(A374005(n+1))`
-/

namespace A208004.P3995687155353465850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 (A374005 (n + 1)).toNat

end

end A208004.P3995687155353465850

/-!
# A208005: Number of nX6 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208005, there is no canonical definition to state claims against.
-/

/-! ## A208005.P7532482945332475142

`A208007(A374007(n+1))`
-/

namespace A208005.P7532482945332475142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 (A374007 (n + 1)).toNat

end

end A208005.P7532482945332475142

/-!
# A208006: Number of nX7 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208006, there is no canonical definition to state claims against.
-/

/-! ## A208006.P4403400471488243763

`A208007(A374008(n+1))`
-/

namespace A208006.P4403400471488243763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208007 (A374008 (n + 1)).toNat

end

end A208006.P4403400471488243763

/-!
# A208007: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 1 and 1 0 0 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A208007, there is no canonical definition to state claims against.
-/

/-! ## A208007.P17715815438991477354

`A207419(n+1)+A055641(A005246(n))`
-/

namespace A208007.P17715815438991477354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (n + 1) + A055641 (A005246 n).toNat

end

end A208007.P17715815438991477354

/-!
# A208008: Number of n X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208008, there is no canonical definition to state claims against.
-/

/-! ## A208008.P16122373543134479380

`A208013(∑[4*n]+1)`
-/

namespace A208008.P16122373543134479380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208008.P16122373543134479380

/-! ## A208008.P3906792819367780710

`record[gcd(A114327(n), A208013(n+1))]`
-/

namespace A208008.P3906792819367780710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A208013 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208008.P3906792819367780710

/-!
# A208009: Number of n X 4 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208009, the canonical program `A208009.P1032728553750086093` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208009 has offset 1).

The definition of A208009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208009.P1032728553750086093

`ogf((9+63x+63x^2+85x^3+72x^4+74x^5-12x^6-6x^7+15x^8-x^9-3x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208009

/-- `ogf((9+63x+63x^2+85x^3+72x^4+74x^5-12x^6-6x^7+15x^8-x^9-3x^10+x^11)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))` -/
def P1032728553750086093.Spec : Prop :=
  ∀ n, P1032728553750086093.a n = A208009 (n + 1)

theorem P1032728553750086093.correct : P1032728553750086093.Spec := by
  intro n
  simp only [A208009, Nat.add_sub_cancel]

end A208009

/-! ## A208009.P121053296727608421

`A208013(A027379(n+2))`
-/

namespace A208009.P121053296727608421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A027379 (n + 2)).toNat

end

end A208009.P121053296727608421

namespace A208009

/-- `A208013(A027379(n+2))` -/
def P121053296727608421.Spec : Prop :=
  ∀ n, P121053296727608421.a n = A208009 (n + 1)

end A208009

/-!
# A208010: Number of nX5 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208010, there is no canonical definition to state claims against.
-/

/-! ## A208010.P10810133982463178835

`A208013(Δ[A264443(n)])`
-/

namespace A208010.P10810133982463178835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (f1 (n + 1) - f1 n).toNat

end

end A208010.P10810133982463178835

/-!
# A208011: Number of nX6 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208011, there is no canonical definition to state claims against.
-/

/-! ## A208011.P2429087512031038040

`A208013(A052905(n+3))`
-/

namespace A208011.P2429087512031038040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A052905 (n + 3)).toNat

end

end A208011.P2429087512031038040

/-!
# A208012: Number of nX7 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208012, there is no canonical definition to state claims against.
-/

/-! ## A208012.P1574670909774239461

`A208013(A055999(n+4))`
-/

namespace A208012.P1574670909774239461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A055999 (n + 4)).toNat

end

end A208012.P1574670909774239461

/-!
# A208013: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208013, there is no canonical definition to state claims against.
-/

/-! ## A208013.P15114228441007932302

`A207368(n+1)+A184955(n)%3`
-/

namespace A208013.P15114228441007932302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) + Int.tmod (A184955 n) 3

end

end A208013.P15114228441007932302

/-! ## A208013.P14227469548056570148

`A207368(n+1)+A055641(A005246(n))`
-/

namespace A208013.P14227469548056570148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) + A055641 (A005246 n).toNat

end

end A208013.P14227469548056570148

/-! ## A208013.P10133276243733718914

`A207368(n+1)+A102683(A001629(n))`
-/

namespace A208013.P10133276243733718914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) + A102683 (A001629 n).toNat

end

end A208013.P10133276243733718914

/-! ## A208013.P3052814529109267017

`A207368(n+1)+A102683(A030239(n))`
-/

namespace A208013.P3052814529109267017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) + A102683 (A030239 n).toNat

end

end A208013.P3052814529109267017

/-! ## A208013.P17916221869901552714

`A207368(n+1)+A101637(A046630(n))`
-/

namespace A208013.P17916221869901552714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207368 (n + 1) + A101637 (A046630 n).toNat

end

end A208013.P17916221869901552714

/-!
# A208014: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208014, the canonical program `A208014.P11275489853879140319` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208014 has offset 1).

The definition of A208014 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208014.P11275489853879140319

`ogf((9+72x+126x^2+364x^3+167x^4-404x^5-714x^6-148x^7)/(1-x-2x^2-10x^3-4x^4+8x^5+16x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208014

/-- `ogf((9+72x+126x^2+364x^3+167x^4-404x^5-714x^6-148x^7)/(1-x-2x^2-10x^3-4x^4+8x^5+16x^6))` -/
def P11275489853879140319.Spec : Prop :=
  ∀ n, P11275489853879140319.a n = A208014 (n + 1)

theorem P11275489853879140319.correct : P11275489853879140319.Spec := by
  intro n
  simp only [A208014, Nat.add_sub_cancel]

end A208014

/-! ## A208014.P12386596339042679850

`A207171(n+1)/A207170(n+1)*A207171(n+1)`
-/

namespace A208014.P12386596339042679850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207171 (n + 1) : ℚ) / (A207170 (n + 1) : ℚ) * (A207171 (n + 1) : ℚ)

end

end A208014.P12386596339042679850

namespace A208014

/-- `A207171(n+1)/A207170(n+1)*A207171(n+1)` -/
def P12386596339042679850.Spec : Prop :=
  ∀ n, P12386596339042679850.a n = (A208014 (n + 1) : ℚ)

end A208014

/-! ## A208014.P17539559120372649195

`A208015(n+1)/A208016(n+1)*A208015(n+1)`
-/

namespace A208014.P17539559120372649195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208015 (n + 1) : ℚ) / (A208016 (n + 1) : ℚ) * (A208015 (n + 1) : ℚ)

end

end A208014.P17539559120372649195

namespace A208014

/-- `A208015(n+1)/A208016(n+1)*A208015(n+1)` -/
def P17539559120372649195.Spec : Prop :=
  ∀ n, P17539559120372649195.a n = (A208014 (n + 1) : ℚ)

end A208014

/-! ## A208014.P311453811035402716

`(A207171(n+1)/A143361(A134869(n+1)))²`
-/

namespace A208014.P311453811035402716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207171 (n + 1) : ℚ) / (A143361 (A134869 (n + 1)).toNat : ℚ)) ^ 2

end

end A208014.P311453811035402716

namespace A208014

/-- `(A207171(n+1)/A143361(A134869(n+1)))²` -/
def P311453811035402716.Spec : Prop :=
  ∀ n, P311453811035402716.a n = (A208014 (n + 1) : ℚ)

end A208014

/-! ## A208014.P16531004033112518216

`A207171(n+1)²/A207170(n+1)`
-/

namespace A208014.P16531004033112518216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207171 (n + 1) ^ 2 : ℚ) / (A207170 (n + 1) : ℚ)

end

end A208014.P16531004033112518216

namespace A208014

/-- `A207171(n+1)²/A207170(n+1)` -/
def P16531004033112518216.Spec : Prop :=
  ∀ n, P16531004033112518216.a n = (A208014 (n + 1) : ℚ)

end A208014

/-! ## A208014.P9463895383594155142

`A208015(n+1)²/A208016(n+1)`
-/

namespace A208014.P9463895383594155142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208015 (n + 1) ^ 2 : ℚ) / (A208016 (n + 1) : ℚ)

end

end A208014.P9463895383594155142

namespace A208014

/-- `A208015(n+1)²/A208016(n+1)` -/
def P9463895383594155142.Spec : Prop :=
  ∀ n, P9463895383594155142.a n = (A208014 (n + 1) : ℚ)

end A208014

/-!
# A208015: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208015, there is no canonical definition to state claims against.
-/

/-! ## A208015.P3174499918331428053

`A208013(A167499(n+3))`
-/

namespace A208015.P3174499918331428053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A167499 (n + 3)).toNat

end

end A208015.P3174499918331428053

/-!
# A208016: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208016, the canonical program `A208016.P2437412558924643502` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208016 has offset 1).

The definition of A208016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 182 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208016.P2437412558924643502

`A207172(n+1)/A207170(n+1)*A207172(n+1)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A208016

/-- `A207172(n+1)/A207170(n+1)*A207172(n+1)` -/
def P2437412558924643502.Spec : Prop :=
  ∀ n, P2437412558924643502.a n = (A208016 (n + 1) : ℚ)

end A208016

/-! ## A208016.P12649678659171255225

`A208015(n+1)/A208014(n+1)*A208015(n+1)`
-/

namespace A208016.P12649678659171255225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208015 (n + 1) : ℚ) / (A208014 (n + 1) : ℚ) * (A208015 (n + 1) : ℚ)

end

end A208016.P12649678659171255225

namespace A208016

/-- `A208015(n+1)/A208014(n+1)*A208015(n+1)` -/
def P12649678659171255225.Spec : Prop :=
  ∀ n, P12649678659171255225.a n = (A208016 (n + 1) : ℚ)

end A208016

/-! ## A208016.P9305048505094148711

`(A208015(n+1)/A207171(n+1))²*A207170(n+1)`
-/

namespace A208016.P9305048505094148711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A208015 (n + 1) : ℚ) / (A207171 (n + 1) : ℚ)) ^ 2 * (A207170 (n + 1) : ℚ)

end

end A208016.P9305048505094148711

namespace A208016

/-- `(A208015(n+1)/A207171(n+1))²*A207170(n+1)` -/
def P9305048505094148711.Spec : Prop :=
  ∀ n, P9305048505094148711.a n = (A208016 (n + 1) : ℚ)

end A208016

/-! ## A208016.P6014394947313097975

`A207172(n+1)²/A207170(n+1)`
-/

namespace A208016.P6014394947313097975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207172 (n + 1) ^ 2 : ℚ) / (A207170 (n + 1) : ℚ)

end

end A208016.P6014394947313097975

namespace A208016

/-- `A207172(n+1)²/A207170(n+1)` -/
def P6014394947313097975.Spec : Prop :=
  ∀ n, P6014394947313097975.a n = (A208016 (n + 1) : ℚ)

end A208016

/-! ## A208016.P1790639983664863647

`A208015(n+1)²/A208014(n+1)`
-/

namespace A208016.P1790639983664863647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208015 (n + 1) ^ 2 : ℚ) / (A208014 (n + 1) : ℚ)

end

end A208016.P1790639983664863647

namespace A208016

/-- `A208015(n+1)²/A208014(n+1)` -/
def P1790639983664863647.Spec : Prop :=
  ∀ n, P1790639983664863647.a n = (A208016 (n + 1) : ℚ)

end A208016

/-!
# A208017: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 1 0 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208017, there is no canonical definition to state claims against.
-/

/-! ## A208017.P12052120595661536200

`A208013(A167614(n+5)+4)`
-/

namespace A208017.P12052120595661536200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208013 (A167614 (n + 5) + 4).toNat

end

end A208017.P12052120595661536200

/-!
# A208018: Number of n X 3 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208018, there is no canonical definition to state claims against.
-/

/-! ## A208018.P16733392965153609005

`A208021(∑[n+2]+4)`
-/

namespace A208018.P16733392965153609005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208021 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A208018.P16733392965153609005

/-!
# A208019: Number of n X 4 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208019, there is no canonical definition to state claims against.
-/

/-! ## A208019.P2670518077239160062

`A208021(∑[n+3]+7)`
-/

namespace A208019.P2670518077239160062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208021 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A208019.P2670518077239160062

/-!
# A208020: Number of n X 5 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208020, there is no canonical definition to state claims against.
-/

/-! ## A208020.P10110825559334636829

`A208021(A374005(n+1))`
-/

namespace A208020.P10110825559334636829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208021 (A374005 (n + 1)).toNat

end

end A208020.P10110825559334636829

/-!
# A208022: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208022, there is no canonical definition to state claims against.
-/

/-! ## A208022.P8396220791356509705

`A208028(∑[4*n]+1)`
-/

namespace A208022.P8396220791356509705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208022.P8396220791356509705

/-! ## A208022.P8992604092552102053

`record[A003982(n)*A208028(n+1)]`
-/

namespace A208022.P8992604092552102053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A208028 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208022.P8992604092552102053

/-! ## A208022.P16858441020966187294

`record[gcd(A114327(n), A208028(n+1))]`
-/

namespace A208022.P16858441020966187294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A208028 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208022.P16858441020966187294

/-!
# A208023: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208023, the canonical program `A208023.P17884512696912570816` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208023 has offset 1).

The definition of A208023 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 187 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208023.P9872515935887492737

`ogf((6+30x+60x^2+93x^3+48x^4-3x^5-50x^6-8x^7+6x^8+9x^9)/(1-x-x^2-8x^3-4x^4-3x^5+5x^6+x^7-x^9))`
-/

namespace A208023.P9872515935887492737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 30, 60, 93, 48, -3, -50, -8, 6, 9] [1, -1, -1, -8, -4, -3, 5, 1, 0, -1] n

end

end A208023.P9872515935887492737

namespace A208023

/-- `ogf((6+30x+60x^2+93x^3+48x^4-3x^5-50x^6-8x^7+6x^8+9x^9)/(1-x-x^2-8x^3-4x^4-3x^5+5x^6+x^7-x^9))` -/
def P9872515935887492737.Spec : Prop :=
  ∀ n, P9872515935887492737.a n = A208023 (n + 1)

end A208023

/-! ## A208023.P17884512696912570816

`sqrt(A207170(n+1))*sqrt(A208035(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A208023

/-- `sqrt(A207170(n+1))*sqrt(A208035(n+1))` -/
def P17884512696912570816.Spec : Prop :=
  ∀ n, P17884512696912570816.a n = (A208023 (n + 1) : ℝ)

end A208023

/-! ## A208023.P5058680668946412568

`sqrt(A207170(n+1)*A208035(n+1))`
-/

namespace A208023.P5058680668946412568
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207170 (n + 1) * A208035 (n + 1) : ℝ)

end

end A208023.P5058680668946412568

namespace A208023

/-- `sqrt(A207170(n+1)*A208035(n+1))` -/
def P5058680668946412568.Spec : Prop :=
  ∀ n, P5058680668946412568.a n = (A208023 (n + 1) : ℝ)

end A208023

/-! ## A208023.P13847679508176295543

`A208028(∑[n+3]+1)`
-/

namespace A208023.P13847679508176295543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208023.P13847679508176295543

namespace A208023

/-- `A208028(∑[n+3]+1)` -/
def P13847679508176295543.Spec : Prop :=
  ∀ n, P13847679508176295543.a n = A208023 (n + 1)

end A208023

/-!
# A208024: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208024, there is no canonical definition to state claims against.
-/

/-! ## A208024.P4471050888553810004

`A207170(n+1)/A208023(n+1)*A208036(n+1)`
-/

namespace A208024.P4471050888553810004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207170 (n + 1) : ℚ) / (A208023 (n + 1) : ℚ) * (A208036 (n + 1) : ℚ)

end

end A208024.P4471050888553810004

/-! ## A208024.P12920942170475573965

`A208028(A027379(n+2))`
-/

namespace A208024.P12920942170475573965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (A027379 (n + 2)).toNat

end

end A208024.P12920942170475573965

/-!
# A208025: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208025, there is no canonical definition to state claims against.
-/

/-! ## A208025.P2467018902148751273

`A208028(Δ[A264443(n)])`
-/

namespace A208025.P2467018902148751273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (f1 (n + 1) - f1 n).toNat

end

end A208025.P2467018902148751273

/-!
# A208026: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208026, there is no canonical definition to state claims against.
-/

/-! ## A208026.P15883815292855288795

`A208028(∑[n+6]+10)`
-/

namespace A208026.P15883815292855288795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A208026.P15883815292855288795

/-!
# A208027: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208027, there is no canonical definition to state claims against.
-/

/-! ## A208027.P9019904047618432345

`A208028(A055999(n+4))`
-/

namespace A208027.P9019904047618432345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (A055999 (n + 4)).toNat

end

end A208027.P9019904047618432345

/-!
# A208028: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208028, there is no canonical definition to state claims against.
-/

/-! ## A208028.P16700463643862562434

`or(A208420(n+1), A210709(A048379(n)))`
-/

namespace A208028.P16700463643862562434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A208420 (n + 1)) (A210709 (A048379 n).toNat)

end

end A208028.P16700463643862562434

/-! ## A208028.P17839013797023751759

`A210709(A067747(n+1))+A208420(n+1)`
-/

namespace A208028.P17839013797023751759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (A067747 (n + 1)).toNat + A208420 (n + 1)

end

end A208028.P17839013797023751759

/-! ## A208028.P14913328829503412571

`A210709(n+11)+A208420(n+1)`
-/

namespace A208028.P14913328829503412571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (n + 11) + A208420 (n + 1)

end

end A208028.P14913328829503412571

/-!
# A208029: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208029, the canonical program `A208029.P17493253820095879253` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208029 has offset 1).

The definition of A208029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208029.P17493253820095879253

`ogf((9+63x+18x^2-90x^3)/(1-2x-11x^2-2x^3+10x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208029

/-- `ogf((9+63x+18x^2-90x^3)/(1-2x-11x^2-2x^3+10x^4))` -/
def P17493253820095879253.Spec : Prop :=
  ∀ n, P17493253820095879253.a n = A208029 (n + 1)

theorem P17493253820095879253.correct : P17493253820095879253.Spec := by
  intro n
  simp only [A208029, Nat.add_sub_cancel]

end A208029

/-! ## A208029.P8869631701315539318

`A208028(A052905(n)+9)`
-/

namespace A208029.P8869631701315539318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (A052905 n + 9).toNat

end

end A208029.P8869631701315539318

namespace A208029

/-- `A208028(A052905(n)+9)` -/
def P8869631701315539318.Spec : Prop :=
  ∀ n, P8869631701315539318.a n = A208029 (n + 1)

end A208029

/-!
# A208030: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208030, the canonical program `A208030.P14266015665545205063` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208030 has offset 1).

The definition of A208030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208030.P14266015665545205063

`ogf((13+130x-13x^2-494x^3+364x^4+39x^5-52x^6)/(1-3x-19x^2+9x^3+42x^4-31x^5-3x^6+4x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208030

/-- `ogf((13+130x-13x^2-494x^3+364x^4+39x^5-52x^6)/(1-3x-19x^2+9x^3+42x^4-31x^5-3x^6+4x^7))` -/
def P14266015665545205063.Spec : Prop :=
  ∀ n, P14266015665545205063.a n = A208030 (n + 1)

theorem P14266015665545205063.correct : P14266015665545205063.Spec := by
  intro n
  simp only [A208030, Nat.add_sub_cancel]

end A208030

/-! ## A208030.P5036185173794715935

`A208028(A167499(n+3))`
-/

namespace A208030.P5036185173794715935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (A167499 (n + 3)).toNat

end

end A208030.P5036185173794715935

namespace A208030

/-- `A208028(A167499(n+3))` -/
def P5036185173794715935.Spec : Prop :=
  ∀ n, P5036185173794715935.a n = A208030 (n + 1)

end A208030

/-!
# A208031: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208031, there is no canonical definition to state claims against.
-/

/-! ## A208031.P14832297651896948064

`A208028(Δ[A264443(n)]+10)`
-/

namespace A208031.P14832297651896948064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (f1 (n + 1) - f1 n + 10).toNat

end

end A208031.P14832297651896948064

/-!
# A208032: Number of 7 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208032, there is no canonical definition to state claims against.
-/

/-! ## A208032.P4952900208722490132

`A208028(A167499(n+5)+2)`
-/

namespace A208032.P4952900208722490132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208028 (A167499 (n + 5) + 2).toNat

end

end A208032.P4952900208722490132

/-!
# A208033: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208033, there is no canonical definition to state claims against.
-/

/-! ## A208033.P10222498434385272733

`A208039(∑[4*n]+1)`
-/

namespace A208033.P10222498434385272733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208033.P10222498434385272733

/-!
# A208034: G.f.: exp( Sum_{n>=1} 2*Pell(n)^2 * x^n/n ), where Pell(n) = A000129(n).

The programs for A208034, there is no canonical definition to state claims against.
-/

/-! ## A208034.P7021588612172788244

`A121828(∑[A137635(n)]+1)`
-/

namespace A208034.P7021588612172788244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121828 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A208034.P7021588612172788244

/-! ## A208034.P15118353340762805866

`A315314(a(n-1))-A329562(n)` with `a(0)=1, a(1)=2`
-/

namespace A208034.P15118353340762805866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A315314 (a (n - 1)).toNat - A329562 n

end

end A208034.P15118353340762805866

/-!
# A208035: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208035, the canonical program `A208035.P3629682806518854192` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208035 has offset 1).

The definition of A208035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 187 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208035.P17034435004771160884

`ogf((9+63x+100x^2+86x^3-17x^4-9x^5-16x^6)/(1-2x-3x^2-6x^3+x^4+x^6))`
-/

namespace A208035.P17034435004771160884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 63, 100, 86, -17, -9, -16] [1, -2, -3, -6, 1, 0, 1] n

end

end A208035.P17034435004771160884

namespace A208035

/-- `ogf((9+63x+100x^2+86x^3-17x^4-9x^5-16x^6)/(1-2x-3x^2-6x^3+x^4+x^6))` -/
def P17034435004771160884.Spec : Prop :=
  ∀ n, P17034435004771160884.a n = A208035 (n + 1)

end A208035

/-! ## A208035.P17312196351529413253

`A141583(ceil(sqrt(∑[2*n]))+3)`
-/

namespace A208035.P17312196351529413253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141583 (⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉ + 3).toNat

end

end A208035.P17312196351529413253

namespace A208035

/-- `A141583(ceil(sqrt(∑[2*n]))+3)` -/
def P17312196351529413253.Spec : Prop :=
  ∀ n, P17312196351529413253.a n = A208035 (n + 1)

end A208035

/-! ## A208035.P3629682806518854192

`A000213(A266977(2*n)+2)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A208035

/-- `A000213(A266977(2*n)+2)²` -/
def P3629682806518854192.Spec : Prop :=
  ∀ n, P3629682806518854192.a n = A208035 (n + 1)

theorem P3629682806518854192.correct : P3629682806518854192.Spec := by
  intro n
  simp only [A208035, Nat.add_sub_cancel]

end A208035

/-! ## A208035.P7157927530972538040

`(A317200(n+1)+A027084(n+3))²`
-/

namespace A208035.P7157927530972538040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A317200 (n + 1) + A027084 (n + 3)) ^ 2

end

end A208035.P7157927530972538040

namespace A208035

/-- `(A317200(n+1)+A027084(n+3))²` -/
def P7157927530972538040.Spec : Prop :=
  ∀ n, P7157927530972538040.a n = A208035 (n + 1)

end A208035

/-! ## A208035.P5259843524260532656

`A208023(n+1)/A207170(n+1)*A208023(n+1)`
-/

namespace A208035.P5259843524260532656
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208023 (n + 1) : ℚ) / (A207170 (n + 1) : ℚ) * (A208023 (n + 1) : ℚ)

end

end A208035.P5259843524260532656

namespace A208035

/-- `A208023(n+1)/A207170(n+1)*A208023(n+1)` -/
def P5259843524260532656.Spec : Prop :=
  ∀ n, P5259843524260532656.a n = (A208035 (n + 1) : ℚ)

end A208035

/-! ## A208035.P10990939231091734227

`A208036(n+1)/A208037(n+1)*A208036(n+1)`
-/

namespace A208035.P10990939231091734227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) : ℚ) / (A208037 (n + 1) : ℚ) * (A208036 (n + 1) : ℚ)

end

end A208035.P10990939231091734227

namespace A208035

/-- `A208036(n+1)/A208037(n+1)*A208036(n+1)` -/
def P10990939231091734227.Spec : Prop :=
  ∀ n, P10990939231091734227.a n = (A208035 (n + 1) : ℚ)

end A208035

/-! ## A208035.P15204703354371604217

`(A208023(n+1)/A208024(n+1))²*A208037(n+1)`
-/

namespace A208035.P15204703354371604217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A208023 (n + 1) : ℚ) / (A208024 (n + 1) : ℚ)) ^ 2 * (A208037 (n + 1) : ℚ)

end

end A208035.P15204703354371604217

namespace A208035

/-- `(A208023(n+1)/A208024(n+1))²*A208037(n+1)` -/
def P15204703354371604217.Spec : Prop :=
  ∀ n, P15204703354371604217.a n = (A208035 (n + 1) : ℚ)

end A208035

/-! ## A208035.P16424136968111109478

`A208023(n+1)²/A207170(n+1)`
-/

namespace A208035.P16424136968111109478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208023 (n + 1) ^ 2 : ℚ) / (A207170 (n + 1) : ℚ)

end

end A208035.P16424136968111109478

namespace A208035

/-- `A208023(n+1)²/A207170(n+1)` -/
def P16424136968111109478.Spec : Prop :=
  ∀ n, P16424136968111109478.a n = (A208035 (n + 1) : ℚ)

end A208035

/-! ## A208035.P11610246729535407274

`A208036(n+1)²/A208037(n+1)`
-/

namespace A208035.P11610246729535407274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) ^ 2 : ℚ) / (A208037 (n + 1) : ℚ)

end

end A208035.P11610246729535407274

namespace A208035

/-- `A208036(n+1)²/A208037(n+1)` -/
def P11610246729535407274.Spec : Prop :=
  ∀ n, P11610246729535407274.a n = (A208035 (n + 1) : ℚ)

end A208035

/-!
# A208036: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208036, there is no canonical definition to state claims against.
-/

/-! ## A208036.P8977885910709364876

`sqrt(A208035(n+1))*sqrt(A208037(n+1))`
-/

namespace A208036.P8977885910709364876
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A208035 (n + 1) : ℝ) * Real.sqrt (A208037 (n + 1) : ℝ)

end

end A208036.P8977885910709364876

/-! ## A208036.P3734555405336730101

`A208023(n+1)/A208024(n+1)*A208037(n+1)`
-/

namespace A208036.P3734555405336730101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208023 (n + 1) : ℚ) / (A208024 (n + 1) : ℚ) * (A208037 (n + 1) : ℚ)

end

end A208036.P3734555405336730101

/-! ## A208036.P11540504242856523631

`sqrt(A208035(n+1)*A208037(n+1))`
-/

namespace A208036.P11540504242856523631
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A208035 (n + 1) * A208037 (n + 1) : ℝ)

end

end A208036.P11540504242856523631

/-! ## A208036.P5500758900331801480

`A208039(A046691(n+3))`
-/

namespace A208036.P5500758900331801480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (A046691 (n + 3)).toNat

end

end A208036.P5500758900331801480

/-!
# A208037: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208037, there is no canonical definition to state claims against.
-/

/-! ## A208037.P669528421244588752

`A208024(n+1)/A207170(n+1)*A208024(n+1)`
-/

namespace A208037.P669528421244588752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208024 (n + 1) : ℚ) / (A207170 (n + 1) : ℚ) * (A208024 (n + 1) : ℚ)

end

end A208037.P669528421244588752

/-! ## A208037.P4009701887108204164

`A208036(n+1)/A208035(n+1)*A208036(n+1)`
-/

namespace A208037.P4009701887108204164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) : ℚ) / (A208035 (n + 1) : ℚ) * (A208036 (n + 1) : ℚ)

end

end A208037.P4009701887108204164

/-! ## A208037.P9321265212857282663

`A207170(n+1)/(A208023(n+1)/A208036(n+1))²`
-/

namespace A208037.P9321265212857282663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207170 (n + 1) : ℚ) / ((A208023 (n + 1) : ℚ) / (A208036 (n + 1) : ℚ)) ^ 2

end

end A208037.P9321265212857282663

/-! ## A208037.P11223448847186927783

`A208036(n+1)/A141583(A009005(n+1))*A208036(n+1)`
-/

namespace A208037.P11223448847186927783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) : ℚ) / (A141583 (A009005 (n + 1)).toNat : ℚ) * (A208036 (n + 1) : ℚ)

end

end A208037.P11223448847186927783

/-! ## A208037.P9268651123825569134

`A208024(n+1)²/A207170(n+1)`
-/

namespace A208037.P9268651123825569134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208024 (n + 1) ^ 2 : ℚ) / (A207170 (n + 1) : ℚ)

end

end A208037.P9268651123825569134

/-! ## A208037.P8678483039935825565

`A208036(n+1)²/A208035(n+1)`
-/

namespace A208037.P8678483039935825565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) ^ 2 : ℚ) / (A208035 (n + 1) : ℚ)

end

end A208037.P8678483039935825565

/-! ## A208037.P9689805610023907429

`A208036(n+1)²/A141583(A009005(n+1))`
-/

namespace A208037.P9689805610023907429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208036 (n + 1) ^ 2 : ℚ) / (A141583 (A009005 (n + 1)).toNat : ℚ)

end

end A208037.P9689805610023907429

/-!
# A208038: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208038, there is no canonical definition to state claims against.
-/

/-! ## A208038.P6426373488116894467

`A208024(n+1)/A207170(n+1)*A208025(n+1)`
-/

namespace A208038.P6426373488116894467
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208024 (n + 1) : ℚ) / (A207170 (n + 1) : ℚ) * (A208025 (n + 1) : ℚ)

end

end A208038.P6426373488116894467

/-! ## A208038.P11073253733236094594

`A208025(n+1)/A208023(n+1)*A208036(n+1)`
-/

namespace A208038.P11073253733236094594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208025 (n + 1) : ℚ) / (A208023 (n + 1) : ℚ) * (A208036 (n + 1) : ℚ)

end

end A208038.P11073253733236094594

/-! ## A208038.P2909581786626360948

`A208039(A055999(n+4))`
-/

namespace A208038.P2909581786626360948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (A055999 (n + 4)).toNat

end

end A208038.P2909581786626360948

/-!
# A208039: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208039, there is no canonical definition to state claims against.
-/

/-! ## A208039.P8428419490809747669

`or(A207908(n+1), A210709(A048379(n)))`
-/

namespace A208039.P8428419490809747669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A207908 (n + 1)) (A210709 (A048379 n).toNat)

end

end A208039.P8428419490809747669

/-! ## A208039.P16986017481116063285

`A210709(A067747(n+1))+A207908(n+1)`
-/

namespace A208039.P16986017481116063285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (A067747 (n + 1)).toNat + A207908 (n + 1)

end

end A208039.P16986017481116063285

/-! ## A208039.P12135189310373187579

`A210709(n+11)+A207908(n+1)`
-/

namespace A208039.P12135189310373187579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (n + 11) + A207908 (n + 1)

end

end A208039.P12135189310373187579

/-!
# A208040: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208040, there is no canonical definition to state claims against.
-/

/-! ## A208040.P18314027796572106697

`A208039(∑[n+3]+7)`
-/

namespace A208040.P18314027796572106697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A208040.P18314027796572106697

/-!
# A208041: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208041, there is no canonical definition to state claims against.
-/

/-! ## A208041.P10386834812598311133

`A208039(A167499(n+3))`
-/

namespace A208041.P10386834812598311133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (A167499 (n + 3)).toNat

end

end A208041.P10386834812598311133

/-!
# A208042: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208042, there is no canonical definition to state claims against.
-/

/-! ## A208042.P4435077665051497970

`A208039(A133263(n+5)+4)`
-/

namespace A208042.P4435077665051497970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (A133263 (n + 5) + 4).toNat

end

end A208042.P4435077665051497970

/-!
# A208043: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 0 and 1 0 1 vertically.

The programs for A208043, there is no canonical definition to state claims against.
-/

/-! ## A208043.P1655344363013647252

`A208039(A056119(n)+28)`
-/

namespace A208043.P1655344363013647252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208039 (A056119 n + 28).toNat

end

end A208043.P1655344363013647252

/-!
# A208044: Number of n X 3 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208044, the canonical program `A208044.P4621433184922300364` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208044 has offset 1).

The definition of A208044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 134 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208044.P13854651339401587186

`ogf((2-6x+4x^2)/(1-7x+8x^2))`
-/

namespace A208044.P13854651339401587186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -6, 4] [1, -7, 8] n

end

end A208044.P13854651339401587186

namespace A208044

/-- `ogf((2-6x+4x^2)/(1-7x+8x^2))` -/
def P13854651339401587186.Spec : Prop :=
  ∀ n, P13854651339401587186.a n = A208044 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13854651339401587186.correct : P13854651339401587186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A208044, Nat.add_sub_cancel, A208044.P13854651339401587186.a, A208044.P4621433184922300364.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A208044

/-! ## A208044.P4621433184922300364

`7*a(n-1)-8*a(n-2)` with `a(0)=2, a(1)=8, a(2)=44`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208044

/-- `7*a(n-1)-8*a(n-2)` -/
def P4621433184922300364.Spec : Prop :=
  ∀ n, P4621433184922300364.a n = A208044 (n + 1)

theorem P4621433184922300364.correct : P4621433184922300364.Spec := by
  intro n
  simp only [A208044, Nat.add_sub_cancel]

end A208044

/-! ## A208044.P4835906213773089231

`A208050(∑[n+2]+4)`
-/

namespace A208044.P4835906213773089231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A208044.P4835906213773089231

namespace A208044

/-- `A208050(∑[n+2]+4)` -/
def P4835906213773089231.Spec : Prop :=
  ∀ n, P4835906213773089231.a n = A208044 (n + 1)

end A208044

/-!
# A208045: Number of n X n 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208045, there is no canonical definition to state claims against.
-/

/-! ## A208045.P2418039952123914601

`A208050(2*(n+1)²-2*(n+1)+1)`
-/

namespace A208045.P2418039952123914601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 ((2 * (n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) + 1).toNat

end

end A208045.P2418039952123914601

/-! ## A208045.P7908320265703101183

`ceil(A068271(n+1)/6)`
-/

namespace A208045.P7908320265703101183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A068271 (n + 1) : ℚ) / 6⌉

end

end A208045.P7908320265703101183

/-! ## A208045.P7576651981968874776

`record[gcd(A037012(n), A208050(n+1))]`
-/

namespace A208045.P7576651981968874776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A208050 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208045.P7576651981968874776

/-!
# A208046: Number of n X 4 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208046, the canonical program `A208046.P15248587618961967649` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208046 has offset 1).

The definition of A208046 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208046.P15248587618961967649

`ogf((5-28x+60x^2-84x^3+32x^4)/(1-12x+40x^2-68x^3+64x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208046

/-- `ogf((5-28x+60x^2-84x^3+32x^4)/(1-12x+40x^2-68x^3+64x^4))` -/
def P15248587618961967649.Spec : Prop :=
  ∀ n, P15248587618961967649.a n = A208046 (n + 1)

theorem P15248587618961967649.correct : P15248587618961967649.Spec := by
  intro n
  simp only [A208046, Nat.add_sub_cancel]

end A208046

/-! ## A208046.P15510950556228824776

`A208050(A374004(n+1))`
-/

namespace A208046.P15510950556228824776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (A374004 (n + 1)).toNat

end

end A208046.P15510950556228824776

namespace A208046

/-- `A208050(A374004(n+1))` -/
def P15510950556228824776.Spec : Prop :=
  ∀ n, P15510950556228824776.a n = A208046 (n + 1)

end A208046

/-! ## A208046.P594075844747910012

`A208050(A141214(n+1))`
-/

namespace A208046.P594075844747910012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (A141214 (n + 1)).toNat

end

end A208046.P594075844747910012

namespace A208046

/-- `A208050(A141214(n+1))` -/
def P594075844747910012.Spec : Prop :=
  ∀ n, P594075844747910012.a n = A208046 (n + 1)

end A208046

/-!
# A208047: Number of nX5 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208047, there is no canonical definition to state claims against.
-/

/-! ## A208047.P6986932081784919377

`A208050(A374005(n+1))`
-/

namespace A208047.P6986932081784919377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (A374005 (n + 1)).toNat

end

end A208047.P6986932081784919377

/-!
# A208048: Number of nX6 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208048, there is no canonical definition to state claims against.
-/

/-! ## A208048.P514444503468091507

`A208050(A374007(n+1))`
-/

namespace A208048.P514444503468091507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (A374007 (n + 1)).toNat

end

end A208048.P514444503468091507

/-!
# A208049: Number of nX7 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208049, there is no canonical definition to state claims against.
-/

/-! ## A208049.P17366801621744842318

`A208050(A374008(n+1))`
-/

namespace A208049.P17366801621744842318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208050 (A374008 (n + 1)).toNat

end

end A208049.P17366801621744842318

/-!
# A208050: T(n,k)=Number of nXk 0..3 arrays with new values 0..3 introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208050, there is no canonical definition to state claims against.
-/

/-! ## A208050.P7937349593473011679

`A160755(A155865(n)*A346500(n))`
-/

namespace A208050.P7937349593473011679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160755 (A155865 n * A346500 n).toNat

end

end A208050.P7937349593473011679

/-!
# A208051: Number of n X 3 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208051, there is no canonical definition to state claims against.
-/

/-! ## A208051.P1983618412923047784

`A216461(2*(n+1))`
-/

namespace A208051.P1983618412923047784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216461 (2 * (n + 1))

end

end A208051.P1983618412923047784

/-! ## A208051.P2512357728397157097

`A216613(2*(n+1))`
-/

namespace A208051.P2512357728397157097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216613 (2 * (n + 1))

end

end A208051.P2512357728397157097

/-! ## A208051.P16917395548825898238

`record[A216613((n+1)/(or(n, n+1)-n)+1)]`
-/

namespace A208051.P16917395548825898238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216613 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((Nat.lor n (n + 1) : ℤ) - (n : ℤ) : ℚ) + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208051.P16917395548825898238

/-! ## A208051.P14202513219785203828

`record[A216613(2^(log2(n+1)-val(n+1, 2))+1)]`
-/

namespace A208051.P14202513219785203828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216613 (SequenceMachineLib.roundAway ((2 : ℝ) ^ (Real.logb 2 (n + 1 : ℝ) - (SequenceMachineLib.valuation (n + 1) 2 : ℝ)) + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208051.P14202513219785203828

/-! ## A208051.P14247376528088793649

`record[A216613(A060819(n+1)+1)]`
-/

namespace A208051.P14247376528088793649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216613 (A060819 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208051.P14247376528088793649

/-!
# A208052: Number of n X 4 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208052, there is no canonical definition to state claims against.
-/

/-! ## A208052.P10846498063014355982

`A208054(A141214(n)+7)`
-/

namespace A208052.P10846498063014355982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208054 (A141214 n + 7).toNat

end

end A208052.P10846498063014355982

/-! ## A208052.P11584137572067964157

`A208054(A141214(n+1))`
-/

namespace A208052.P11584137572067964157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208054 (A141214 (n + 1)).toNat

end

end A208052.P11584137572067964157

/-! ## A208052.P8044190994003234375

`A216462(2*(n+1))`
-/

namespace A208052.P8044190994003234375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216462 (2 * (n + 1))

end

end A208052.P8044190994003234375

/-!
# A208053: Number of n X 5 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208053, there is no canonical definition to state claims against.
-/

/-! ## A208053.P9321888337755520880

`A208054(Δ[A264443(n)])`
-/

namespace A208053.P9321888337755520880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208054 (f1 (n + 1) - f1 n).toNat

end

end A208053.P9321888337755520880

/-!
# A208054: T(n,k) = Number of n X k nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, vertical or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208054, there is no canonical definition to state claims against.
-/

/-! ## A208054.P9332429865586507302

`A104725(3^A085201(n))`
-/

namespace A208054.P9332429865586507302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A085201 n : ℤ))).toNat

end

end A208054.P9332429865586507302

/-!
# A208055: G.f.: exp( Sum_{n>=1} 2*Pell(n)^4 * x^n/n ), where Pell(n) = A000129(n).

The programs for A208055, there is no canonical definition to state claims against.
-/

/-! ## A208055.P10054513239521851127

`A248169(n)*A248231(A355494(n))`
-/

namespace A208055.P10054513239521851127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248169 n * A248231 (A355494 n).toNat

end

end A208055.P10054513239521851127

/-!
# A208058: Triangle by rows relating to the factorials, generated from A002260.

The programs for A208058, the canonical program `A208058.P9863792287481975596` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208058 has offset 0).

The definition of A208058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2543 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208058.P16951079419699447334

`T(1-T(n-1,k), T(n-1,k+1))+(row(n)-1)*T(n-1,k)` with `a(0)=1`
-/

namespace A208058.P16951079419699447334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (1 - SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpRight a n) + ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp a n

end

end A208058.P16951079419699447334

namespace A208058

/-- `T(1-T(n-1,k), T(n-1,k+1))+(row(n)-1)*T(n-1,k)` -/
def P16951079419699447334.Spec : Prop :=
  ∀ n, P16951079419699447334.a n = A208058 n

end A208058

/-! ## A208058.P10146731005147849036

`T(1-T(n-1,k), T(n-1,k+1))-(1-row(n))*T(n-1,k)` with `a(0)=1`
-/

namespace A208058.P10146731005147849036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (1 - SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpRight a n) - (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp a n

end

end A208058.P10146731005147849036

namespace A208058

/-- `T(1-T(n-1,k), T(n-1,k+1))-(1-row(n))*T(n-1,k)` -/
def P10146731005147849036.Spec : Prop :=
  ∀ n, P10146731005147849036.a n = A208058 n

end A208058

/-! ## A208058.P9863792287481975596

`A162608(A083920(n))/A233543(n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A208058

/-- `A162608(A083920(n))/A233543(n)` -/
def P9863792287481975596.Spec : Prop :=
  ∀ n, P9863792287481975596.a n = (A208058 n : ℚ)

end A208058

/-! ## A208058.P14199353480217878285

`A002260(n+1)/A003056(n+1)*A094587(n)`
-/

namespace A208058.P14199353480217878285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / (A003056 (n + 1) : ℚ) * (A094587 n : ℚ)

end

end A208058.P14199353480217878285

namespace A208058

/-- `A002260(n+1)/A003056(n+1)*A094587(n)` -/
def P14199353480217878285.Spec : Prop :=
  ∀ n, P14199353480217878285.a n = (A208058 n : ℚ)

end A208058

/-! ## A208058.P16176973196749273205

`abs(Δ[A271703(n)/A130595(n)])`
-/

namespace A208058.P16176973196749273205
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271703 n : ℚ) / (A130595 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A208058.P16176973196749273205

namespace A208058

/-- `abs(Δ[A271703(n)/A130595(n)])` -/
def P16176973196749273205.Spec : Prop :=
  ∀ n, P16176973196749273205.a n = (A208058 n : ℚ)

end A208058

/-! ## A208058.P13792684962501342711

`Δ[A271703(n)/A130595(n)]²^(1/A040000(n))`
-/

namespace A208058.P13792684962501342711
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271703 n : ℚ) / (A130595 n : ℚ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2 : ℝ) ^ (1 / (A040000 n : ℚ) : ℝ)

end

end A208058.P13792684962501342711

namespace A208058

/-- `Δ[A271703(n)/A130595(n)]²^(1/A040000(n))` -/
def P13792684962501342711.Spec : Prop :=
  ∀ n, P13792684962501342711.a n = (A208058 n : ℝ)

end A208058

/-! ## A208058.P14609408692300695327

`∑{d}[Δ[A271703(n)/A130595(n)], A000010(#)]`
-/

namespace A208058.P14609408692300695327
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271703 n : ℚ) / (A130595 n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A000010 d

end

end A208058.P14609408692300695327

namespace A208058

/-- `∑{d}[Δ[A271703(n)/A130595(n)], A000010(#)]` -/
def P14609408692300695327.Spec : Prop :=
  ∀ n, P14609408692300695327.a n = A208058 n

end A208058

/-!
# A208059: Start with n, successively subtract each digit of the resulting sequence (the digits of a negative term being the negatives of that term's digits): a(n) is the number of steps needed to get to the first zero.

The programs for A208059, there is no canonical definition to state claims against.
-/

/-! ## A208059.P5583007312241681815

`A024969((a(n-1)+a(n-dr(n)))!)` with `a(0)=0`
-/

namespace A208059.P5583007312241681815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A024969 (Nat.factorial (a (n - 1) + a (n - SequenceMachineLib.digitalRoot (n : ℤ))).toNat)

end

end A208059.P5583007312241681815

/-! ## A208059.P1402569777701487932

`A189516((a(n-1)+a(n-dr(n)))!)` with `a(0)=0`
-/

namespace A208059.P1402569777701487932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A189516 (Nat.factorial (a (n - 1) + a (n - SequenceMachineLib.digitalRoot (n : ℤ))).toNat)

end

end A208059.P1402569777701487932

/-! ## A208059.P8096920438282838070

`A212999(lt[A213000(n+3), 15])`
-/

namespace A208059.P8096920438282838070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213000 (n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212999 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A208059.P8096920438282838070

/-!
# A208060: a(n) = 1 + 2*n + 2^2*n*[n/2] + 2^3*n*[n/2]*[n/3] + 2^4*n*[n/2]*[n/3]*[n/4] + ... where [x]=floor(x).

The programs for A208060, there is no canonical definition to state claims against.
-/

/-! ## A208060.P2820976988246365781

`∑[A350840(∑[lcm(6, n)])]`
-/

namespace A208060.P2820976988246365781
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350840 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A208060.P2820976988246365781

/-!
# A208062: Meandric numbers for a river crossing up to 4 parallel roads at n points.

The programs for A208062, there is no canonical definition to state claims against.
-/

/-! ## A208062.P17083907635506688294

`A380367(A155212(n)+4)`
-/

namespace A208062.P17083907635506688294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380367 (A155212 n + 4).toNat

end

end A208062.P17083907635506688294

/-! ## A208062.P10355666698185514178

`A096182(A014595(n))`
-/

namespace A208062.P10355666698185514178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096182 (A014595 n).toNat

end

end A208062.P10355666698185514178

/-!
# A208063: Number of n X n 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208063, there is no canonical definition to state claims against.
-/

/-! ## A208063.P2036203708900382450

`A208069(∑[4*n]+1)`
-/

namespace A208063.P2036203708900382450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208063.P2036203708900382450

/-! ## A208063.P8286456646575991047

`record[gcd(A114327(n), A208069(n+1))]`
-/

namespace A208063.P8286456646575991047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A208069 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208063.P8286456646575991047

/-!
# A208064: Number of n X 3 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208064, the canonical program `A208064.P8477497251418711656` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208064 has offset 1).

The definition of A208064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208064.P17508695911280635050

`ogf((6+24x+12x^3-6x^4)/(1-2x+2x^3-x^4))`
-/

namespace A208064.P17508695911280635050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 24, 0, 12, -6] [1, -2, 0, 2, -1] n

end

end A208064.P17508695911280635050

namespace A208064

/-- `ogf((6+24x+12x^3-6x^4)/(1-2x+2x^3-x^4))` -/
def P17508695911280635050.Spec : Prop :=
  ∀ n, P17508695911280635050.a n = A208064 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17508695911280635050.correct : P17508695911280635050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A208064, Nat.add_sub_cancel, A208064.P17508695911280635050.a, A208064.P8477497251418711656.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A208064

/-! ## A208064.P8477497251418711656

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=6, a(1)=36, a(2)=72, a(3)=144, a(4)=216`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208064

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P8477497251418711656.Spec : Prop :=
  ∀ n, P8477497251418711656.a n = A208064 (n + 1)

theorem P8477497251418711656.correct : P8477497251418711656.Spec := by
  intro n
  simp only [A208064, Nat.add_sub_cancel]

end A208064

/-! ## A208064.P6318835153691855852

`3*(A270257(n+1)+A000038(n))`
-/

namespace A208064.P6318835153691855852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A270257 (n + 1) + A000038 n)

end

end A208064.P6318835153691855852

namespace A208064

/-- `3*(A270257(n+1)+A000038(n))` -/
def P6318835153691855852.Spec : Prop :=
  ∀ n, P6318835153691855852.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P340989016479393656

`6*(A014681(n)+∑[A047241(n+1)])`
-/

namespace A208064.P340989016479393656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A014681 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A208064.P340989016479393656

namespace A208064

/-- `6*(A014681(n)+∑[A047241(n+1)])` -/
def P340989016479393656.Spec : Prop :=
  ∀ n, P340989016479393656.a n = A208064 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P340989016479393656.correct : P340989016479393656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208064] [A208064.P340989016479393656.f1, A208064.P340989016479393656.a, A208064.P8477497251418711656.a] [A014681, A014681.P5993139036264792398.a, A047241, A047241.P5476610723129142598.a]

end A208064

/-! ## A208064.P15960987337604062925

`A040311(A046109(n))*A076921(n+1)`
-/

namespace A208064.P15960987337604062925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040311 (A046109 n).toNat * A076921 (n + 1)

end

end A208064.P15960987337604062925

namespace A208064

/-- `A040311(A046109(n))*A076921(n+1)` -/
def P15960987337604062925.Spec : Prop :=
  ∀ n, P15960987337604062925.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P15845265789954743433

`A008458(A008619(n))*A008458(A110654(n))`
-/

namespace A208064.P15845265789954743433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A008619 n).toNat * A008458 (A110654 n).toNat

end

end A208064.P15845265789954743433

namespace A208064

/-- `A008458(A008619(n))*A008458(A110654(n))` -/
def P15845265789954743433.Spec : Prop :=
  ∀ n, P15845265789954743433.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P1861543911218983084

`A008458(A110654(n+1))*A008458(A110654(n))`
-/

namespace A208064.P1861543911218983084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A110654 (n + 1)).toNat * A008458 (A110654 n).toNat

end

end A208064.P1861543911218983084

namespace A208064

/-- `A008458(A110654(n+1))*A008458(A110654(n))` -/
def P1861543911218983084.Spec : Prop :=
  ∀ n, P1861543911218983084.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P16903862840823818821

`A008458(A004526(n+1))*A008458(A008619(n))`
-/

namespace A208064.P16903862840823818821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A004526 (n + 1)).toNat * A008458 (A008619 n).toNat

end

end A208064.P16903862840823818821

namespace A208064

/-- `A008458(A004526(n+1))*A008458(A008619(n))` -/
def P16903862840823818821.Spec : Prop :=
  ∀ n, P16903862840823818821.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P11470146960410162441

`A008458(A123108(n+1))*A008458(A008619(n))`
-/

namespace A208064.P11470146960410162441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A123108 (n + 1)).toNat * A008458 (A008619 n).toNat

end

end A208064.P11470146960410162441

namespace A208064

/-- `A008458(A123108(n+1))*A008458(A008619(n))` -/
def P11470146960410162441.Spec : Prop :=
  ∀ n, P11470146960410162441.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P18166349330538494731

`record[A001972(n)*A040074(n+1)]`
-/

namespace A208064.P18166349330538494731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001972 n * A040074 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208064.P18166349330538494731

namespace A208064

/-- `record[A001972(n)*A040074(n+1)]` -/
def P18166349330538494731.Spec : Prop :=
  ∀ n, P18166349330538494731.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P451204611828819552

`A008458(A008624(2*n+1))*A008458(A008624(2*n))`
-/

namespace A208064.P451204611828819552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A008624 (2 * n + 1)).toNat * A008458 (A008624 (2 * n)).toNat

end

end A208064.P451204611828819552

namespace A208064

/-- `A008458(A008624(2*n+1))*A008458(A008624(2*n))` -/
def P451204611828819552.Spec : Prop :=
  ∀ n, P451204611828819552.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P10201342668972000810

`A008458(A110655(2*n+1))*A008458(A110655(2*n))`
-/

namespace A208064.P10201342668972000810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A110655 (2 * n + 1)).toNat * A008458 (A110655 (2 * n)).toNat

end

end A208064.P10201342668972000810

namespace A208064

/-- `A008458(A110655(2*n+1))*A008458(A110655(2*n))` -/
def P10201342668972000810.Spec : Prop :=
  ∀ n, P10201342668972000810.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P17362329196412044399

`6*A008486(A007590(n+1))`
-/

namespace A208064.P17362329196412044399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A008486 (A007590 (n + 1)).toNat

end

end A208064.P17362329196412044399

namespace A208064

/-- `6*A008486(A007590(n+1))` -/
def P17362329196412044399.Spec : Prop :=
  ∀ n, P17362329196412044399.a n = A208064 (n + 1)

end A208064

/-! ## A208064.P15137607953151652385

`6*A008486(∑[A000035(n)+n])`
-/

namespace A208064.P15137607953151652385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A008486 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A208064.P15137607953151652385

namespace A208064

/-- `6*A008486(∑[A000035(n)+n])` -/
def P15137607953151652385.Spec : Prop :=
  ∀ n, P15137607953151652385.a n = A208064 (n + 1)

end A208064

/-!
# A208065: Number of n X 4 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208065, the canonical program `A208065.P2027284343498073564` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208065 has offset 1).

The definition of A208065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208065.P2027284343498073564

`ogf((10+80x+20x^2-44x^3-24x^4-24x^5+20x^6+20x^7-10x^8)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208065

/-- `ogf((10+80x+20x^2-44x^3-24x^4-24x^5+20x^6+20x^7-10x^8)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P2027284343498073564.Spec : Prop :=
  ∀ n, P2027284343498073564.a n = A208065 (n + 1)

theorem P2027284343498073564.correct : P2027284343498073564.Spec := by
  intro n
  simp only [A208065, Nat.add_sub_cancel]

end A208065

/-! ## A208065.P418832659023392381

`A208069(A027379(n+2))`
-/

namespace A208065.P418832659023392381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (A027379 (n + 2)).toNat

end

end A208065.P418832659023392381

namespace A208065

/-- `A208069(A027379(n+2))` -/
def P418832659023392381.Spec : Prop :=
  ∀ n, P418832659023392381.a n = A208065 (n + 1)

end A208065

/-!
# A208066: Number of n X 5 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208066, the canonical program `A208066.P2396975076084028607` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208066 has offset 1).

The definition of A208066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208066.P2396975076084028607

`ogf((16+224x+160x^2+112x^3-48x^4-80x^5+32x^6+32x^7-16x^8)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208066

/-- `ogf((16+224x+160x^2+112x^3-48x^4-80x^5+32x^6+32x^7-16x^8)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P2396975076084028607.Spec : Prop :=
  ∀ n, P2396975076084028607.a n = A208066 (n + 1)

theorem P2396975076084028607.correct : P2396975076084028607.Spec := by
  intro n
  simp only [A208066, Nat.add_sub_cancel]

end A208066

/-! ## A208066.P15700689995130336415

`A208069(Δ[A023545(n+1)])`
-/

namespace A208066.P15700689995130336415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (f1 (n + 1) - f1 n).toNat

end

end A208066.P15700689995130336415

namespace A208066

/-- `A208069(Δ[A023545(n+1)])` -/
def P15700689995130336415.Spec : Prop :=
  ∀ n, P15700689995130336415.a n = A208066 (n + 1)

end A208066

/-!
# A208067: Number of n X 6 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208067, there is no canonical definition to state claims against.
-/

/-! ## A208067.P9253875277951145803

`A208069(A052905(n+3))`
-/

namespace A208067.P9253875277951145803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (A052905 (n + 3)).toNat

end

end A208067.P9253875277951145803

/-!
# A208068: Number of n X 7 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208068, there is no canonical definition to state claims against.
-/

/-! ## A208068.P18025353083273403123

`A208069(A055999(n+4))`
-/

namespace A208068.P18025353083273403123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (A055999 (n + 4)).toNat

end

end A208068.P18025353083273403123

/-!
# A208069: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208069, there is no canonical definition to state claims against.
-/

/-! ## A208069.P17926100873098314082

`A033676(A207589(n+1)*A208555(n+1))`
-/

namespace A208069.P17926100873098314082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A207589 (n + 1) * A208555 (n + 1)).toNat

end

end A208069.P17926100873098314082

/-! ## A208069.P9995329143471849241

`A208688(n+1)-A279948(∑[n])`
-/

namespace A208069.P9995329143471849241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208688 (n + 1) - A279948 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A208069.P9995329143471849241

/-! ## A208069.P3901895579686600756

`A207928(A114327(n)+A077168(n))`
-/

namespace A208069.P3901895579686600756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207928 (A114327 n + A077168 n).toNat

end

end A208069.P3901895579686600756

/-! ## A208069.P16112728551046130297

`A208840(n+1)-A279948(A000217(n))`
-/

namespace A208069.P16112728551046130297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208840 (n + 1) - A279948 (A000217 n).toNat

end

end A208069.P16112728551046130297

/-!
# A208070: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208070, the canonical program `A208070.P12809012784467097456` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208070 has offset 1).

The definition of A208070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208070.P12809012784467097456

`A207840(n+1)/A206981(n+1)*A208380(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A208070

/-- `A207840(n+1)/A206981(n+1)*A208380(n+1)` -/
def P12809012784467097456.Spec : Prop :=
  ∀ n, P12809012784467097456.a n = (A208070 (n + 1) : ℚ)

end A208070

/-! ## A208070.P16555695319581132677

`sqrt(A207924(n+1))*sqrt(A208071(n+1))`
-/

namespace A208070.P16555695319581132677
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207924 (n + 1) : ℝ) * Real.sqrt (A208071 (n + 1) : ℝ)

end

end A208070.P16555695319581132677

namespace A208070

/-- `sqrt(A207924(n+1))*sqrt(A208071(n+1))` -/
def P16555695319581132677.Spec : Prop :=
  ∀ n, P16555695319581132677.a n = (A208070 (n + 1) : ℝ)

end A208070

/-! ## A208070.P4424570811086149022

`sqrt(A207924(n+1)*A208071(n+1))`
-/

namespace A208070.P4424570811086149022
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207924 (n + 1) * A208071 (n + 1) : ℝ)

end

end A208070.P4424570811086149022

namespace A208070

/-- `sqrt(A207924(n+1)*A208071(n+1))` -/
def P4424570811086149022.Spec : Prop :=
  ∀ n, P4424570811086149022.a n = (A208070 (n + 1) : ℝ)

end A208070

/-! ## A208070.P2350048626892378998

`A208069(A167499(n+3))`
-/

namespace A208070.P2350048626892378998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (A167499 (n + 3)).toNat

end

end A208070.P2350048626892378998

namespace A208070

/-- `A208069(A167499(n+3))` -/
def P2350048626892378998.Spec : Prop :=
  ∀ n, P2350048626892378998.a n = A208070 (n + 1)

end A208070

/-!
# A208071: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208071, the canonical program `A208071.P11970147314591219086` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208071 has offset 1).

The definition of A208071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208071.P11970147314591219086

`(A208380(n+1)/A006355(n+3))²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A208071

/-- `(A208380(n+1)/A006355(n+3))²` -/
def P11970147314591219086.Spec : Prop :=
  ∀ n, P11970147314591219086.a n = (A208071 (n + 1) : ℚ)

end A208071

/-! ## A208071.P15321412607424324121

`A208380(n+1)/A206981(n+1)*A208380(n+1)`
-/

namespace A208071.P15321412607424324121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208380 (n + 1) : ℚ) / (A206981 (n + 1) : ℚ) * (A208380 (n + 1) : ℚ)

end

end A208071.P15321412607424324121

namespace A208071

/-- `A208380(n+1)/A206981(n+1)*A208380(n+1)` -/
def P15321412607424324121.Spec : Prop :=
  ∀ n, P15321412607424324121.a n = (A208071 (n + 1) : ℚ)

end A208071

/-! ## A208071.P8914881687867561548

`A208070(n+1)/A207924(n+1)*A208070(n+1)`
-/

namespace A208071.P8914881687867561548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208070 (n + 1) : ℚ) / (A207924 (n + 1) : ℚ) * (A208070 (n + 1) : ℚ)

end

end A208071.P8914881687867561548

namespace A208071

/-- `A208070(n+1)/A207924(n+1)*A208070(n+1)` -/
def P8914881687867561548.Spec : Prop :=
  ∀ n, P8914881687867561548.a n = (A208071 (n + 1) : ℚ)

end A208071

/-! ## A208071.P3446105117013584520

`(A208070(n+1)/A207840(n+1))²*A206981(n+1)`
-/

namespace A208071.P3446105117013584520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A208070 (n + 1) : ℚ) / (A207840 (n + 1) : ℚ)) ^ 2 * (A206981 (n + 1) : ℚ)

end

end A208071.P3446105117013584520

namespace A208071

/-- `(A208070(n+1)/A207840(n+1))²*A206981(n+1)` -/
def P3446105117013584520.Spec : Prop :=
  ∀ n, P3446105117013584520.a n = (A208071 (n + 1) : ℚ)

end A208071

/-! ## A208071.P8464116839185888929

`A208380(n+1)²/A206981(n+1)`
-/

namespace A208071.P8464116839185888929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208380 (n + 1) ^ 2 : ℚ) / (A206981 (n + 1) : ℚ)

end

end A208071.P8464116839185888929

namespace A208071

/-- `A208380(n+1)²/A206981(n+1)` -/
def P8464116839185888929.Spec : Prop :=
  ∀ n, P8464116839185888929.a n = (A208071 (n + 1) : ℚ)

end A208071

/-! ## A208071.P18322369485629889306

`A208070(n+1)²/A207924(n+1)`
-/

namespace A208071.P18322369485629889306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208070 (n + 1) ^ 2 : ℚ) / (A207924 (n + 1) : ℚ)

end

end A208071.P18322369485629889306

namespace A208071

/-- `A208070(n+1)²/A207924(n+1)` -/
def P18322369485629889306.Spec : Prop :=
  ∀ n, P18322369485629889306.a n = (A208071 (n + 1) : ℚ)

end A208071

/-!
# A208072: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 1 1 1 horizontally and 0 0 1 and 0 1 1 vertically.

The programs for A208072, there is no canonical definition to state claims against.
-/

/-! ## A208072.P10040890046959385934

`A208069(A056119(n)+28)`
-/

namespace A208072.P10040890046959385934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208069 (A056119 n + 28).toNat

end

end A208072.P10040890046959385934

/-!
# A208073: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208073, there is no canonical definition to state claims against.
-/

/-! ## A208073.P8356372851595892117

`A208078(∑[4*n]+1)`
-/

namespace A208073.P8356372851595892117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208073.P8356372851595892117

/-! ## A208073.P433913880221641338

`record[A208078(A330613(n+1))]`
-/

namespace A208073.P433913880221641338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208073.P433913880221641338

/-! ## A208073.P11446005468239368114

`record[A003982(n)*A208078(n+1)]`
-/

namespace A208073.P11446005468239368114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A208078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208073.P11446005468239368114

/-! ## A208073.P17650231712673688151

`record[gcd(A114327(n), A208078(n+1))]`
-/

namespace A208073.P17650231712673688151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A208078 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208073.P17650231712673688151

/-! ## A208073.P9196947562509821448

`record[A203994(n+1)*A208078(n+1)]`
-/

namespace A208073.P9196947562509821448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203994 (n + 1) * A208078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208073.P9196947562509821448

/-!
# A208074: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208074, there is no canonical definition to state claims against.
-/

/-! ## A208074.P13596498318745203194

`A208078(A055998(n+2))`
-/

namespace A208074.P13596498318745203194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (A055998 (n + 2)).toNat

end

end A208074.P13596498318745203194

/-!
# A208075: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208075, there is no canonical definition to state claims against.
-/

/-! ## A208075.P12587305929970080587

`A208078(eq[4, A193592(n)])`
-/

namespace A208075.P12587305929970080587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A208075.P12587305929970080587

/-!
# A208076: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208076, there is no canonical definition to state claims against.
-/

/-! ## A208076.P12244860738598080960

`A208078(eq[3, A219347(n)])`
-/

namespace A208076.P12244860738598080960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A208076.P12244860738598080960

/-!
# A208077: Number of n X 7 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208077, there is no canonical definition to state claims against.
-/

/-! ## A208077.P7653891699018565488

`A208078(A055999(n+4))`
-/

namespace A208077.P7653891699018565488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (A055999 (n + 4)).toNat

end

end A208077.P7653891699018565488

/-!
# A208078: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208078, there is no canonical definition to state claims against.
-/

/-! ## A208078.P3248968284588304025

`A208688(n+1)+A186745(A292943(n+1))`
-/

namespace A208078.P3248968284588304025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208688 (n + 1) + A186745 (A292943 (n + 1)).toNat

end

end A208078.P3248968284588304025

/-! ## A208078.P13918600957373756340

`A208840(n+1)+A186745(A292943(n+1))`
-/

namespace A208078.P13918600957373756340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208840 (n + 1) + A186745 (A292943 (n + 1)).toNat

end

end A208078.P13918600957373756340

/-! ## A208078.P8133109988625218601

`or(A033676(A208501(n+1)²), A208688(n+1))`
-/

namespace A208078.P8133109988625218601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A033676 (A208501 (n + 1) ^ 2).toNat) (A208688 (n + 1))

end

end A208078.P8133109988625218601

/-! ## A208078.P5102926243422100128

`or(A033676(A208501(n+1)²), A208840(n+1))`
-/

namespace A208078.P5102926243422100128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A033676 (A208501 (n + 1) ^ 2).toNat) (A208840 (n + 1))

end

end A208078.P5102926243422100128

/-! ## A208078.P6024879058841719785

`or(A207589(A187829(n+1)), A207717(n+1))`
-/

namespace A208078.P6024879058841719785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A207589 (A187829 (n + 1)).toNat) (A207717 (n + 1))

end

end A208078.P6024879058841719785

/-!
# A208079: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208079, the canonical program `A208079.P11498741564222365802` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208079 has offset 1).

The definition of A208079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208079.P1842538339281314540

`ogf((9+36x-9x^2)/(1-5x-5x^2+x^3))`
-/

namespace A208079.P1842538339281314540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 36, -9] [1, -5, -5, 1] n

end

end A208079.P1842538339281314540

namespace A208079

/-- `ogf((9+36x-9x^2)/(1-5x-5x^2+x^3))` -/
def P1842538339281314540.Spec : Prop :=
  ∀ n, P1842538339281314540.a n = A208079 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1842538339281314540.correct : P1842538339281314540.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A208079, Nat.add_sub_cancel, A208079.P1842538339281314540.a, A208079.P11498741564222365802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A208079

/-! ## A208079.P11498741564222365802

`5*a(n-1)+5*a(n-2)-a(n-3)` with `a(0)=9, a(1)=81, a(2)=441`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208079

/-- `5*a(n-1)+5*a(n-2)-a(n-3)` -/
def P11498741564222365802.Spec : Prop :=
  ∀ n, P11498741564222365802.a n = A208079 (n + 1)

theorem P11498741564222365802.correct : P11498741564222365802.Spec := by
  intro n
  simp only [A208079, Nat.add_sub_cancel]

end A208079

/-! ## A208079.P2595116062558307902

`(3*A078057(n))²`
-/

namespace A208079.P2595116062558307902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A078057 n) ^ 2

end

end A208079.P2595116062558307902

namespace A208079

/-- `(3*A078057(n))²` -/
def P2595116062558307902.Spec : Prop :=
  ∀ n, P2595116062558307902.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2595116062558307902.correct : P2595116062558307902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P2595116062558307902.a, A208079.P11498741564222365802.a] [A078057, A078057.P11711622473166393026.a]

end A208079

/-! ## A208079.P5035005244572247411

`9*A090390(n+1)`
-/

namespace A208079.P5035005244572247411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A090390 (n + 1)

end

end A208079.P5035005244572247411

namespace A208079

/-- `9*A090390(n+1)` -/
def P5035005244572247411.Spec : Prop :=
  ∀ n, P5035005244572247411.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5035005244572247411.correct : P5035005244572247411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P5035005244572247411.a, A208079.P11498741564222365802.a] [A090390, A090390.P4279728042905661139.a]

end A208079

/-! ## A208079.P15714605276548746053

`9*A111587(2*n)`
-/

namespace A208079.P15714605276548746053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A111587 (2 * n)

end

end A208079.P15714605276548746053

namespace A208079

/-- `9*A111587(2*n)` -/
def P15714605276548746053.Spec : Prop :=
  ∀ n, P15714605276548746053.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15714605276548746053.correct : P15714605276548746053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P15714605276548746053.a, A208079.P11498741564222365802.a] [A111587, A111587.P17897863016275322130.a]

end A208079

/-! ## A208079.P2379561497289255116

`∑[3*A052542(n)]²`
-/

namespace A208079.P2379561497289255116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A052542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A208079.P2379561497289255116

namespace A208079

/-- `∑[3*A052542(n)]²` -/
def P2379561497289255116.Spec : Prop :=
  ∀ n, P2379561497289255116.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2379561497289255116.correct : P2379561497289255116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P2379561497289255116.f1, A208079.P2379561497289255116.a, A208079.P11498741564222365802.a] [A052542, A052542.P15719751164566101536.a]

end A208079

/-! ## A208079.P18310905267322308733

`(3*A054458(∑[n]))²`
-/

namespace A208079.P18310905267322308733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A054458 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P18310905267322308733

namespace A208079

/-- `(3*A054458(∑[n]))²` -/
def P18310905267322308733.Spec : Prop :=
  ∀ n, P18310905267322308733.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P8015624724994126453

`Δ[3*A052937(n)]²`
-/

namespace A208079.P8015624724994126453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A052937 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A208079.P8015624724994126453

namespace A208079

/-- `Δ[3*A052937(n)]²` -/
def P8015624724994126453.Spec : Prop :=
  ∀ n, P8015624724994126453.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8015624724994126453.correct : P8015624724994126453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P8015624724994126453.f1, A208079.P8015624724994126453.a, A208079.P11498741564222365802.a] [A052937, A052937.P9796831318337354493.a]

end A208079

/-! ## A208079.P14764281772453045841

`(3*A001333(n+1))²`
-/

namespace A208079.P14764281772453045841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A001333 (n + 1)) ^ 2

end

end A208079.P14764281772453045841

namespace A208079

/-- `(3*A001333(n+1))²` -/
def P14764281772453045841.Spec : Prop :=
  ∀ n, P14764281772453045841.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14764281772453045841.correct : P14764281772453045841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P14764281772453045841.a, A208079.P11498741564222365802.a] [A001333, A001333.P7655660048620087713.a]

end A208079

/-! ## A208079.P5373211672684923941

`(3*A123335(n+1))²`
-/

namespace A208079.P5373211672684923941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A123335 (n + 1)) ^ 2

end

end A208079.P5373211672684923941

namespace A208079

/-- `(3*A123335(n+1))²` -/
def P5373211672684923941.Spec : Prop :=
  ∀ n, P5373211672684923941.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5373211672684923941.correct : P5373211672684923941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P5373211672684923941.a, A208079.P11498741564222365802.a] [A123335, A123335.P5525109471307577526.a]

end A208079

/-! ## A208079.P4308115361970638217

`(6*A024537(n)-3)²`
-/

namespace A208079.P4308115361970638217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * A024537 n - 3) ^ 2

end

end A208079.P4308115361970638217

namespace A208079

/-- `(6*A024537(n)-3)²` -/
def P4308115361970638217.Spec : Prop :=
  ∀ n, P4308115361970638217.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4308115361970638217.correct : P4308115361970638217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P4308115361970638217.a, A208079.P11498741564222365802.a] [A024537, A024537.P13996438915032775300.a]

end A208079

/-! ## A208079.P16135446566052135308

`Δ[3*∑[A001333(n)]]²`
-/

namespace A208079.P16135446566052135308
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A208079.P16135446566052135308

namespace A208079

/-- `Δ[3*∑[A001333(n)]]²` -/
def P16135446566052135308.Spec : Prop :=
  ∀ n, P16135446566052135308.a n = A208079 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16135446566052135308.correct : P16135446566052135308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208079] [A208079.P16135446566052135308.f2, A208079.P16135446566052135308.f1, A208079.P16135446566052135308.a, A208079.P11498741564222365802.a] [A001333, A001333.P7655660048620087713.a]

end A208079

/-! ## A208079.P672337823615178344

`(3*A208339(∑[n+1]))²`
-/

namespace A208079.P672337823615178344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A208339 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P672337823615178344

namespace A208079

/-- `(3*A208339(∑[n+1]))²` -/
def P672337823615178344.Spec : Prop :=
  ∀ n, P672337823615178344.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P10884276170010931239

`(3*A208345(∑[n+1]))²`
-/

namespace A208079.P10884276170010931239
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A208345 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P10884276170010931239

namespace A208079

/-- `(3*A208345(∑[n+1]))²` -/
def P10884276170010931239.Spec : Prop :=
  ∀ n, P10884276170010931239.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P10206890040886556290

`(3*A208517(∑[n+1]))²`
-/

namespace A208079.P10206890040886556290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A208517 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P10206890040886556290

namespace A208079

/-- `(3*A208517(∑[n+1]))²` -/
def P10206890040886556290.Spec : Prop :=
  ∀ n, P10206890040886556290.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P5599577238394577004

`(3*A208611(∑[n+1]))²`
-/

namespace A208079.P5599577238394577004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A208611 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P5599577238394577004

namespace A208079

/-- `(3*A208611(∑[n+1]))²` -/
def P5599577238394577004.Spec : Prop :=
  ∀ n, P5599577238394577004.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P7831223480500388637

`(3*A209129(∑[n+1]))²`
-/

namespace A208079.P7831223480500388637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A209129 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P7831223480500388637

namespace A208079

/-- `(3*A209129(∑[n+1]))²` -/
def P7831223480500388637.Spec : Prop :=
  ∀ n, P7831223480500388637.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P13168214121547767111

`(3*A209140(∑[n+1]))²`
-/

namespace A208079.P13168214121547767111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A209140 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P13168214121547767111

namespace A208079

/-- `(3*A209140(∑[n+1]))²` -/
def P13168214121547767111.Spec : Prop :=
  ∀ n, P13168214121547767111.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P9302675277029672037

`(3*A209169(∑[n+1]))²`
-/

namespace A208079.P9302675277029672037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A209169 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P9302675277029672037

namespace A208079

/-- `(3*A209169(∑[n+1]))²` -/
def P9302675277029672037.Spec : Prop :=
  ∀ n, P9302675277029672037.a n = A208079 (n + 1)

end A208079

/-! ## A208079.P15831123831771625597

`(3*A209696(∑[n+1]))²`
-/

namespace A208079.P15831123831771625597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * A209696 (∑ j ∈ Finset.range (n + 1), f1 j)) ^ 2

end

end A208079.P15831123831771625597

namespace A208079

/-- `(3*A209696(∑[n+1]))²` -/
def P15831123831771625597.Spec : Prop :=
  ∀ n, P15831123831771625597.a n = A208079 (n + 1)

end A208079

/-!
# A208080: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208080, the canonical program `A208080.P2900871514439493215` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208080 has offset 1).

The definition of A208080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208080.P2900871514439493215

`ogf((15+165x+285x^2-435x^3-405x^4+405x^5-15x^6-15x^7)/(1-4x-40x^2-24x^3+70x^4+28x^5-36x^6+x^8))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208080

/-- `ogf((15+165x+285x^2-435x^3-405x^4+405x^5-15x^6-15x^7)/(1-4x-40x^2-24x^3+70x^4+28x^5-36x^6+x^8))` -/
def P2900871514439493215.Spec : Prop :=
  ∀ n, P2900871514439493215.a n = A208080 (n + 1)

theorem P2900871514439493215.correct : P2900871514439493215.Spec := by
  intro n
  simp only [A208080, Nat.add_sub_cancel]

end A208080

/-! ## A208080.P7865027583063731126

`sqrt(A208079(n+1))*sqrt(A208081(n+1))`
-/

namespace A208080.P7865027583063731126
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A208079 (n + 1) : ℝ) * Real.sqrt (A208081 (n + 1) : ℝ)

end

end A208080.P7865027583063731126

namespace A208080

/-- `sqrt(A208079(n+1))*sqrt(A208081(n+1))` -/
def P7865027583063731126.Spec : Prop :=
  ∀ n, P7865027583063731126.a n = (A208080 (n + 1) : ℝ)

end A208080

/-! ## A208080.P5124380328257800534

`sqrt(A208079(n+1)*A208081(n+1))`
-/

namespace A208080.P5124380328257800534
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A208079 (n + 1) * A208081 (n + 1) : ℝ)

end

end A208080.P5124380328257800534

namespace A208080

/-- `sqrt(A208079(n+1)*A208081(n+1))` -/
def P5124380328257800534.Spec : Prop :=
  ∀ n, P5124380328257800534.a n = (A208080 (n + 1) : ℝ)

end A208080

/-! ## A208080.P11044354381601454655

`sqrt(9*A090390(n+1)*A208081(n+1))`
-/

namespace A208080.P11044354381601454655
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (9 * A090390 (n + 1) * A208081 (n + 1) : ℝ)

end

end A208080.P11044354381601454655

namespace A208080

/-- `sqrt(9*A090390(n+1)*A208081(n+1))` -/
def P11044354381601454655.Spec : Prop :=
  ∀ n, P11044354381601454655.a n = (A208080 (n + 1) : ℝ)

end A208080

/-! ## A208080.P13427362893782524860

`A208078(A056000(n)+15)`
-/

namespace A208080.P13427362893782524860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (A056000 n + 15).toNat

end

end A208080.P13427362893782524860

namespace A208080

/-- `A208078(A056000(n)+15)` -/
def P13427362893782524860.Spec : Prop :=
  ∀ n, P13427362893782524860.a n = A208080 (n + 1)

end A208080

/-!
# A208081: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208081, there is no canonical definition to state claims against.
-/

/-! ## A208081.P12945220341814852923

`(5*A051736(n))²`
-/

namespace A208081.P12945220341814852923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * A051736 n) ^ 2

end

end A208081.P12945220341814852923

/-! ## A208081.P11611002694131703491

`A208080(n+1)/A208079(n+1)*A208080(n+1)`
-/

namespace A208081.P11611002694131703491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208080 (n + 1) : ℚ) / (A208079 (n + 1) : ℚ) * (A208080 (n + 1) : ℚ)

end

end A208081.P11611002694131703491

/-! ## A208081.P898480938909413531

`A208080(n+1)²/A208079(n+1)`
-/

namespace A208081.P898480938909413531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208080 (n + 1) ^ 2 : ℚ) / (A208079 (n + 1) : ℚ)

end

end A208081.P898480938909413531

/-!
# A208082: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 0 and 0 1 0 vertically.

The programs for A208082, there is no canonical definition to state claims against.
-/

/-! ## A208082.P333503251468435367

`A208078(eq[11, A066657(n)])`
-/

namespace A208082.P333503251468435367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208078 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A208082.P333503251468435367

/-!
# A208083: Number of primes of the form 2^n - 2^k - 1, 1 <= k < n.

The programs for A208083, there is no canonical definition to state claims against.
-/

/-! ## A208083.P15045003663518701203

`A095058(C(2, n+2)+n)+A012245(A126717(n))`
-/

namespace A208083.P15045003663518701203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095058 (Nat.choose 2 (n + 2) + n) + A012245 (A126717 n).toNat

end

end A208083.P15045003663518701203

/-! ## A208083.P3714644869810126577

`A095058(A028310(n))+A012245(A126717(n))`
-/

namespace A208083.P3714644869810126577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095058 (A028310 n).toNat + A012245 (A126717 n).toNat

end

end A208083.P3714644869810126577

/-! ## A208083.P4631216639810905104

`A095058(A000007(n)+n)+A012245(A126717(n))`
-/

namespace A208083.P4631216639810905104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095058 (A000007 n + (n : ℤ)).toNat + A012245 (A126717 n).toNat

end

end A208083.P4631216639810905104

/-! ## A208083.P17794652519886735255

`A095058(A028310(n))+A089026(A126717(n)+1)-1`
-/

namespace A208083.P17794652519886735255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095058 (A028310 n).toNat + (A089026 (A126717 n + 1).toNat - 1)

end

end A208083.P17794652519886735255

/-! ## A208083.P11060345167324633939

`A095058(A151878(n)+n)+A012245(A126717(n))`
-/

namespace A208083.P11060345167324633939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095058 (A151878 n + (n : ℤ)).toNat + A012245 (A126717 n).toNat

end

end A208083.P11060345167324633939

/-!
# A208084: Number of (n+1) X (n+1) 0..1 arrays with every 2 X 2 subblock having the same number of equal edges as its horizontal neighbors and a different number from its vertical neighbors, and new values 0..1 introduced in row major order.

The programs for A208084, there is no canonical definition to state claims against.
-/

/-! ## A208084.P6800000598929927834

`A208085(∑[4*n]+1)`
-/

namespace A208084.P6800000598929927834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208085 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208084.P6800000598929927834

/-!
# A208086: Number of 4 X (n+1) 0..1 arrays with every 2 X 2 subblock having the same number of equal edges as its horizontal neighbors and a different number from its vertical neighbors, and new values 0..1 introduced in row major order.

The programs for A208086, the canonical program `A208086.P7690875717955733551` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208086 has offset 1).

The definition of A208086 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 237 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208086.P16383895842777346797

`ogf((24-16x-34x^2+14x^3)/(1-3x+3x^3-x^4))`
-/

namespace A208086.P16383895842777346797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -16, -34, 14] [1, -3, 0, 3, -1] n

end

end A208086.P16383895842777346797

namespace A208086

/-- `ogf((24-16x-34x^2+14x^3)/(1-3x+3x^3-x^4))` -/
def P16383895842777346797.Spec : Prop :=
  ∀ n, P16383895842777346797.a n = A208086 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16383895842777346797.correct : P16383895842777346797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A208086, Nat.add_sub_cancel, A208086.P16383895842777346797.a, A208086.P7690875717955733551.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A208086

/-! ## A208086.P7690875717955733551

`3*a(n-1)-3*a(n-3)+a(n-4)` with `a(0)=24, a(1)=56, a(2)=134, a(3)=344`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208086

/-- `3*a(n-1)-3*a(n-3)+a(n-4)` -/
def P7690875717955733551.Spec : Prop :=
  ∀ n, P7690875717955733551.a n = A208086 (n + 1)

theorem P7690875717955733551.correct : P7690875717955733551.Spec := by
  intro n
  simp only [A208086, Nat.add_sub_cancel]

end A208086

/-! ## A208086.P9710256436152016095

`A175395(4+n)+6`
-/

namespace A208086.P9710256436152016095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175395 (4 + n) + 6

end

end A208086.P9710256436152016095

namespace A208086

/-- `A175395(4+n)+6` -/
def P9710256436152016095.Spec : Prop :=
  ∀ n, P9710256436152016095.a n = A208086 (n + 1)

end A208086

/-! ## A208086.P4643023064607848786

`2*(A020701(n)²+3)`
-/

namespace A208086.P4643023064607848786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A020701 n ^ 2 + 3)

end

end A208086.P4643023064607848786

namespace A208086

/-- `2*(A020701(n)²+3)` -/
def P4643023064607848786.Spec : Prop :=
  ∀ n, P4643023064607848786.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4643023064607848786.correct : P4643023064607848786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P4643023064607848786.a, A208086.P7690875717955733551.a] [A020701, A020701.P3023773977330208485.a]

end A208086

/-! ## A208086.P1522177461731788738

`2*(A301960(n+2)+3)`
-/

namespace A208086.P1522177461731788738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A301960 (n + 2) + 3)

end

end A208086.P1522177461731788738

namespace A208086

/-- `2*(A301960(n+2)+3)` -/
def P1522177461731788738.Spec : Prop :=
  ∀ n, P1522177461731788738.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1522177461731788738.correct : P1522177461731788738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P1522177461731788738.a, A208086.P7690875717955733551.a] [A301960, A301960.P13188218837683885289.a]

end A208086

/-! ## A208086.P11395522510871001404

`2*A007598(n+4)+6`
-/

namespace A208086.P11395522510871001404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007598 (n + 4) + 6

end

end A208086.P11395522510871001404

namespace A208086

/-- `2*A007598(n+4)+6` -/
def P11395522510871001404.Spec : Prop :=
  ∀ n, P11395522510871001404.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11395522510871001404.correct : P11395522510871001404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P11395522510871001404.a, A208086.P7690875717955733551.a] [A007598, A007598.P12226372241189459830.a, A000045, A000045.P11838749114346432762.a]

end A208086

/-! ## A208086.P17308075105070542257

`2*A080097(n+2)+8`
-/

namespace A208086.P17308075105070542257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A080097 (n + 2) + 8

end

end A208086.P17308075105070542257

namespace A208086

/-- `2*A080097(n+2)+8` -/
def P17308075105070542257.Spec : Prop :=
  ∀ n, P17308075105070542257.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17308075105070542257.correct : P17308075105070542257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P17308075105070542257.a, A208086.P7690875717955733551.a] [A080097, A080097.P7305383874101975080.a, A000045, A000045.P11838749114346432762.a]

end A208086

/-! ## A208086.P12679440372860889743

`2*(Δ[A020743(n)]²+3)`
-/

namespace A208086.P12679440372860889743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020743 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) - f1 n) ^ 2 + 3)

end

end A208086.P12679440372860889743

namespace A208086

/-- `2*(Δ[A020743(n)]²+3)` -/
def P12679440372860889743.Spec : Prop :=
  ∀ n, P12679440372860889743.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12679440372860889743.correct : P12679440372860889743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P12679440372860889743.f1, A208086.P12679440372860889743.a, A208086.P7690875717955733551.a] [A020743, A020743.P12649817717778317435.a, A018910, A018910.P6801859677616987351.a]

end A208086

/-! ## A208086.P14082771150215840165

`2*(A000045(n+4)²+3)`
-/

namespace A208086.P14082771150215840165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000045 (n + 4) ^ 2 + 3)

end

end A208086.P14082771150215840165

namespace A208086

/-- `2*(A000045(n+4)²+3)` -/
def P14082771150215840165.Spec : Prop :=
  ∀ n, P14082771150215840165.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14082771150215840165.correct : P14082771150215840165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P14082771150215840165.a, A208086.P7690875717955733551.a] [A000045, A000045.P11838749114346432762.a]

end A208086

/-! ## A208086.P9265014019538929487

`2*(A152163(n+6)²+3)`
-/

namespace A208086.P9265014019538929487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A152163 (n + 6) ^ 2 + 3)

end

end A208086.P9265014019538929487

namespace A208086

/-- `2*(A152163(n+6)²+3)` -/
def P9265014019538929487.Spec : Prop :=
  ∀ n, P9265014019538929487.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9265014019538929487.correct : P9265014019538929487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P9265014019538929487.a, A208086.P7690875717955733551.a] [A152163, A152163.P15912959983015136417.a]

end A208086

/-! ## A208086.P8253474387577086267

`2*(Δ[A001654(n+3)]+3)`
-/

namespace A208086.P8253474387577086267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n + 3)

end

end A208086.P8253474387577086267

namespace A208086

/-- `2*(Δ[A001654(n+3)]+3)` -/
def P8253474387577086267.Spec : Prop :=
  ∀ n, P8253474387577086267.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8253474387577086267.correct : P8253474387577086267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P8253474387577086267.f1, A208086.P8253474387577086267.a, A208086.P7690875717955733551.a] [A001654, A001654.P2587154079132953885.a]

end A208086

/-! ## A208086.P5011868500031903065

`2*((A006327(n+4)+3)²+3)`
-/

namespace A208086.P5011868500031903065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((A006327 (n + 4) + 3) ^ 2 + 3)

end

end A208086.P5011868500031903065

namespace A208086

/-- `2*((A006327(n+4)+3)²+3)` -/
def P5011868500031903065.Spec : Prop :=
  ∀ n, P5011868500031903065.a n = A208086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5011868500031903065.correct : P5011868500031903065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P5011868500031903065.a, A208086.P7690875717955733551.a] [A006327, A006327.P16731944309453537489.a, A000045, A000045.P11838749114346432762.a]

end A208086

/-! ## A208086.P14530861363713641674

`A208087(n+1)/3`
-/

namespace A208086.P14530861363713641674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208087 (n + 1) : ℚ) / 3

end

end A208086.P14530861363713641674

namespace A208086

/-- `A208087(n+1)/3` -/
def P14530861363713641674.Spec : Prop :=
  ∀ n, P14530861363713641674.a n = (A208086 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14530861363713641674.correct : P14530861363713641674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P14530861363713641674.a, A208086.P7690875717955733551.a] [A208087, A208087.P2685593886238899813.a]

end A208086

/-! ## A208086.P9425916451036335427

`A208089(n+1)/9`
-/

namespace A208086.P9425916451036335427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208089 (n + 1) : ℚ) / 9

end

end A208086.P9425916451036335427

namespace A208086

/-- `A208089(n+1)/9` -/
def P9425916451036335427.Spec : Prop :=
  ∀ n, P9425916451036335427.a n = (A208086 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9425916451036335427.correct : P9425916451036335427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208086] [A208086.P9425916451036335427.a, A208086.P7690875717955733551.a] [A208089, A208089.P17751822590608355561.a, A208087, A208087.P2685593886238899813.a]

end A208086

/-! ## A208086.P3283437206818658727

`A208085(∑[n+2]+4)`
-/

namespace A208086.P3283437206818658727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208085 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A208086.P3283437206818658727

namespace A208086

/-- `A208085(∑[n+2]+4)` -/
def P3283437206818658727.Spec : Prop :=
  ∀ n, P3283437206818658727.a n = A208086 (n + 1)

end A208086

/-!
# A208087: Number of 6 X (n+1) 0..1 arrays with every 2 X 2 subblock having the same number of equal edges as its horizontal neighbors and a different number from its vertical neighbors, and new values 0..1 introduced in row major order.

The programs for A208087, the canonical program `A208087.P2685593886238899813` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208087 has offset 1).

The definition of A208087 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208087.P8140314803241990322

`ogf((72-48x-102x^2+42x^3)/(1-3x+3x^3-x^4))`
-/

namespace A208087.P8140314803241990322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [72, -48, -102, 42] [1, -3, 0, 3, -1] n

end

end A208087.P8140314803241990322

namespace A208087

/-- `ogf((72-48x-102x^2+42x^3)/(1-3x+3x^3-x^4))` -/
def P8140314803241990322.Spec : Prop :=
  ∀ n, P8140314803241990322.a n = A208087 (n + 1)

end A208087

/-! ## A208087.P2685593886238899813

`3*A208086(1+n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A208087

/-- `3*A208086(1+n)` -/
def P2685593886238899813.Spec : Prop :=
  ∀ n, P2685593886238899813.a n = A208087 (n + 1)

theorem P2685593886238899813.correct : P2685593886238899813.Spec := by
  intro n
  simp only [A208087, Nat.add_sub_cancel]

end A208087

/-! ## A208087.P1944476271045606876

`3*(A175395(n+4)+6)`
-/

namespace A208087.P1944476271045606876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A175395 (n + 4) + 6)

end

end A208087.P1944476271045606876

namespace A208087

/-- `3*(A175395(n+4)+6)` -/
def P1944476271045606876.Spec : Prop :=
  ∀ n, P1944476271045606876.a n = A208087 (n + 1)

end A208087

/-! ## A208087.P143226015304001724

`6*(A020695(1+n)²+3)`
-/

namespace A208087.P143226015304001724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A020695 (1 + n) ^ 2 + 3)

end

end A208087.P143226015304001724

namespace A208087

/-- `6*(A020695(1+n)²+3)` -/
def P143226015304001724.Spec : Prop :=
  ∀ n, P143226015304001724.a n = A208087 (n + 1)

end A208087

/-! ## A208087.P2718352937939687558

`6*(A152163(n+6)²+3)`
-/

namespace A208087.P2718352937939687558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A152163 (n + 6) ^ 2 + 3)

end

end A208087.P2718352937939687558

namespace A208087

/-- `6*(A152163(n+6)²+3)` -/
def P2718352937939687558.Spec : Prop :=
  ∀ n, P2718352937939687558.a n = A208087 (n + 1)

end A208087

/-! ## A208087.P6659219593744469378

`A208086(n+1)+A208086(n+1)+A208086(n+1)`
-/

namespace A208087.P6659219593744469378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208086 (n + 1) + A208086 (n + 1) + A208086 (n + 1)

end

end A208087.P6659219593744469378

namespace A208087

/-- `A208086(n+1)+A208086(n+1)+A208086(n+1)` -/
def P6659219593744469378.Spec : Prop :=
  ∀ n, P6659219593744469378.a n = A208087 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P6659219593744469378.correct : P6659219593744469378.Spec := by
  intro n
  simp only [A208087, Nat.add_sub_cancel, A208087.P6659219593744469378.a, A208087.P2685593886238899813.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A208087

/-! ## A208087.P2851499964316743973

`A208089(n+1)/3`
-/

namespace A208087.P2851499964316743973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208089 (n + 1) : ℚ) / 3

end

end A208087.P2851499964316743973

namespace A208087

/-- `A208089(n+1)/3` -/
def P2851499964316743973.Spec : Prop :=
  ∀ n, P2851499964316743973.a n = (A208087 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2851499964316743973.correct : P2851499964316743973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208087] [A208087.P2851499964316743973.a, A208087.P2685593886238899813.a] [A208086, A208086.P7690875717955733551.a, A208089, A208089.P17751822590608355561.a]

end A208087

/-! ## A208087.P13701790893194625702

`3*A208085(A167614(n+1))`
-/

namespace A208087.P13701790893194625702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A208085 (A167614 (n + 1)).toNat

end

end A208087.P13701790893194625702

namespace A208087

/-- `3*A208085(A167614(n+1))` -/
def P13701790893194625702.Spec : Prop :=
  ∀ n, P13701790893194625702.a n = A208087 (n + 1)

end A208087

/-! ## A208087.P9543559637902740458

`A208085(A167614(n+3)+2)`
-/

namespace A208087.P9543559637902740458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208085 (A167614 (n + 3) + 2).toNat

end

end A208087.P9543559637902740458

namespace A208087

/-- `A208085(A167614(n+3)+2)` -/
def P9543559637902740458.Spec : Prop :=
  ∀ n, P9543559637902740458.a n = A208087 (n + 1)

end A208087

/-!
# A208088: Number of 7 X (n+1) 0..1 arrays with every 2 X 2 subblock having the same number of equal edges as its horizontal neighbors and a different number from its vertical neighbors, and new values 0..1 introduced in row major order.

The programs for A208088, the canonical program `A208088.P14835388502918214837` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208088 has offset 1).

The definition of A208088 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 469 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208088.P319155060456123032

`ogf((108+72x)/(1-x-x^2))`
-/

namespace A208088.P319155060456123032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [108, 72] [1, -1, -1] n

end

end A208088.P319155060456123032

namespace A208088

/-- `ogf((108+72x)/(1-x-x^2))` -/
def P319155060456123032.Spec : Prop :=
  ∀ n, P319155060456123032.a n = A208088 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P319155060456123032.correct : P319155060456123032.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A208088, Nat.add_sub_cancel, A208088.P319155060456123032.a, A208088.P14835388502918214837.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A208088

/-! ## A208088.P14835388502918214837

`a(n-1)+a(n-2)` with `a(0)=108, a(1)=180`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A208088

/-- `a(n-1)+a(n-2)` -/
def P14835388502918214837.Spec : Prop :=
  ∀ n, (P14835388502918214837.a n : ℤ) = A208088 (n + 1)

theorem P14835388502918214837.correct : P14835388502918214837.Spec := by
  intro n
  simp only [A208088, Nat.add_sub_cancel]

end A208088

/-! ## A208088.P18302265094657880589

`6*abs(2*Δ[floor(ϕ*a(n-1))])` with `a(0)=-14`
-/

namespace A208088.P18302265094657880589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-14] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * |2 * (f1 (n + 1) - f1 n)|

end

end A208088.P18302265094657880589

namespace A208088

/-- `6*abs(2*Δ[floor(ϕ*a(n-1))])` -/
def P18302265094657880589.Spec : Prop :=
  ∀ n, P18302265094657880589.a n = A208088 (n + 1)

end A208088

/-! ## A208088.P2655373004214580970

`-(6*2*Δ[floor(ϕ*a(n-1))])` with `a(0)=-14`
-/

namespace A208088.P2655373004214580970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-14] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(6 * (2 * (f1 (n + 1) - f1 n)))

end

end A208088.P2655373004214580970

namespace A208088

/-- `-(6*2*Δ[floor(ϕ*a(n-1))])` -/
def P2655373004214580970.Spec : Prop :=
  ∀ n, P2655373004214580970.a n = A208088 (n + 1)

end A208088

/-! ## A208088.P858183025340015921

`36*A020701(n)`
-/

namespace A208088.P858183025340015921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * A020701 n

end

end A208088.P858183025340015921

namespace A208088

/-- `36*A020701(n)` -/
def P858183025340015921.Spec : Prop :=
  ∀ n, P858183025340015921.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P858183025340015921.correct : P858183025340015921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P858183025340015921.a, A208088.P14835388502918214837.a] [A020701, A020701.P3023773977330208485.a]

end A208088

/-! ## A208088.P14972467815434722473

`36*Δ[A020712(n)]`
-/

namespace A208088.P14972467815434722473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * (f1 (n + 1) - f1 n)

end

end A208088.P14972467815434722473

namespace A208088

/-- `36*Δ[A020712(n)]` -/
def P14972467815434722473.Spec : Prop :=
  ∀ n, P14972467815434722473.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14972467815434722473.correct : P14972467815434722473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P14972467815434722473.f1, A208088.P14972467815434722473.a, A208088.P14835388502918214837.a] [A020712, A020712.P17792486667251270204.a]

end A208088

/-! ## A208088.P18108139563467505440

`36*Δ[A020717(n)]`
-/

namespace A208088.P18108139563467505440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * (f1 (n + 1) - f1 n)

end

end A208088.P18108139563467505440

namespace A208088

/-- `36*Δ[A020717(n)]` -/
def P18108139563467505440.Spec : Prop :=
  ∀ n, P18108139563467505440.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18108139563467505440.correct : P18108139563467505440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P18108139563467505440.f1, A208088.P18108139563467505440.a, A208088.P14835388502918214837.a] [A020717, A020717.P17284353324538551803.a, A020706, A020706.P17542088062975438782.a, A000045, A000045.P11838749114346432762.a]

end A208088

/-! ## A208088.P14695077908496520486

`36*Δ[A020732(n)]`
-/

namespace A208088.P14695077908496520486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020732 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * (f1 (n + 1) - f1 n)

end

end A208088.P14695077908496520486

namespace A208088

/-- `36*Δ[A020732(n)]` -/
def P14695077908496520486.Spec : Prop :=
  ∀ n, P14695077908496520486.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14695077908496520486.correct : P14695077908496520486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P14695077908496520486.f1, A208088.P14695077908496520486.a, A208088.P14835388502918214837.a] [A020732, A020732.P12035922063334694078.a]

end A208088

/-! ## A208088.P16106135435505313262

`36*Δ[A020743(n)]`
-/

namespace A208088.P16106135435505313262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020743 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * (f1 (n + 1) - f1 n)

end

end A208088.P16106135435505313262

namespace A208088

/-- `36*Δ[A020743(n)]` -/
def P16106135435505313262.Spec : Prop :=
  ∀ n, P16106135435505313262.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16106135435505313262.correct : P16106135435505313262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P16106135435505313262.f1, A208088.P16106135435505313262.a, A208088.P14835388502918214837.a] [A020743, A020743.P12649817717778317435.a, A018910, A018910.P6801859677616987351.a]

end A208088

/-! ## A208088.P18021397346772340699

`6*A330010(n+3)`
-/

namespace A208088.P18021397346772340699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A330010 (n + 3)

end

end A208088.P18021397346772340699

namespace A208088

/-- `6*A330010(n+3)` -/
def P18021397346772340699.Spec : Prop :=
  ∀ n, P18021397346772340699.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18021397346772340699.correct : P18021397346772340699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P18021397346772340699.a, A208088.P14835388502918214837.a] [A330010, A330010.P3407223877072817178.a]

end A208088

/-! ## A208088.P16515017583701308999

`6*A022089(n+4)`
-/

namespace A208088.P16515017583701308999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A022089 (n + 4)

end

end A208088.P16515017583701308999

namespace A208088

/-- `6*A022089(n+4)` -/
def P16515017583701308999.Spec : Prop :=
  ∀ n, P16515017583701308999.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16515017583701308999.correct : P16515017583701308999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P16515017583701308999.a, A208088.P14835388502918214837.a] [A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A208088

/-! ## A208088.P5329087550008865435

`9*A022087(n+4)`
-/

namespace A208088.P5329087550008865435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A022087 (n + 4)

end

end A208088.P5329087550008865435

namespace A208088

/-- `9*A022087(n+4)` -/
def P5329087550008865435.Spec : Prop :=
  ∀ n, P5329087550008865435.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5329087550008865435.correct : P5329087550008865435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P5329087550008865435.a, A208088.P14835388502918214837.a] [A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A208088

/-! ## A208088.P3671342436939702774

`12*A022086(n+4)`
-/

namespace A208088.P3671342436939702774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A022086 (n + 4)

end

end A208088.P3671342436939702774

namespace A208088

/-- `12*A022086(n+4)` -/
def P3671342436939702774.Spec : Prop :=
  ∀ n, P3671342436939702774.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3671342436939702774.correct : P3671342436939702774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P3671342436939702774.a, A208088.P14835388502918214837.a] [A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A208088

/-! ## A208088.P5168903736492569123

`18*A090991(n+1)`
-/

namespace A208088.P5168903736492569123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A090991 (n + 1)

end

end A208088.P5168903736492569123

namespace A208088

/-- `18*A090991(n+1)` -/
def P5168903736492569123.Spec : Prop :=
  ∀ n, P5168903736492569123.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5168903736492569123.correct : P5168903736492569123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P5168903736492569123.a, A208088.P14835388502918214837.a] [A090991, A090991.P7596988342963813071.a]

end A208088

/-! ## A208088.P4028050112341555053

`18*A078642(n+2)`
-/

namespace A208088.P4028050112341555053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A078642 (n + 2)

end

end A208088.P4028050112341555053

namespace A208088

/-- `18*A078642(n+2)` -/
def P4028050112341555053.Spec : Prop :=
  ∀ n, P4028050112341555053.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4028050112341555053.correct : P4028050112341555053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P4028050112341555053.a, A208088.P14835388502918214837.a] [A078642, A078642.P10542729900721948604.a]

end A208088

/-! ## A208088.P16043557074469313538

`36*A020695(n+1)`
-/

namespace A208088.P16043557074469313538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * A020695 (n + 1)

end

end A208088.P16043557074469313538

namespace A208088

/-- `36*A020695(n+1)` -/
def P16043557074469313538.Spec : Prop :=
  ∀ n, P16043557074469313538.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16043557074469313538.correct : P16043557074469313538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P16043557074469313538.a, A208088.P14835388502918214837.a] [A020695, A020695.P5292720263086745780.a]

end A208088

/-! ## A208088.P10227924749989393975

`36*A071679(n+2)`
-/

namespace A208088.P10227924749989393975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * A071679 (n + 2)

end

end A208088.P10227924749989393975

namespace A208088

/-- `36*A071679(n+2)` -/
def P10227924749989393975.Spec : Prop :=
  ∀ n, P10227924749989393975.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10227924749989393975.correct : P10227924749989393975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P10227924749989393975.a, A208088.P14835388502918214837.a] [A071679, A071679.P9681515211929280395.a]

end A208088

/-! ## A208088.P7292588899157000581

`36*A000045(n+4)`
-/

namespace A208088.P7292588899157000581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * A000045 (n + 4)

end

end A208088.P7292588899157000581

namespace A208088

/-- `36*A000045(n+4)` -/
def P7292588899157000581.Spec : Prop :=
  ∀ n, P7292588899157000581.a n = A208088 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7292588899157000581.correct : P7292588899157000581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208088] [A208088.P7292588899157000581.a, A208088.P14835388502918214837.a] [A000045, A000045.P11838749114346432762.a]

end A208088

/-! ## A208088.P11053121397952819664

`A000032(n+1)+A280932(n+9)+A101156(n+5)`
-/

namespace A208088.P11053121397952819664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + (A280932 (n + 9) + A101156 (n + 5))

end

end A208088.P11053121397952819664

namespace A208088

/-- `A000032(n+1)+A280932(n+9)+A101156(n+5)` -/
def P11053121397952819664.Spec : Prop :=
  ∀ n, P11053121397952819664.a n = A208088 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11053121397952819664.correct : P11053121397952819664.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A208088] [A208088.P11053121397952819664.a, A208088.P14835388502918214837.a] [A000032, A000032.P8352177345629330861.a, A101156, A101156.P10211239756045113296.a, A280932, A280932.P4604504659539753216.a, A000045, A000045.P11838749114346432762.a]

end A208088

/-! ## A208088.P17111365928543659189

`A280931(n+8)+A280932(n+8)-A022122(n+1)`
-/

namespace A208088.P17111365928543659189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280931 (n + 8) + (A280932 (n + 8) - A022122 (n + 1))

end

end A208088.P17111365928543659189

namespace A208088

/-- `A280931(n+8)+A280932(n+8)-A022122(n+1)` -/
def P17111365928543659189.Spec : Prop :=
  ∀ n, P17111365928543659189.a n = A208088 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17111365928543659189.correct : P17111365928543659189.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A208088] [A208088.P17111365928543659189.a, A208088.P14835388502918214837.a] [A022122, A022122.P15218543973315576389.a, A280931, A280931.P11363145244930250231.a, A280932, A280932.P4604504659539753216.a, A000045, A000045.P11838749114346432762.a]

end A208088

/-!
# A208089: Number of 8 X (n+1) 0..1 arrays with every 2 X 2 subblock having the same number of equal edges as its horizontal neighbors and a different number from its vertical neighbors, and new values 0..1 introduced in row major order.

The programs for A208089, the canonical program `A208089.P17751822590608355561` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A208089 has offset 1).

The definition of A208089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 234 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A208089.P18204178068359723067

`ogf((216-144x-306x^2+126x^3)/(1-3x+3x^3-x^4))`
-/

namespace A208089.P18204178068359723067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [216, -144, -306, 126] [1, -3, 0, 3, -1] n

end

end A208089.P18204178068359723067

namespace A208089

/-- `ogf((216-144x-306x^2+126x^3)/(1-3x+3x^3-x^4))` -/
def P18204178068359723067.Spec : Prop :=
  ∀ n, P18204178068359723067.a n = A208089 (n + 1)

end A208089

/-! ## A208089.P17751822590608355561

`3*A208087(1+n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A208089

/-- `3*A208087(1+n)` -/
def P17751822590608355561.Spec : Prop :=
  ∀ n, P17751822590608355561.a n = A208089 (n + 1)

theorem P17751822590608355561.correct : P17751822590608355561.Spec := by
  intro n
  simp only [A208089, Nat.add_sub_cancel]

end A208089

/-! ## A208089.P2736327963035208454

`9*A208086(n+1)`
-/

namespace A208089.P2736327963035208454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A208086 (n + 1)

end

end A208089.P2736327963035208454

namespace A208089

/-- `9*A208086(n+1)` -/
def P2736327963035208454.Spec : Prop :=
  ∀ n, P2736327963035208454.a n = A208089 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2736327963035208454.correct : P2736327963035208454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A208089] [A208089.P2736327963035208454.a, A208089.P17751822590608355561.a] [A208086, A208086.P7690875717955733551.a, A208087, A208087.P2685593886238899813.a]

end A208089

/-! ## A208089.P3111653267910627158

`18*(A020695(n+1)²+3)`
-/

namespace A208089.P3111653267910627158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * (A020695 (n + 1) ^ 2 + 3)

end

end A208089.P3111653267910627158

namespace A208089

/-- `18*(A020695(n+1)²+3)` -/
def P3111653267910627158.Spec : Prop :=
  ∀ n, P3111653267910627158.a n = A208089 (n + 1)

end A208089

/-! ## A208089.P8400620617782424749

`(A152163(n+6)²+3)*18`
-/

namespace A208089.P8400620617782424749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152163 (n + 6) ^ 2 + 3) * 18

end

end A208089.P8400620617782424749

namespace A208089

/-- `(A152163(n+6)²+3)*18` -/
def P8400620617782424749.Spec : Prop :=
  ∀ n, P8400620617782424749.a n = A208089 (n + 1)

end A208089

/-! ## A208089.P14190607266703872763

`A208087(n+1)+A208087(n+1)+A208087(n+1)`
-/

namespace A208089.P14190607266703872763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208087 (n + 1) + A208087 (n + 1) + A208087 (n + 1)

end

end A208089.P14190607266703872763

namespace A208089

/-- `A208087(n+1)+A208087(n+1)+A208087(n+1)` -/
def P14190607266703872763.Spec : Prop :=
  ∀ n, P14190607266703872763.a n = A208089 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14190607266703872763.correct : P14190607266703872763.Spec := by
  intro n
  simp only [A208089, Nat.add_sub_cancel, A208089.P14190607266703872763.a, A208089.P17751822590608355561.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A208089

/-! ## A208089.P7507617179540206831

`A208087(n+1)²/A208086(n+1)`
-/

namespace A208089.P7507617179540206831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208087 (n + 1) ^ 2 : ℚ) / (A208086 (n + 1) : ℚ)

end

end A208089.P7507617179540206831

namespace A208089

/-- `A208087(n+1)²/A208086(n+1)` -/
def P7507617179540206831.Spec : Prop :=
  ∀ n, P7507617179540206831.a n = (A208089 (n + 1) : ℚ)

end A208089

/-! ## A208089.P9228829612027592666

`9*A208085(A167614(n+1))`
-/

namespace A208089.P9228829612027592666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A208085 (A167614 (n + 1)).toNat

end

end A208089.P9228829612027592666

namespace A208089

/-- `9*A208085(A167614(n+1))` -/
def P9228829612027592666.Spec : Prop :=
  ∀ n, P9228829612027592666.a n = A208089 (n + 1)

end A208089

/-! ## A208089.P12560503032463062902

`3*A208085(∑[n+4]+11)`
-/

namespace A208089.P12560503032463062902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A208085 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A208089.P12560503032463062902

namespace A208089

/-- `3*A208085(∑[n+4]+11)` -/
def P12560503032463062902.Spec : Prop :=
  ∀ n, P12560503032463062902.a n = A208089 (n + 1)

end A208089

/-!
# A208091: Smallest number m such that exactly n primes of the form 2^m - 2^k - 1 exist, 1 <= k < m.

The programs for A208091, there is no canonical definition to state claims against.
-/

/-! ## A208091.P3069037771224966876

`fo[A208083(n+1)]+1`
-/

namespace A208091.P3069037771224966876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208083 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A208091.P3069037771224966876

/-!
# A208092: Generalized Fibonacci numbers A_{n,6}.

The programs for A208092, there is no canonical definition to state claims against.
-/

/-! ## A208092.P17545751101586100313

`C(A006208(n+1), A141285(A134829(n)))`
-/

namespace A208092.P17545751101586100313
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006208 (n + 1)).toNat (A141285 (A134829 n).toNat).toNat

end

end A208092.P17545751101586100313

/-! ## A208092.P1878326021751433892

`C(A130628(n+1), A271778(A000079(n)))`
-/

namespace A208092.P1878326021751433892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A130628 (n + 1)).toNat (A271778 (A000079 n).toNat).toNat

end

end A208092.P1878326021751433892

/-! ## A208092.P4797899088924026286

`A130628(n+1)-A188436(A316469(n+1))`
-/

namespace A208092.P4797899088924026286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130628 (n + 1) - A188436 (A316469 (n + 1)).toNat

end

end A208092.P4797899088924026286

/-! ## A208092.P14907089684901816093

`A006209(n+1)%A308128(A130628(n+1))`
-/

namespace A208092.P14907089684901816093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006209 (n + 1)) (A308128 (A130628 (n + 1)).toNat)

end

end A208092.P14907089684901816093

/-!
# A208093: Number of nX3 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208093, there is no canonical definition to state claims against.
-/

/-! ## A208093.P320324530188732681

`A208096(∑[n+3]+1)`
-/

namespace A208093.P320324530188732681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208096 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A208093.P320324530188732681

/-!
# A208094: Number of n X 4 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208094, there is no canonical definition to state claims against.
-/

/-! ## A208094.P5889920968498507193

`A208096(∑[n+3]-char[57*n])`
-/

namespace A208094.P5889920968498507193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  57 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208096 (∑ j ∈ Finset.range (n + 1), f1 j - (if ∃ j, f2 j = n then 1 else 0))

end

end A208094.P5889920968498507193

/-!
# A208095: Number of n X 5 nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208095, there is no canonical definition to state claims against.
-/

/-! ## A208095.P1291086522140334856

`A208096(lt[A010054(n), A010054(n+4)])`
-/

namespace A208095.P1291086522140334856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208096 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A208095.P1291086522140334856

/-!
# A208097: Number of 2 X n nonnegative integer arrays with new values 0 upwards introduced in row major order and no element equal to any horizontal, diagonal or antidiagonal neighbor (colorings ignoring permutations of colors).

The programs for A208097, there is no canonical definition to state claims against.
-/

/-! ## A208097.P13084956226279159853

`A208096(∑[n+1]+2)`
-/

namespace A208097.P13084956226279159853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208096 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A208097.P13084956226279159853

/-! ## A208097.P11123854756600705324

`record[gcd(A122203(n), A208096(n+3))]`
-/

namespace A208097.P11123854756600705324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122203 n) (A208096 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A208097.P11123854756600705324

