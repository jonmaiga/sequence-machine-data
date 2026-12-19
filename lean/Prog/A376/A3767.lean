import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C043
import Seq.B000.C044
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A376700: The values of i in primes of the form 2^i*3^j - 1 (A005105) in the order of their appearance.

The programs for A376700, there is no canonical definition to state claims against.
-/

/-! ## A376700.P642535570796207746

`A007814(A005105(n+1)+1)`
-/

namespace A376700.P642535570796207746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A005105 (n + 1) + 1).toNat

end

end A376700.P642535570796207746

/-! ## A376700.P12780473570339403482

`val(A005105(n+1)+1, 2)`
-/

namespace A376700.P12780473570339403482
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A005105 (n + 1) + 1).toNat 2

end

end A376700.P12780473570339403482

/-! ## A376700.P9932960260010392176

`A022328(A376699(n+1))`
-/

namespace A376700.P9932960260010392176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022328 (A376699 (n + 1)).toNat

end

end A376700.P9932960260010392176

/-! ## A376700.P16902438866861283596

`A336937(A005105(n+1))`
-/

namespace A376700.P16902438866861283596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336937 (A005105 (n + 1)).toNat

end

end A376700.P16902438866861283596

/-! ## A376700.P10487548293951189353

`A257991(A005105(n+1)+1)`
-/

namespace A376700.P10487548293951189353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (A005105 (n + 1) + 1).toNat

end

end A376700.P10487548293951189353

/-!
# A376701: The values of j in primes of the form 2^i*3^j - 1 (A005105) in the order of their appearance.

The programs for A376701, there is no canonical definition to state claims against.
-/

/-! ## A376701.P9748635031121970183

`A007949(A005105(n+1)+1)`
-/

namespace A376701.P9748635031121970183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A005105 (n + 1) + 1).toNat

end

end A376701.P9748635031121970183

/-! ## A376701.P7074617297757483657

`val(A005105(n+1)+1, 3)`
-/

namespace A376701.P7074617297757483657
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A005105 (n + 1) + 1).toNat 3

end

end A376701.P7074617297757483657

/-! ## A376701.P14111521470071936010

`A022329(A376699(n+1))`
-/

namespace A376701.P14111521470071936010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022329 (A376699 (n + 1)).toNat

end

end A376701.P14111521470071936010

/-! ## A376701.P291376060683532877

`A331410(lcm(2, A005105(n+1)+1)/2)`
-/

namespace A376701.P291376060683532877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331410 (SequenceMachineLib.roundAway ((Int.lcm 2 (A005105 (n + 1) + 1) : ℚ) / 2)).toNat

end

end A376701.P291376060683532877

/-! ## A376701.P18085428406576183464

`A336928(A005105(n+1))`
-/

namespace A376701.P18085428406576183464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336928 (A005105 (n + 1)).toNat

end

end A376701.P18085428406576183464

/-!
# A376703: 3-brilliant numbers: numbers which are the product of three primes having the same number of decimal digits.

The programs for A376703, there is no canonical definition to state claims against.
-/

/-! ## A376703.P17969951834485643703

`∩[A014612(n+1), A162421(n+1)]`
-/

namespace A376703.P17969951834485643703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376703.P17969951834485643703

/-! ## A376703.P4872430433184170617

`∩[A014612(n+1), A199009(n+1)]`
-/

namespace A376703.P4872430433184170617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376703.P4872430433184170617

/-! ## A376703.P7532829888257516180

`∩[A298207(n+1), A199009(n+1)]`
-/

namespace A376703.P7532829888257516180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376703.P7532829888257516180

/-! ## A376703.P1910243607173363544

`filter[A162421(n+1), A101605(#)]`
-/

namespace A376703.P1910243607173363544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101605 (f1 j).toNat = 1) n)

end

end A376703.P1910243607173363544

/-! ## A376703.P3676353964684311311

`filter[A199009(n+1), A101605(#)]`
-/

namespace A376703.P3676353964684311311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101605 (f1 j).toNat = 1) n)

end

end A376703.P3676353964684311311

/-!
# A376704: 4-brilliant numbers: numbers which are the product of four primes having the same number of decimal digits.

The programs for A376704, there is no canonical definition to state claims against.
-/

/-! ## A376704.P13699479526834770128

`filter[A162421(n+1), A101637(#)]`
-/

namespace A376704.P13699479526834770128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A376704.P13699479526834770128

/-! ## A376704.P8596102115940193630

`filter[A199009(n+1), A101637(#)]`
-/

namespace A376704.P8596102115940193630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A376704.P8596102115940193630

/-! ## A376704.P13794335500015922173

`∩[A014613(n+1), A162421(n+1)]`
-/

namespace A376704.P13794335500015922173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376704.P13794335500015922173

/-! ## A376704.P16070386243397895234

`∩[A014613(n+1), A199009(n+1)]`
-/

namespace A376704.P16070386243397895234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199009 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376704.P16070386243397895234

/-! ## A376704.P11073977642708317481

`∩[A046370(n+1), A162421(n+1)]`
-/

namespace A376704.P11073977642708317481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046370 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162421 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376704.P11073977642708317481

/-!
# A376707: G.f.: Sum_{k>=0} x^(k*(k+1)/2) * Product_{j=1..k} 1/(1 - x^j)^3.

The programs for A376707, there is no canonical definition to state claims against.
-/

/-! ## A376707.P8099941436042854552

`A003056(A051424(n)*A280541(n))`
-/

namespace A376707.P8099941436042854552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A051424 n * A280541 n).toNat

end

end A376707.P8099941436042854552

/-! ## A376707.P322336071250807740

`A118199(2*n+3)+A083893(A266695(n))`
-/

namespace A376707.P322336071250807740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118199 (2 * n + 3) + A083893 (A266695 n).toNat

end

end A376707.P322336071250807740

/-!
# A376708: G.f.: Sum_{k>=0} x^(k*(k+1)) * Product_{j=1..k} 1/(1 - x^j)^3.

The programs for A376708, there is no canonical definition to state claims against.
-/

/-! ## A376708.P1245931825064223640

`A112318(A065475(a(n-1)+2*a(n-2)+2))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A376708.P1245931825064223640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A112318 (A065475 (a (n - 1) + 2 * a (n - 2) + 2).toNat).toNat

end

end A376708.P1245931825064223640

/-! ## A376708.P18403147475702391663

`A107742(n)-A341591(A027914(n))`
-/

namespace A376708.P18403147475702391663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107742 n - A341591 (A027914 n).toNat

end

end A376708.P18403147475702391663

/-! ## A376708.P16890921128887464751

`A096569(n+1)+A034968(A002740(n))`
-/

namespace A376708.P16890921128887464751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096569 (n + 1) + A034968 (A002740 n).toNat

end

end A376708.P16890921128887464751

/-! ## A376708.P12895875848113999133

`A056556(A002838(n+2)-A250120(n))`
-/

namespace A376708.P12895875848113999133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A002838 (n + 2) - A250120 n).toNat

end

end A376708.P12895875848113999133

/-! ## A376708.P15524188362031407733

`A035382(3*n)-A299203(A134810(n+1))`
-/

namespace A376708.P15524188362031407733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035382 (3 * n) - A299203 (A134810 (n + 1)).toNat

end

end A376708.P15524188362031407733

/-!
# A376709: G.f.: Sum_{k>=0} x^(k^2) * Product_{j=1..k} 1/(1 - x^j)^3.

The programs for A376709, there is no canonical definition to state claims against.
-/

/-! ## A376709.P12011243621099750961

`A325343(n+1)+A118759(A067659(3*n))`
-/

namespace A376709.P12011243621099750961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325343 (n + 1) + A118759 (A067659 (3 * n)).toNat

end

end A376709.P12011243621099750961

/-! ## A376709.P43155535318375728

`A240467(A002571(n+1))+A237757(3*n+4)`
-/

namespace A376709.P43155535318375728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240467 (A002571 (n + 1)).toNat + A237757 (3 * n + 4)

end

end A376709.P43155535318375728

/-! ## A376709.P15362248410537279487

`A336835(A144932(n+1))+A237757(3*n+4)`
-/

namespace A376709.P15362248410537279487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336835 (A144932 (n + 1)).toNat + A237757 (3 * n + 4)

end

end A376709.P15362248410537279487

/-! ## A376709.P2418379965104122118

`A354140(A274174(n))`
-/

namespace A376709.P2418379965104122118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354140 (A274174 n).toNat

end

end A376709.P2418379965104122118

/-!
# A376711: G.f.: Sum_{k>=0} x^(k*(k+1)) * Product_{j=1..k} 1/(1 - x^j)^4.

The programs for A376711, there is no canonical definition to state claims against.
-/

/-! ## A376711.P5472412845326223044

`A015754(3*n+1)-A080342(A026534(n+1))`
-/

namespace A376711.P5472412845326223044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015754 (3 * n + 1) - A080342 (A026534 (n + 1)).toNat

end

end A376711.P5472412845326223044

/-!
# A376712: G.f.: Sum_{k>=0} x^(k^2) * Product_{j=1..k} 1/(1 - x^j)^4.

The programs for A376712, there is no canonical definition to state claims against.
-/

/-! ## A376712.P9958099393153019476

`A238866(2*n)-A285972(A000984(n))`
-/

namespace A376712.P9958099393153019476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238866 (2 * n) - A285972 (A000984 n).toNat

end

end A376712.P9958099393153019476

/-! ## A376712.P18021510269194742193

`A391623(A000292(n)^A233544(n+1))`
-/

namespace A376712.P18021510269194742193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391623 (SequenceMachineLib.roundAway ((A000292 n : ℚ) ^ (A233544 (n + 1) : ℤ))).toNat

end

end A376712.P18021510269194742193

/-! ## A376712.P17595310261896104590

`A238866(2*n)-A326987(A046481(n+1))`
-/

namespace A376712.P17595310261896104590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238866 (2 * n) - A326987 (A046481 (n + 1)).toNat

end

end A376712.P17595310261896104590

/-! ## A376712.P1736879446241653960

`A238866(2*n)-A060576(A378259(n+1))`
-/

namespace A376712.P1736879446241653960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238866 (2 * n) - A060576 (A378259 (n + 1)).toNat

end

end A376712.P1736879446241653960

/-!
# A376713: a(n) is the minimum number with exactly n triples (u,m,v) of divisors such that u < v and m^2 is the harmonic mean of u^2 and v^2.

The programs for A376713, there is no canonical definition to state claims against.
-/

/-! ## A376713.P10354272927638344697

`5*A008589(A005179(n+1))`
-/

namespace A376713.P10354272927638344697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A008589 (A005179 (n + 1)).toNat

end

end A376713.P10354272927638344697

/-! ## A376713.P12646396981841987977

`A000027(35*A005179(n+1))`
-/

namespace A376713.P12646396981841987977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (35 * A005179 (n + 1)).toNat

end

end A376713.P12646396981841987977

/-! ## A376713.P15737840380465920688

`A008589(5*A005179(n+1))`
-/

namespace A376713.P15737840380465920688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 (5 * A005179 (n + 1)).toNat

end

end A376713.P15737840380465920688

/-! ## A376713.P13805337700629717790

`A119416(5*A005179(n+1))`
-/

namespace A376713.P13805337700629717790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119416 (5 * A005179 (n + 1)).toNat

end

end A376713.P13805337700629717790

/-! ## A376713.P2967307775396205204

`A008587(7*A005179(n+1))`
-/

namespace A376713.P2967307775396205204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008587 (7 * A005179 (n + 1)).toNat

end

end A376713.P2967307775396205204

/-!
# A376714: Sum of squares of the decimal digits of the n-th prime.

The programs for A376714, the canonical program `A376714.P15979935111988966873` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376714 has offset 1).

The definition of A376714 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A376714.P15979935111988966873

`A003132(A000040(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376714

/-- `A003132(A000040(n+1))` -/
def P15979935111988966873.Spec : Prop :=
  ∀ n, P15979935111988966873.a n = A376714 (n + 1)

theorem P15979935111988966873.correct : P15979935111988966873.Spec := by
  intro n
  simp only [A376714, Nat.add_sub_cancel]

end A376714

/-! ## A376714.P3212986102327006482

`∑{digits}[Δ[A007504(n)], #²]`
-/

namespace A376714.P3212986102327006482
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P3212986102327006482

namespace A376714

/-- `∑{digits}[Δ[A007504(n)], #²]` -/
def P3212986102327006482.Spec : Prop :=
  ∀ n, (P3212986102327006482.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P15496714813113012132

`∑{digits}[Δ[A008348(n)], #²]`
-/

namespace A376714.P15496714813113012132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P15496714813113012132

namespace A376714

/-- `∑{digits}[Δ[A008348(n)], #²]` -/
def P15496714813113012132.Spec : Prop :=
  ∀ n, (P15496714813113012132.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P5449608131924910359

`∑{digits}[Δ[A022837(n)], #²]`
-/

namespace A376714.P5449608131924910359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P5449608131924910359

namespace A376714

/-- `∑{digits}[Δ[A022837(n)], #²]` -/
def P5449608131924910359.Spec : Prop :=
  ∀ n, (P5449608131924910359.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P15811182325134805624

`∑{digits}[Δ[A117128(n)], #²]`
-/

namespace A376714.P15811182325134805624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117128 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P15811182325134805624

namespace A376714

/-- `∑{digits}[Δ[A117128(n)], #²]` -/
def P15811182325134805624.Spec : Prop :=
  ∀ n, (P15811182325134805624.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P8015408339016602157

`∑{digits}[p?[A259153(n)], #²]`
-/

namespace A376714.P8015408339016602157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P8015408339016602157

namespace A376714

/-- `∑{digits}[p?[A259153(n)], #²]` -/
def P8015408339016602157.Spec : Prop :=
  ∀ n, (P8015408339016602157.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P16948486110789097144

`∑{digits}[A004087(n+1), #²]`
-/

namespace A376714.P16948486110789097144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004087 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P16948486110789097144

namespace A376714

/-- `∑{digits}[A004087(n+1), #²]` -/
def P16948486110789097144.Spec : Prop :=
  ∀ n, (P16948486110789097144.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P2296285320832857070

`∑{digits}[A028905(n+1), #²]`
-/

namespace A376714.P2296285320832857070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028905 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P2296285320832857070

namespace A376714

/-- `∑{digits}[A028905(n+1), #²]` -/
def P2296285320832857070.Spec : Prop :=
  ∀ n, (P2296285320832857070.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P16792555110665766397

`∑{digits}[A028906(n+1), #²]`
-/

namespace A376714.P16792555110665766397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028906 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P16792555110665766397

namespace A376714

/-- `∑{digits}[A028906(n+1), #²]` -/
def P16792555110665766397.Spec : Prop :=
  ∀ n, (P16792555110665766397.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P6661846384390930879

`∑{digits}[A142342(n+1), #²]`
-/

namespace A376714.P6661846384390930879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142342 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P6661846384390930879

namespace A376714

/-- `∑{digits}[A142342(n+1), #²]` -/
def P6661846384390930879.Spec : Prop :=
  ∀ n, (P6661846384390930879.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P2383341956577837630

`∑{digits}[A273960(n+1), #²]`
-/

namespace A376714.P2383341956577837630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P2383341956577837630

namespace A376714

/-- `∑{digits}[A273960(n+1), #²]` -/
def P2383341956577837630.Spec : Prop :=
  ∀ n, (P2383341956577837630.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P15022025431922702796

`∑{digits}[sqrt(A001248(n+1)), #²]`
-/

namespace A376714.P15022025431922702796
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (SequenceMachineLib.roundAway (f1 n)).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P15022025431922702796

namespace A376714

/-- `∑{digits}[sqrt(A001248(n+1)), #²]` -/
def P15022025431922702796.Spec : Prop :=
  ∀ n, (P15022025431922702796.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P3076690492776215388

`∑{digits}[∑[A054541(n+1)], #²]`
-/

namespace A376714.P3076690492776215388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P3076690492776215388

namespace A376714

/-- `∑{digits}[∑[A054541(n+1)], #²]` -/
def P3076690492776215388.Spec : Prop :=
  ∀ n, (P3076690492776215388.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P15650714558434767021

`∑{digits}[A008578(n+2), #²]`
-/

namespace A376714.P15650714558434767021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P15650714558434767021

namespace A376714

/-- `∑{digits}[A008578(n+2), #²]` -/
def P15650714558434767021.Spec : Prop :=
  ∀ n, (P15650714558434767021.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P18370608515183532873

`∑{digits}[A182986(n+2), #²]`
-/

namespace A376714.P18370608515183532873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P18370608515183532873

namespace A376714

/-- `∑{digits}[A182986(n+2), #²]` -/
def P18370608515183532873.Spec : Prop :=
  ∀ n, (P18370608515183532873.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P17068483592201643239

`∑{digits}[A067747(2*n+1), #²]`
-/

namespace A376714.P17068483592201643239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P17068483592201643239

namespace A376714

/-- `∑{digits}[A067747(2*n+1), #²]` -/
def P17068483592201643239.Spec : Prop :=
  ∀ n, (P17068483592201643239.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P8877175464981919726

`∑{digits}[A129767(2*n+1), #²]`
-/

namespace A376714.P8877175464981919726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P8877175464981919726

namespace A376714

/-- `∑{digits}[A129767(2*n+1), #²]` -/
def P8877175464981919726.Spec : Prop :=
  ∀ n, (P8877175464981919726.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P13486299776078863518

`∑{digits}[record[A162753(n)], #²]`
-/

namespace A376714.P13486299776078863518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P13486299776078863518

namespace A376714

/-- `∑{digits}[record[A162753(n)], #²]` -/
def P13486299776078863518.Spec : Prop :=
  ∀ n, (P13486299776078863518.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P10605403814860699403

`∑{digits}[record[A075643(n+1)], #²]`
-/

namespace A376714.P10605403814860699403
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075643 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P10605403814860699403

namespace A376714

/-- `∑{digits}[record[A075643(n+1)], #²]` -/
def P10605403814860699403.Spec : Prop :=
  ∀ n, (P10605403814860699403.a n : ℤ) = A376714 (n + 1)

end A376714

/-! ## A376714.P16324262323446542592

`∑{digits}[p?[A003277(n+1)], #²]`
-/

namespace A376714.P16324262323446542592
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A376714.P16324262323446542592

namespace A376714

/-- `∑{digits}[p?[A003277(n+1)], #²]` -/
def P16324262323446542592.Spec : Prop :=
  ∀ n, (P16324262323446542592.a n : ℤ) = A376714 (n + 1)

end A376714

/-!
# A376715: Composite numbers in A265640.

The programs for A376715, the canonical program `A376715.P13326971557905108235` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376715 has offset 1).

The definition of A376715 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5018 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376715.P2951579786576545009

`∪[A166402(n+1), A228056(n+1)]`
-/

namespace A376715.P2951579786576545009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P2951579786576545009

namespace A376715

/-- `∪[A166402(n+1), A228056(n+1)]` -/
def P2951579786576545009.Spec : Prop :=
  ∀ n, (P2951579786576545009.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P13326971557905108235

`filter[A265640(1+n), A066247(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376715

/-- `filter[A265640(1+n), A066247(#)]` -/
def P13326971557905108235.Spec : Prop :=
  ∀ n, P13326971557905108235.a n = A376715 (n + 1)

theorem P13326971557905108235.correct : P13326971557905108235.Spec := by
  intro n
  simp only [A376715, Nat.add_sub_cancel]

end A376715

/-! ## A376715.P10700046322230110058

`filter[A265640(2+n), A005171(#)]`
-/

namespace A376715.P10700046322230110058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A376715.P10700046322230110058

namespace A376715

/-- `filter[A265640(2+n), A005171(#)]` -/
def P10700046322230110058.Spec : Prop :=
  ∀ n, P10700046322230110058.a n = A376715 (n + 1)

end A376715

/-! ## A376715.P16961078460393609545

`filter[A265640(n+2), A087049(#)]`
-/

namespace A376715.P16961078460393609545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A376715.P16961078460393609545

namespace A376715

/-- `filter[A265640(n+2), A087049(#)]` -/
def P16961078460393609545.Spec : Prop :=
  ∀ n, P16961078460393609545.a n = A376715 (n + 1)

end A376715

/-! ## A376715.P6287486980436265490

`∩[A013929(n+1), A265640(n+1)]`
-/

namespace A376715.P6287486980436265490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P6287486980436265490

namespace A376715

/-- `∩[A013929(n+1), A265640(n+1)]` -/
def P6287486980436265490.Spec : Prop :=
  ∀ n, (P6287486980436265490.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P13586805594106614234

`∩[A265640(n+1), A389462(n+1)]`
-/

namespace A376715.P13586805594106614234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P13586805594106614234

namespace A376715

/-- `∩[A265640(n+1), A389462(n+1)]` -/
def P13586805594106614234.Spec : Prop :=
  ∀ n, (P13586805594106614234.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P16597065821610633733

`∩[A002808(n+1), A265640(n+1)]`
-/

namespace A376715.P16597065821610633733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P16597065821610633733

namespace A376715

/-- `∩[A002808(n+1), A265640(n+1)]` -/
def P16597065821610633733.Spec : Prop :=
  ∀ n, (P16597065821610633733.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P1003416414765080113

`∩[A060679(n+1), A265640(n+1)]`
-/

namespace A376715.P1003416414765080113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P1003416414765080113

namespace A376715

/-- `∩[A060679(n+1), A265640(n+1)]` -/
def P1003416414765080113.Spec : Prop :=
  ∀ n, (P1003416414765080113.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P16110195479705168975

`∩[A179891(n+1), A265640(n+1)]`
-/

namespace A376715.P16110195479705168975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P16110195479705168975

namespace A376715

/-- `∩[A179891(n+1), A265640(n+1)]` -/
def P16110195479705168975.Spec : Prop :=
  ∀ n, (P16110195479705168975.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P1212094267762146985

`∩[A193166(n+1), A265640(n+1)]`
-/

namespace A376715.P1212094267762146985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376715.P1212094267762146985

namespace A376715

/-- `∩[A193166(n+1), A265640(n+1)]` -/
def P1212094267762146985.Spec : Prop :=
  ∀ n, (P1212094267762146985.a n : ℤ) = A376715 (n + 1)

end A376715

/-! ## A376715.P3673463292002882932

`filter[A265640(n+1), A107078(#)]`
-/

namespace A376715.P3673463292002882932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A376715.P3673463292002882932

namespace A376715

/-- `filter[A265640(n+1), A107078(#)]` -/
def P3673463292002882932.Spec : Prop :=
  ∀ n, P3673463292002882932.a n = A376715 (n + 1)

end A376715

/-!
# A376716: Expansion of (1 - x + x^2)/((1 - x + x^2)^2 - 4*x^2).

The programs for A376716, the canonical program `A376716.P2280350946720743706` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376716 has offset 0).

The definition of A376716 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^2)/(1-2x-x^2-2x^3+x^4))` (program `A376716.P2280350946720743706`, by `A376716.P2280350946720743706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376716.P2280350946720743706

`ogf((1-x+x^2)/(1-2x-x^2-2x^3+x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376716

/-- `ogf((1-x+x^2)/(1-2x-x^2-2x^3+x^4))` -/
def P2280350946720743706.Spec : Prop :=
  ∀ n, P2280350946720743706.a n = A376716 n

theorem P2280350946720743706.correct : P2280350946720743706.Spec := by
  intro n
  simp only [A376716]

end A376716

/-! ## A376716.P6068393348886951223

`2*a(n-1)+a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=11`
-/

namespace A376716.P6068393348886951223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 11] fun n a =>
  2 * a (n - 1) + a (n - 2) + 2 * a (n - 3) - a (n - 4)

end

end A376716.P6068393348886951223

namespace A376716

/-- `2*a(n-1)+a(n-2)+2*a(n-3)-a(n-4)` -/
def P6068393348886951223.Spec : Prop :=
  ∀ n, P6068393348886951223.a n = A376716 n

/-- Found by the tactic `generating_function`. -/
theorem P6068393348886951223.correct : P6068393348886951223.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376716, Nat.add_sub_cancel, A376716.P6068393348886951223.a, A376716.P2280350946720743706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376716

/-! ## A376716.P18302016959723713801

`∑{#}[floor(n/2), C(2*n-2*#+1, 2*#)]`
-/

namespace A376716.P18302016959723713801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (2 * k : ℤ) + 1).toNat (2 * k)

end

end A376716.P18302016959723713801

namespace A376716

/-- `∑{#}[floor(n/2), C(2*n-2*#+1, 2*#)]` -/
def P18302016959723713801.Spec : Prop :=
  ∀ n, (P18302016959723713801.a n : ℤ) = A376716 n

end A376716

/-! ## A376716.P6556957370414677876

`A093040(2*n)`
-/

namespace A376716.P6556957370414677876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 (2 * n)

end

end A376716.P6556957370414677876

namespace A376716

/-- `A093040(2*n)` -/
def P6556957370414677876.Spec : Prop :=
  ∀ n, P6556957370414677876.a n = A376716 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6556957370414677876.correct : P6556957370414677876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376716] [A376716.P6556957370414677876.a, A376716.P2280350946720743706.a] [A093040, A093040.P12314796627639220076.a]

end A376716

/-! ## A376716.P6376826900887172564

`A005252(Δ[n²])`
-/

namespace A376716.P6376826900887172564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A376716.P6376826900887172564

namespace A376716

/-- `A005252(Δ[n²])` -/
def P6376826900887172564.Spec : Prop :=
  ∀ n, P6376826900887172564.a n = A376716 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6376826900887172564.correct : P6376826900887172564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376716] [A376716.P6376826900887172564.f1, A376716.P6376826900887172564.a, A376716.P2280350946720743706.a] [A005252, A005252.P10630166699166538222.a]

end A376716

/-! ## A376716.P12113732738051849527

`Δ[A004695(Δ[n²])]`
-/

namespace A376716.P12113732738051849527
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376716.P12113732738051849527

namespace A376716

/-- `Δ[A004695(Δ[n²])]` -/
def P12113732738051849527.Spec : Prop :=
  ∀ n, P12113732738051849527.a n = A376716 n

end A376716

/-! ## A376716.P13298227027853073596

`Δ[A147997(Δ[n²])]`
-/

namespace A376716.P13298227027853073596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147997 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376716.P13298227027853073596

namespace A376716

/-- `Δ[A147997(Δ[n²])]` -/
def P13298227027853073596.Spec : Prop :=
  ∀ n, P13298227027853073596.a n = A376716 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13298227027853073596.correct : P13298227027853073596.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A376716] [A376716.P13298227027853073596.f2, A376716.P13298227027853073596.f1, A376716.P13298227027853073596.a, A376716.P2280350946720743706.a] [A147997, A147997.P4020817507240813686.a]

end A376716

/-! ## A376716.P4146326573801628098

`Δ[A173433(Δ[n²])]`
-/

namespace A376716.P4146326573801628098
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173433 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376716.P4146326573801628098

namespace A376716

/-- `Δ[A173433(Δ[n²])]` -/
def P4146326573801628098.Spec : Prop :=
  ∀ n, P4146326573801628098.a n = A376716 n

end A376716

/-! ## A376716.P8511182569620836962

`Δ[A293505(Δ[n²])]`
-/

namespace A376716.P8511182569620836962
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293505 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376716.P8511182569620836962

namespace A376716

/-- `Δ[A293505(Δ[n²])]` -/
def P8511182569620836962.Spec : Prop :=
  ∀ n, P8511182569620836962.a n = A376716 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8511182569620836962.correct : P8511182569620836962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376716] [A376716.P8511182569620836962.f2, A376716.P8511182569620836962.f1, A376716.P8511182569620836962.a, A376716.P2280350946720743706.a] [A293505, A293505.P15013580207223254228.a]

end A376716

/-! ## A376716.P12125426049416661243

`A174618(4*(n+1))`
-/

namespace A376716.P12125426049416661243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (4 * (n + 1))

end

end A376716.P12125426049416661243

namespace A376716

/-- `A174618(4*(n+1))` -/
def P12125426049416661243.Spec : Prop :=
  ∀ n, P12125426049416661243.a n = A376716 n

end A376716

/-! ## A376716.P7333591450273472571

`A375372(2*(n+1))-1`
-/

namespace A376716.P7333591450273472571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375372 (2 * (n + 1)) - 1

end

end A376716.P7333591450273472571

namespace A376716

/-- `A375372(2*(n+1))-1` -/
def P7333591450273472571.Spec : Prop :=
  ∀ n, P7333591450273472571.a n = A376716 n

end A376716

/-! ## A376716.P13092916460386806130

`A387778(n)+A079978(n)`
-/

namespace A376716.P13092916460386806130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387778 n + A079978 n

end

end A376716.P13092916460386806130

namespace A376716

/-- `A387778(n)+A079978(n)` -/
def P13092916460386806130.Spec : Prop :=
  ∀ n, P13092916460386806130.a n = A376716 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13092916460386806130.correct : P13092916460386806130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376716] [A376716.P13092916460386806130.a, A376716.P2280350946720743706.a] [A079978, A079978.P10382542118278163374.a, A387778, A387778.P3671002558961841931.a]

end A376716

/-! ## A376716.P8266948813717683798

`A173673(A047231(2*(n+1))+2)`
-/

namespace A376716.P8266948813717683798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173673 (A047231 (2 * (n + 1)) + 2).toNat

end

end A376716.P8266948813717683798

namespace A376716

/-- `A173673(A047231(2*(n+1))+2)` -/
def P8266948813717683798.Spec : Prop :=
  ∀ n, P8266948813717683798.a n = A376716 n

end A376716

/-! ## A376716.P16551288814039728354

`A094686(2*n+1)+A049347(n)`
-/

namespace A376716.P16551288814039728354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094686 (2 * n + 1) + A049347 n

end

end A376716.P16551288814039728354

namespace A376716

/-- `A094686(2*n+1)+A049347(n)` -/
def P16551288814039728354.Spec : Prop :=
  ∀ n, P16551288814039728354.a n = A376716 n

end A376716

/-! ## A376716.P5552568986998565470

`A204418(n)+A201864(2*(n+1))`
-/

namespace A376716.P5552568986998565470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204418 n + A201864 (2 * (n + 1))

end

end A376716.P5552568986998565470

namespace A376716

/-- `A204418(n)+A201864(2*(n+1))` -/
def P5552568986998565470.Spec : Prop :=
  ∀ n, P5552568986998565470.a n = A376716 n

end A376716

/-! ## A376716.P794099760597207090

`A108479(n)-A106511(2*n+1)`
-/

namespace A376716.P794099760597207090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108479 n - A106511 (2 * n + 1)

end

end A376716.P794099760597207090

namespace A376716

/-- `A108479(n)-A106511(2*n+1)` -/
def P794099760597207090.Spec : Prop :=
  ∀ n, P794099760597207090.a n = A376716 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P794099760597207090.correct : P794099760597207090.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A376716] [A376716.P794099760597207090.a, A376716.P2280350946720743706.a] [A106511, A106511.P12246738515813669141.a, A108479, A108479.P3495565561315379585.a, A005252, A005252.P10630166699166538222.a]

end A376716

/-! ## A376716.P3853332876070638424

`A106511(2*n)+A000045(2*n)`
-/

namespace A376716.P3853332876070638424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106511 (2 * n) + A000045 (2 * n)

end

end A376716.P3853332876070638424

namespace A376716

/-- `A106511(2*n)+A000045(2*n)` -/
def P3853332876070638424.Spec : Prop :=
  ∀ n, P3853332876070638424.a n = A376716 n

end A376716

/-! ## A376716.P15947451581823195078

`A293553(2*n)+A079962(2*n)`
-/

namespace A376716.P15947451581823195078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293553 (2 * n) + A079962 (2 * n)

end

end A376716.P15947451581823195078

namespace A376716

/-- `A293553(2*n)+A079962(2*n)` -/
def P15947451581823195078.Spec : Prop :=
  ∀ n, P15947451581823195078.a n = A376716 n

end A376716

/-! ## A376716.P6019496661944543257

`A001906(n+1)-A094686(2*n+1)`
-/

namespace A376716.P6019496661944543257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - A094686 (2 * n + 1)

end

end A376716.P6019496661944543257

namespace A376716

/-- `A001906(n+1)-A094686(2*n+1)` -/
def P6019496661944543257.Spec : Prop :=
  ∀ n, P6019496661944543257.a n = A376716 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6019496661944543257.correct : P6019496661944543257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376716] [A376716.P6019496661944543257.a, A376716.P2280350946720743706.a] [A001906, A001906.P15149022156944616941.a, A094686, A094686.P17669754225829605447.a]

end A376716

/-!
# A376717: Expansion of (1 - x + x^3)/((1 - x + x^3)^2 - 4*x^3).

The programs for A376717, the canonical program `A376717.P16612543795585595717` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376717 has offset 0).

The definition of A376717 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^3)/(1-2x+x^2-2x^3-2x^4+x^6))` (program `A376717.P16612543795585595717`, by `A376717.P16612543795585595717.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376717.P16612543795585595717

`ogf((1-x+x^3)/(1-2x+x^2-2x^3-2x^4+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376717

/-- `ogf((1-x+x^3)/(1-2x+x^2-2x^3-2x^4+x^6))` -/
def P16612543795585595717.Spec : Prop :=
  ∀ n, P16612543795585595717.a n = A376717 n

theorem P16612543795585595717.correct : P16612543795585595717.Spec := by
  intro n
  simp only [A376717]

end A376717

/-! ## A376717.P9527727785582589400

`2*a(n-1)-a(n-2)+2*a(n-3)+2*a(n-4)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4, a(4)=11, a(5)=22`
-/

namespace A376717.P9527727785582589400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 4, 11, 22] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) + 2 * a (n - 4) - a (n - 6)

end

end A376717.P9527727785582589400

namespace A376717

/-- `2*a(n-1)-a(n-2)+2*a(n-3)+2*a(n-4)-a(n-6)` -/
def P9527727785582589400.Spec : Prop :=
  ∀ n, P9527727785582589400.a n = A376717 n

/-- Found by the tactic `generating_function`. -/
theorem P9527727785582589400.correct : P9527727785582589400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376717, Nat.add_sub_cancel, A376717.P9527727785582589400.a, A376717.P16612543795585595717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376717

/-! ## A376717.P16905388660335953352

`∑{#}[floor(n/3), C(2*n-4*#+1, 2*#)]`
-/

namespace A376717.P16905388660335953352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (4 * k : ℤ) + 1).toNat (2 * k)

end

end A376717.P16905388660335953352

namespace A376717

/-- `∑{#}[floor(n/3), C(2*n-4*#+1, 2*#)]` -/
def P16905388660335953352.Spec : Prop :=
  ∀ n, (P16905388660335953352.a n : ℤ) = A376717 n

end A376717

/-! ## A376717.P10372017655289828076

`A289918(Δ[n²])`
-/

namespace A376717.P10372017655289828076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289918 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A376717.P10372017655289828076

namespace A376717

/-- `A289918(Δ[n²])` -/
def P10372017655289828076.Spec : Prop :=
  ∀ n, P10372017655289828076.a n = A376717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10372017655289828076.correct : P10372017655289828076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376717] [A376717.P10372017655289828076.f1, A376717.P10372017655289828076.a, A376717.P16612543795585595717.a] [A289918, A289918.P8834041070838653517.a]

end A376717

/-! ## A376717.P2688676393999107206

`A005689(A361871(n+1))`
-/

namespace A376717.P2688676393999107206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005689 (A361871 (n + 1)).toNat

end

end A376717.P2688676393999107206

namespace A376717

/-- `A005689(A361871(n+1))` -/
def P2688676393999107206.Spec : Prop :=
  ∀ n, P2688676393999107206.a n = A376717 n

end A376717

/-! ## A376717.P4548507901175791330

`A375278(n)+A375278(n)-A376785(n)`
-/

namespace A376717.P4548507901175791330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375278 n + (A375278 n - A376785 n)

end

end A376717.P4548507901175791330

namespace A376717

/-- `A375278(n)+A375278(n)-A376785(n)` -/
def P4548507901175791330.Spec : Prop :=
  ∀ n, P4548507901175791330.a n = A376717 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4548507901175791330.correct : P4548507901175791330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376717, Nat.add_sub_cancel, A376717.P4548507901175791330.a, A376717.P16612543795585595717.a, A375278, A375278.P12232262168327481561.a, A376785, A376785.P796211328411199630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 0, 1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376717

/-! ## A376717.P18313156180590185813

`2*A375278(n)-A376785(n)`
-/

namespace A376717.P18313156180590185813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A375278 n - A376785 n

end

end A376717.P18313156180590185813

namespace A376717

/-- `2*A375278(n)-A376785(n)` -/
def P18313156180590185813.Spec : Prop :=
  ∀ n, P18313156180590185813.a n = A376717 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18313156180590185813.correct : P18313156180590185813.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376717, Nat.add_sub_cancel, A376717.P18313156180590185813.a, A376717.P16612543795585595717.a, A375278, A375278.P12232262168327481561.a, A376785, A376785.P796211328411199630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 0, 1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376717

/-! ## A376717.P5088511200604988202

`A392541(2*n+1)-A376785(n)`
-/

namespace A376717.P5088511200604988202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392541 (2 * n + 1) - A376785 n

end

end A376717.P5088511200604988202

namespace A376717

/-- `A392541(2*n+1)-A376785(n)` -/
def P5088511200604988202.Spec : Prop :=
  ∀ n, P5088511200604988202.a n = A376717 n

end A376717

/-! ## A376717.P9839623035331213692

`A392541(2*n+1)-A392541(2*n)`
-/

namespace A376717.P9839623035331213692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392541 (2 * n + 1) - A392541 (2 * n)

end

end A376717.P9839623035331213692

namespace A376717

/-- `A392541(2*n+1)-A392541(2*n)` -/
def P9839623035331213692.Spec : Prop :=
  ∀ n, P9839623035331213692.a n = A376717 n

end A376717

/-! ## A376717.P18101047857441171114

`A376785(n+1)-(A376785(n)+A375279(n+1))`
-/

namespace A376717.P18101047857441171114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376785 (n + 1) - (A376785 n + A375279 (n + 1))

end

end A376717.P18101047857441171114

namespace A376717

/-- `A376785(n+1)-(A376785(n)+A375279(n+1))` -/
def P18101047857441171114.Spec : Prop :=
  ∀ n, P18101047857441171114.a n = A376717 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18101047857441171114.correct : P18101047857441171114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376717, Nat.add_sub_cancel, A376717.P18101047857441171114.a, A376717.P16612543795585595717.a, A375279, A375279.P16351768268297136819.a, A376785, A376785.P796211328411199630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 0, 1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376717

/-!
# A376718: Expansion of (1 - x + x^4)/((1 - x + x^4)^2 - 4*x^4).

The programs for A376718, the canonical program `A376718.P659353283662386952` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376718 has offset 0).

The definition of A376718 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^4)/(1-2x+x^2-2x^4-2x^5+x^8))` (program `A376718.P659353283662386952`, by `A376718.P659353283662386952.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376718.P659353283662386952

`ogf((1-x+x^4)/(1-2x+x^2-2x^4-2x^5+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376718

/-- `ogf((1-x+x^4)/(1-2x+x^2-2x^4-2x^5+x^8))` -/
def P659353283662386952.Spec : Prop :=
  ∀ n, P659353283662386952.a n = A376718 n

theorem P659353283662386952.correct : P659353283662386952.Spec := by
  intro n
  simp only [A376718]

end A376718

/-! ## A376718.P6584044571591975273

`2*a(n-1)-a(n-2)+2*a(n-4)+2*a(n-5)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=4, a(5)=11, a(6)=22, a(7)=37`
-/

namespace A376718.P6584044571591975273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 4, 11, 22, 37] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 4) + 2 * a (n - 5) - a (n - 8)

end

end A376718.P6584044571591975273

namespace A376718

/-- `2*a(n-1)-a(n-2)+2*a(n-4)+2*a(n-5)-a(n-8)` -/
def P6584044571591975273.Spec : Prop :=
  ∀ n, P6584044571591975273.a n = A376718 n

/-- Found by the tactic `generating_function`. -/
theorem P6584044571591975273.correct : P6584044571591975273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376718, Nat.add_sub_cancel, A376718.P6584044571591975273.a, A376718.P659353283662386952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376718

/-! ## A376718.P6127613211183075212

`∑{#}[floor(n/4), C(2*n-6*#+1, 2*#)]`
-/

namespace A376718.P6127613211183075212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (6 * k : ℤ) + 1).toNat (2 * k)

end

end A376718.P6127613211183075212

namespace A376718

/-- `∑{#}[floor(n/4), C(2*n-6*#+1, 2*#)]` -/
def P6127613211183075212.Spec : Prop :=
  ∀ n, (P6127613211183075212.a n : ℤ) = A376718 n

end A376718

/-! ## A376718.P18092250661683477833

`A375283(n)+A375283(n)-A376786(n)`
-/

namespace A376718.P18092250661683477833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375283 n + (A375283 n - A376786 n)

end

end A376718.P18092250661683477833

namespace A376718

/-- `A375283(n)+A375283(n)-A376786(n)` -/
def P18092250661683477833.Spec : Prop :=
  ∀ n, P18092250661683477833.a n = A376718 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18092250661683477833.correct : P18092250661683477833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376718, Nat.add_sub_cancel, A376718.P18092250661683477833.a, A376718.P659353283662386952.a, A375283, A375283.P528870038181462920.a, A376786, A376786.P12441374873738585333.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376718

/-! ## A376718.P11990312609963426344

`2*A375283(n)-A376786(n)`
-/

namespace A376718.P11990312609963426344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A375283 n - A376786 n

end

end A376718.P11990312609963426344

namespace A376718

/-- `2*A375283(n)-A376786(n)` -/
def P11990312609963426344.Spec : Prop :=
  ∀ n, P11990312609963426344.a n = A376718 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11990312609963426344.correct : P11990312609963426344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376718, Nat.add_sub_cancel, A376718.P11990312609963426344.a, A376718.P659353283662386952.a, A375283, A375283.P528870038181462920.a, A376786, A376786.P12441374873738585333.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376718

/-! ## A376718.P12507183570512144739

`A376786(n+1)-(A376786(n)+A375282(n+1))`
-/

namespace A376718.P12507183570512144739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376786 (n + 1) - (A376786 n + A375282 (n + 1))

end

end A376718.P12507183570512144739

namespace A376718

/-- `A376786(n+1)-(A376786(n)+A375282(n+1))` -/
def P12507183570512144739.Spec : Prop :=
  ∀ n, P12507183570512144739.a n = A376718 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12507183570512144739.correct : P12507183570512144739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376718, Nat.add_sub_cancel, A376718.P12507183570512144739.a, A376718.P659353283662386952.a, A375282, A375282.P18132557396716532579.a, A376786, A376786.P12441374873738585333.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376718

/-!
# A376719: Number of perfect powers m <= n such that rad(m) | n, where rad = A007947.

The programs for A376719, there is no canonical definition to state claims against.
-/

/-! ## A376719.P14644056327097539174

`A190321(A284839(n+1))`
-/

namespace A376719.P14644056327097539174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190321 (A284839 (n + 1)).toNat

end

end A376719.P14644056327097539174

/-! ## A376719.P15267863510457420223

`A056692(A120426(n+1))`
-/

namespace A376719.P15267863510457420223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056692 (A120426 (n + 1)).toNat

end

end A376719.P15267863510457420223

/-! ## A376719.P7274273933306363964

`A140887(A096154(n+1))`
-/

namespace A376719.P7274273933306363964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140887 (A096154 (n + 1)).toNat

end

end A376719.P7274273933306363964

/-! ## A376719.P17389556794823236959

`A129138(A111680(n+1))`
-/

namespace A376719.P17389556794823236959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129138 (A111680 (n + 1)).toNat

end

end A376719.P17389556794823236959

/-!
# A376720: Product of numbers m that are neither squarefree nor prime powers and rad(m), where rad = A007947.

The programs for A376720, the canonical program `A376720.P17042756248652470706` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376720 has offset 1).

The definition of A376720 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376720.P17042756248652470706

`A126706(1+n)*A365783(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376720

/-- `A126706(1+n)*A365783(n+1)` -/
def P17042756248652470706.Spec : Prop :=
  ∀ n, P17042756248652470706.a n = A376720 (n + 1)

theorem P17042756248652470706.correct : P17042756248652470706.Spec := by
  intro n
  simp only [A376720, Nat.add_sub_cancel]

end A376720

/-! ## A376720.P12965336015262009362

`A380857(n+1)/A365784(n+1)`
-/

namespace A376720.P12965336015262009362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A380857 (n + 1) : ℚ) / (A365784 (n + 1) : ℚ)

end

end A376720.P12965336015262009362

namespace A376720

/-- `A380857(n+1)/A365784(n+1)` -/
def P12965336015262009362.Spec : Prop :=
  ∀ n, P12965336015262009362.a n = (A376720 (n + 1) : ℚ)

end A376720

/-! ## A376720.P10497877316112465129

`A365783(n+1)²*A365784(n+1)`
-/

namespace A376720.P10497877316112465129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365783 (n + 1) ^ 2 * A365784 (n + 1)

end

end A376720.P10497877316112465129

namespace A376720

/-- `A365783(n+1)²*A365784(n+1)` -/
def P10497877316112465129.Spec : Prop :=
  ∀ n, P10497877316112465129.a n = A376720 (n + 1)

end A376720

/-! ## A376720.P797406017178090432

`A126706(n+1)²/A365784(n+1)`
-/

namespace A376720.P797406017178090432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126706 (n + 1) ^ 2 : ℚ) / (A365784 (n + 1) : ℚ)

end

end A376720.P797406017178090432

namespace A376720

/-- `A126706(n+1)²/A365784(n+1)` -/
def P797406017178090432.Spec : Prop :=
  ∀ n, P797406017178090432.a n = (A376720 (n + 1) : ℚ)

end A376720

/-! ## A376720.P16253470093756304310

`A007947(A360719(n+1))*A126706(n+1)`
-/

namespace A376720.P16253470093756304310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A360719 (n + 1)).toNat * A126706 (n + 1)

end

end A376720.P16253470093756304310

namespace A376720

/-- `A007947(A360719(n+1))*A126706(n+1)` -/
def P16253470093756304310.Spec : Prop :=
  ∀ n, P16253470093756304310.a n = A376720 (n + 1)

end A376720

/-! ## A376720.P6532867189427763954

`A120944(A365785(n+1))*A126706(n+1)`
-/

namespace A376720.P6532867189427763954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (A365785 (n + 1)).toNat * A126706 (n + 1)

end

end A376720.P6532867189427763954

namespace A376720

/-- `A120944(A365785(n+1))*A126706(n+1)` -/
def P6532867189427763954.Spec : Prop :=
  ∀ n, P6532867189427763954.a n = A376720 (n + 1)

end A376720

/-! ## A376720.P6087133600928878563

`A120944(A365785(n+1))²*A365784(n+1)`
-/

namespace A376720.P6087133600928878563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (A365785 (n + 1)).toNat ^ 2 * A365784 (n + 1)

end

end A376720.P6087133600928878563

namespace A376720

/-- `A120944(A365785(n+1))²*A365784(n+1)` -/
def P6087133600928878563.Spec : Prop :=
  ∀ n, P6087133600928878563.a n = A376720 (n + 1)

end A376720

/-! ## A376720.P10046532622841237210

`A064549(A126706(n+1))`
-/

namespace A376720.P10046532622841237210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (A126706 (n + 1)).toNat

end

end A376720.P10046532622841237210

namespace A376720

/-- `A064549(A126706(n+1))` -/
def P10046532622841237210.Spec : Prop :=
  ∀ n, P10046532622841237210.a n = A376720 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10046532622841237210.correct : P10046532622841237210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376720] [A376720.P10046532622841237210.a, A376720.P17042756248652470706.a] [A064549, A064549.P18019400484953624932.a, A126706, A126706.P5006578047068456127.f1, A126706.P5006578047068456127.f2, A126706.P5006578047068456127.a, A365783, A365783.P2702609335400610260.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A376720

/-! ## A376720.P10095926752173582959

`A007947(A362432(n+1))*A126706(n+1)`
-/

namespace A376720.P10095926752173582959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A362432 (n + 1)).toNat * A126706 (n + 1)

end

end A376720.P10095926752173582959

namespace A376720

/-- `A007947(A362432(n+1))*A126706(n+1)` -/
def P10095926752173582959.Spec : Prop :=
  ∀ n, P10095926752173582959.a n = A376720 (n + 1)

end A376720

/-! ## A376720.P483902673022502455

`A007947(A126706(n+1)²)*A126706(n+1)`
-/

namespace A376720.P483902673022502455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A126706 (n + 1) ^ 2).toNat * A126706 (n + 1)

end

end A376720.P483902673022502455

namespace A376720

/-- `A007947(A126706(n+1)²)*A126706(n+1)` -/
def P483902673022502455.Spec : Prop :=
  ∀ n, P483902673022502455.a n = A376720 (n + 1)

end A376720

/-!
# A376721: Expansion of 1/sqrt((1 - x^3 - x^4)^2 - 4*x^7).

The programs for A376721, the canonical program `A376721.P3778990092717840144` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376721 has offset 0).

The definition of A376721 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376721.P3778990092717840144

`∑{#}[floor(n/3), C(#, n-3*#)²]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376721

/-- `∑{#}[floor(n/3), C(#, n-3*#)²]` -/
def P3778990092717840144.Spec : Prop :=
  ∀ n, (P3778990092717840144.a n : ℤ) = A376721 n

theorem P3778990092717840144.correct : P3778990092717840144.Spec := by
  intro n
  simp only [A376721]

end A376721

/-! ## A376721.P12296004526778142298

`A017817(n)^A000188(A172218(n+1))`
-/

namespace A376721.P12296004526778142298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017817 n : ℚ) ^ (A000188 (A172218 (n + 1)).toNat : ℤ)

end

end A376721.P12296004526778142298

namespace A376721

/-- `A017817(n)^A000188(A172218(n+1))` -/
def P12296004526778142298.Spec : Prop :=
  ∀ n, P12296004526778142298.a n = (A376721 n : ℚ)

end A376721

/-!
# A376722: Expansion of 1/sqrt((1 - x^4 - x^5)^2 - 4*x^9).

The programs for A376722, the canonical program `A376722.P14186349954241712940` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376722 has offset 0).

The definition of A376722 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376722.P14186349954241712940

`∑{#}[floor(n/4), C(#, n-4*#)²]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376722

/-- `∑{#}[floor(n/4), C(#, n-4*#)²]` -/
def P14186349954241712940.Spec : Prop :=
  ∀ n, (P14186349954241712940.a n : ℤ) = A376722 n

theorem P14186349954241712940.correct : P14186349954241712940.Spec := by
  intro n
  simp only [A376722]

end A376722

/-! ## A376722.P5721845950300747321

`A017827(n)^(2%A090572(n))`
-/

namespace A376722.P5721845950300747321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017827 n : ℚ) ^ (Int.tmod 2 (A090572 n) : ℤ)

end

end A376722.P5721845950300747321

namespace A376722

/-- `A017827(n)^(2%A090572(n))` -/
def P5721845950300747321.Spec : Prop :=
  ∀ n, P5721845950300747321.a n = (A376722 n : ℚ)

end A376722

/-! ## A376722.P11645449445660775993

`A017827(n)^A020639(A001405(n))`
-/

namespace A376722.P11645449445660775993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017827 n : ℚ) ^ (A020639 (A001405 n).toNat : ℤ)

end

end A376722.P11645449445660775993

namespace A376722

/-- `A017827(n)^A020639(A001405(n))` -/
def P11645449445660775993.Spec : Prop :=
  ∀ n, P11645449445660775993.a n = (A376722 n : ℚ)

end A376722

/-! ## A376722.P443079187843256675

`A097866(A376546(n))`
-/

namespace A376722.P443079187843256675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097866 (A376546 n).toNat

end

end A376722.P443079187843256675

namespace A376722

/-- `A097866(A376546(n))` -/
def P443079187843256675.Spec : Prop :=
  ∀ n, P443079187843256675.a n = A376722 n

end A376722

/-!
# A376723: Expansion of 1/((1 - x^2 - x^3)^2 - 4*x^5).

The programs for A376723, the canonical program `A376723.P16059863909557285142` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376723 has offset 0).

The definition of A376723 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x^2-2x^3+x^4-2x^5+x^6))` (program `A376723.P16059863909557285142`, by `A376723.P16059863909557285142.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376723.P16059863909557285142

`ogf(1/(1-2x^2-2x^3+x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376723

/-- `ogf(1/(1-2x^2-2x^3+x^4-2x^5+x^6))` -/
def P16059863909557285142.Spec : Prop :=
  ∀ n, P16059863909557285142.a n = A376723 n

theorem P16059863909557285142.correct : P16059863909557285142.Spec := by
  intro n
  simp only [A376723]

end A376723

/-! ## A376723.P5479717191161263049

`2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2, a(4)=3, a(5)=10`
-/

namespace A376723.P5479717191161263049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 2, 3, 10] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6)

end

end A376723.P5479717191161263049

namespace A376723

/-- `2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` -/
def P5479717191161263049.Spec : Prop :=
  ∀ n, P5479717191161263049.a n = A376723 n

/-- Found by the tactic `generating_function`. -/
theorem P5479717191161263049.correct : P5479717191161263049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376723, Nat.add_sub_cancel, A376723.P5479717191161263049.a, A376723.P16059863909557285142.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376723

/-! ## A376723.P15567935103554611845

`1/2*∑{#}[floor(n/2), C(2*#+2, 2*n-4*#+1)]`
-/

namespace A376723.P15567935103554611845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 2) ((2 * n : ℤ) - (4 * k : ℤ) + 1).toNat : ℕ) : ℚ)

end

end A376723.P15567935103554611845

namespace A376723

/-- `1/2*∑{#}[floor(n/2), C(2*#+2, 2*n-4*#+1)]` -/
def P15567935103554611845.Spec : Prop :=
  ∀ n, P15567935103554611845.a n = (A376723 n : ℚ)

end A376723

/-! ## A376723.P8024225177472566643

`∑{#}[n, A298567(#)*A298567(n-#)]`
-/

namespace A376723.P8024225177472566643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A298567 k * A298567 (n - k)

end

end A376723.P8024225177472566643

namespace A376723

/-- `∑{#}[n, A298567(#)*A298567(n-#)]` -/
def P8024225177472566643.Spec : Prop :=
  ∀ n, P8024225177472566643.a n = A376723 n

end A376723

/-!
# A376724: Expansion of 1/((1 - x^3 - x^4)^2 - 4*x^7).

The programs for A376724, the canonical program `A376724.P13054619995178316927` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376724 has offset 0).

The definition of A376724 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x^3-2x^4+x^6-2x^7+x^8))` (program `A376724.P13054619995178316927`, by `A376724.P13054619995178316927.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376724.P6418574592993616893

`2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=2, a(5)=0, a(6)=3, a(7)=10`
-/

namespace A376724.P6418574592993616893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2, 2, 0, 3, 10] fun n a =>
  2 * a (n - 3) + 2 * a (n - 4) - a (n - 6) + 2 * a (n - 7) - a (n - 8)

end

end A376724.P6418574592993616893

namespace A376724

/-- `2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` -/
def P6418574592993616893.Spec : Prop :=
  ∀ n, P6418574592993616893.a n = A376724 n

/-- Found by the tactic `generating_function`. -/
theorem P6418574592993616893.correct : P6418574592993616893.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376724, Nat.add_sub_cancel, A376724.P6418574592993616893.a, A376724.P13054619995178316927.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376724

/-! ## A376724.P13054619995178316927

`ogf(1/(1-2x^3-2x^4+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376724

/-- `ogf(1/(1-2x^3-2x^4+x^6-2x^7+x^8))` -/
def P13054619995178316927.Spec : Prop :=
  ∀ n, P13054619995178316927.a n = A376724 n

theorem P13054619995178316927.correct : P13054619995178316927.Spec := by
  intro n
  simp only [A376724]

end A376724

/-! ## A376724.P13078688382386161719

`1/2*∑{#}[floor(n/3), C(2*#+2, 2*n-6*#+1)]`
-/

namespace A376724.P13078688382386161719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 2) ((2 * n : ℤ) - (6 * k : ℤ) + 1).toNat : ℕ) : ℚ)

end

end A376724.P13078688382386161719

namespace A376724

/-- `1/2*∑{#}[floor(n/3), C(2*#+2, 2*n-6*#+1)]` -/
def P13078688382386161719.Spec : Prop :=
  ∀ n, P13078688382386161719.a n = (A376724 n : ℚ)

end A376724

/-! ## A376724.P13821685142758004659

`∑{#}[n, A376721(#)*A376721(n-#)]`
-/

namespace A376724.P13821685142758004659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A376721 k * A376721 (n - k)

end

end A376724.P13821685142758004659

namespace A376724

/-- `∑{#}[n, A376721(#)*A376721(n-#)]` -/
def P13821685142758004659.Spec : Prop :=
  ∀ n, P13821685142758004659.a n = A376724 n

end A376724

/-! ## A376724.P16326133090784522298

`A358021(A375470(n))`
-/

namespace A376724.P16326133090784522298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358021 (A375470 n).toNat

end

end A376724.P16326133090784522298

namespace A376724

/-- `A358021(A375470(n))` -/
def P16326133090784522298.Spec : Prop :=
  ∀ n, P16326133090784522298.a n = A376724 n

end A376724

/-!
# A376725: Expansion of 1/((1 - x^4 - x^5)^2 - 4*x^9).

The programs for A376725, the canonical program `A376725.P2095754253927617781` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376725 has offset 0).

The definition of A376725 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x^4-2x^5+x^8-2x^9+x^10))` (program `A376725.P2095754253927617781`, by `A376725.P2095754253927617781.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376725.P3817072403045286939

`2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=2, a(5)=2, a(6)=0, a(7)=0, a(8)=3, a(9)=10`
-/

namespace A376725.P3817072403045286939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 2, 2, 0, 0, 3, 10] fun n a =>
  2 * a (n - 4) + 2 * a (n - 5) - a (n - 8) + 2 * a (n - 9) - a (n - 10)

end

end A376725.P3817072403045286939

namespace A376725

/-- `2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` -/
def P3817072403045286939.Spec : Prop :=
  ∀ n, P3817072403045286939.a n = A376725 n

/-- Found by the tactic `generating_function`. -/
theorem P3817072403045286939.correct : P3817072403045286939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376725, Nat.add_sub_cancel, A376725.P3817072403045286939.a, A376725.P2095754253927617781.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376725

/-! ## A376725.P2095754253927617781

`ogf(1/(1-2x^4-2x^5+x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376725

/-- `ogf(1/(1-2x^4-2x^5+x^8-2x^9+x^10))` -/
def P2095754253927617781.Spec : Prop :=
  ∀ n, P2095754253927617781.a n = A376725 n

theorem P2095754253927617781.correct : P2095754253927617781.Spec := by
  intro n
  simp only [A376725]

end A376725

/-! ## A376725.P15156248070415863630

`1/2*∑{#}[floor(n/4), C(2*#+2, 2*n-8*#+1)]`
-/

namespace A376725.P15156248070415863630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 2) ((2 * n : ℤ) - (8 * k : ℤ) + 1).toNat : ℕ) : ℚ)

end

end A376725.P15156248070415863630

namespace A376725

/-- `1/2*∑{#}[floor(n/4), C(2*#+2, 2*n-8*#+1)]` -/
def P15156248070415863630.Spec : Prop :=
  ∀ n, P15156248070415863630.a n = (A376725 n : ℚ)

end A376725

/-! ## A376725.P12285594745472679939

`∑{#}[n, A376722(#)*A376722(n-#)]`
-/

namespace A376725.P12285594745472679939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A376722 k * A376722 (n - k)

end

end A376725.P12285594745472679939

namespace A376725

/-- `∑{#}[n, A376722(#)*A376722(n-#)]` -/
def P12285594745472679939.Spec : Prop :=
  ∀ n, P12285594745472679939.a n = A376725 n

end A376725

/-!
# A376726: Expansion of (1 + x^2 - x^3)/((1 + x^2 - x^3)^2 - 4*x^2).

The programs for A376726, the canonical program `A376726.P4018528814134552364` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376726 has offset 0).

The definition of A376726 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` (program `A376726.P4018528814134552364`, by `A376726.P4018528814134552364.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376726.P4018528814134552364

`ogf((1+x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376726

/-- `ogf((1+x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` -/
def P4018528814134552364.Spec : Prop :=
  ∀ n, P4018528814134552364.a n = A376726 n

theorem P4018528814134552364.correct : P4018528814134552364.Spec := by
  intro n
  simp only [A376726]

end A376726

/-! ## A376726.P6672926459021246168

`2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=1, a(4)=5, a(5)=10`
-/

namespace A376726.P6672926459021246168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3, 1, 5, 10] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6)

end

end A376726.P6672926459021246168

namespace A376726

/-- `2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` -/
def P6672926459021246168.Spec : Prop :=
  ∀ n, P6672926459021246168.a n = A376726 n

/-- Found by the tactic `generating_function`. -/
theorem P6672926459021246168.correct : P6672926459021246168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376726, Nat.add_sub_cancel, A376726.P6672926459021246168.a, A376726.P4018528814134552364.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376726

/-! ## A376726.P6904112820041643465

`∑{#}[floor(n/2), C(2*#+1, 2*n-4*#+1)]`
-/

namespace A376726.P6904112820041643465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (4 * k : ℤ) + 1).toNat

end

end A376726.P6904112820041643465

namespace A376726

/-- `∑{#}[floor(n/2), C(2*#+1, 2*n-4*#+1)]` -/
def P6904112820041643465.Spec : Prop :=
  ∀ n, (P6904112820041643465.a n : ℤ) = A376726 n

end A376726

/-! ## A376726.P6488677759329298583

`A376787(n+1)-Δ[A376729(n)]`
-/

namespace A376726.P6488677759329298583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376787 (n + 1) - (f1 (n + 1) - f1 n)

end

end A376726.P6488677759329298583

namespace A376726

/-- `A376787(n+1)-Δ[A376729(n)]` -/
def P6488677759329298583.Spec : Prop :=
  ∀ n, P6488677759329298583.a n = A376726 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6488677759329298583.correct : P6488677759329298583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376726, Nat.add_sub_cancel, A376726.P6488677759329298583.f1, A376726.P6488677759329298583.a, A376726.P4018528814134552364.a, A376729, A376729.P8504693641458903285.a, A376787, A376787.P2466816987609721850.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376726

/-! ## A376726.P15271158491689815094

`A376723(n)+A376723(n)-A376787(n)`
-/

namespace A376726.P15271158491689815094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376723 n + (A376723 n - A376787 n)

end

end A376726.P15271158491689815094

namespace A376726

/-- `A376723(n)+A376723(n)-A376787(n)` -/
def P15271158491689815094.Spec : Prop :=
  ∀ n, P15271158491689815094.a n = A376726 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15271158491689815094.correct : P15271158491689815094.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376726, Nat.add_sub_cancel, A376726.P15271158491689815094.a, A376726.P4018528814134552364.a, A376723, A376723.P16059863909557285142.a, A376787, A376787.P2466816987609721850.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376726

/-! ## A376726.P2865786646103005124

`A376787(n+1)+A376729(n)-A376729(n+1)`
-/

namespace A376726.P2865786646103005124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376787 (n + 1) + (A376729 n - A376729 (n + 1))

end

end A376726.P2865786646103005124

namespace A376726

/-- `A376787(n+1)+A376729(n)-A376729(n+1)` -/
def P2865786646103005124.Spec : Prop :=
  ∀ n, P2865786646103005124.a n = A376726 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2865786646103005124.correct : P2865786646103005124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376726, Nat.add_sub_cancel, A376726.P2865786646103005124.a, A376726.P4018528814134552364.a, A376729, A376729.P8504693641458903285.a, A376787, A376787.P2466816987609721850.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376726

/-! ## A376726.P1720335215931881277

`2*A376723(n)-A376787(n)`
-/

namespace A376726.P1720335215931881277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A376723 n - A376787 n

end

end A376726.P1720335215931881277

namespace A376726

/-- `2*A376723(n)-A376787(n)` -/
def P1720335215931881277.Spec : Prop :=
  ∀ n, P1720335215931881277.a n = A376726 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1720335215931881277.correct : P1720335215931881277.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376726, Nat.add_sub_cancel, A376726.P1720335215931881277.a, A376726.P4018528814134552364.a, A376723, A376723.P16059863909557285142.a, A376787, A376787.P2466816987609721850.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376726

/-!
# A376727: Expansion of (1 + x^3 - x^4)/((1 + x^3 - x^4)^2 - 4*x^3).

The programs for A376727, the canonical program `A376727.P6760320787694754328` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376727 has offset 0).

The definition of A376727 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` (program `A376727.P6760320787694754328`, by `A376727.P6760320787694754328.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376727.P6760320787694754328

`ogf((1+x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376727

/-- `ogf((1+x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` -/
def P6760320787694754328.Spec : Prop :=
  ∀ n, P6760320787694754328.a n = A376727 n

theorem P6760320787694754328.correct : P6760320787694754328.Spec := by
  intro n
  simp only [A376727]

end A376727

/-! ## A376727.P3739392189058805794

`2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=3, a(4)=1, a(5)=0, a(6)=5, a(7)=10`
-/

namespace A376727.P3739392189058805794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 3, 1, 0, 5, 10] fun n a =>
  2 * a (n - 3) + 2 * a (n - 4) - a (n - 6) + 2 * a (n - 7) - a (n - 8)

end

end A376727.P3739392189058805794

namespace A376727

/-- `2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` -/
def P3739392189058805794.Spec : Prop :=
  ∀ n, P3739392189058805794.a n = A376727 n

/-- Found by the tactic `generating_function`. -/
theorem P3739392189058805794.correct : P3739392189058805794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376727, Nat.add_sub_cancel, A376727.P3739392189058805794.a, A376727.P6760320787694754328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376727

/-! ## A376727.P4285478534955260407

`∑{#}[floor(n/3), C(2*#+1, 2*n-6*#+1)]`
-/

namespace A376727.P4285478534955260407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (6 * k : ℤ) + 1).toNat

end

end A376727.P4285478534955260407

namespace A376727

/-- `∑{#}[floor(n/3), C(2*#+1, 2*n-6*#+1)]` -/
def P4285478534955260407.Spec : Prop :=
  ∀ n, (P4285478534955260407.a n : ℤ) = A376727 n

end A376727

/-! ## A376727.P130644239399787173

`A376724(n)+A376724(n)-A376788(n)`
-/

namespace A376727.P130644239399787173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376724 n + (A376724 n - A376788 n)

end

end A376727.P130644239399787173

namespace A376727

/-- `A376724(n)+A376724(n)-A376788(n)` -/
def P130644239399787173.Spec : Prop :=
  ∀ n, P130644239399787173.a n = A376727 n

/-- Found by the tactic `common_recurrence`. -/
theorem P130644239399787173.correct : P130644239399787173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376727, Nat.add_sub_cancel, A376727.P130644239399787173.a, A376727.P6760320787694754328.a, A376724, A376724.P13054619995178316927.a, A376788, A376788.P11024339075248225075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1, 1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376727

/-! ## A376727.P5210749460281977014

`A376788(n+1)+A376730(n)-A376730(n+1)`
-/

namespace A376727.P5210749460281977014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376788 (n + 1) + (A376730 n - A376730 (n + 1))

end

end A376727.P5210749460281977014

namespace A376727

/-- `A376788(n+1)+A376730(n)-A376730(n+1)` -/
def P5210749460281977014.Spec : Prop :=
  ∀ n, P5210749460281977014.a n = A376727 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5210749460281977014.correct : P5210749460281977014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376727, Nat.add_sub_cancel, A376727.P5210749460281977014.a, A376727.P6760320787694754328.a, A376730, A376730.P6586415165842173113.a, A376788, A376788.P11024339075248225075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 0, 0, -1, 1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 0, 0, -1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376727

/-! ## A376727.P14931404772448613528

`2*A376724(n)-A376788(n)`
-/

namespace A376727.P14931404772448613528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A376724 n - A376788 n

end

end A376727.P14931404772448613528

namespace A376727

/-- `2*A376724(n)-A376788(n)` -/
def P14931404772448613528.Spec : Prop :=
  ∀ n, P14931404772448613528.a n = A376727 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14931404772448613528.correct : P14931404772448613528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376727, Nat.add_sub_cancel, A376727.P14931404772448613528.a, A376727.P6760320787694754328.a, A376724, A376724.P13054619995178316927.a, A376788, A376788.P11024339075248225075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1, 1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376727

/-!
# A376728: Expansion of (1 + x^4 - x^5)/((1 + x^4 - x^5)^2 - 4*x^4).

The programs for A376728, the canonical program `A376728.P7780390988657716988` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376728 has offset 0).

The definition of A376728 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))` (program `A376728.P7780390988657716988`, by `A376728.P7780390988657716988.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376728.P9011910375867807205

`2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=3, a(5)=1, a(6)=0, a(7)=0, a(8)=5, a(9)=10`
-/

namespace A376728.P9011910375867807205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 3, 1, 0, 0, 5, 10] fun n a =>
  2 * a (n - 4) + 2 * a (n - 5) - a (n - 8) + 2 * a (n - 9) - a (n - 10)

end

end A376728.P9011910375867807205

namespace A376728

/-- `2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` -/
def P9011910375867807205.Spec : Prop :=
  ∀ n, P9011910375867807205.a n = A376728 n

/-- Found by the tactic `generating_function`. -/
theorem P9011910375867807205.correct : P9011910375867807205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376728, Nat.add_sub_cancel, A376728.P9011910375867807205.a, A376728.P7780390988657716988.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376728

/-! ## A376728.P7780390988657716988

`ogf((1+x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376728

/-- `ogf((1+x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))` -/
def P7780390988657716988.Spec : Prop :=
  ∀ n, P7780390988657716988.a n = A376728 n

theorem P7780390988657716988.correct : P7780390988657716988.Spec := by
  intro n
  simp only [A376728]

end A376728

/-! ## A376728.P3590696081371537204

`∑{#}[floor(n/4), C(2*#+1, 2*n-8*#+1)]`
-/

namespace A376728.P3590696081371537204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (8 * k : ℤ) + 1).toNat

end

end A376728.P3590696081371537204

namespace A376728

/-- `∑{#}[floor(n/4), C(2*#+1, 2*n-8*#+1)]` -/
def P3590696081371537204.Spec : Prop :=
  ∀ n, (P3590696081371537204.a n : ℤ) = A376728 n

end A376728

/-! ## A376728.P1631338149210672039

`C(A293234(A000079(n+1)), A177154(n))`
-/

namespace A376728.P1631338149210672039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A293234 (A000079 (n + 1)).toNat).toNat (A177154 n).toNat

end

end A376728.P1631338149210672039

namespace A376728

/-- `C(A293234(A000079(n+1)), A177154(n))` -/
def P1631338149210672039.Spec : Prop :=
  ∀ n, (P1631338149210672039.a n : ℤ) = A376728 n

end A376728

/-!
# A376729: Expansion of (1 - x^2 - x^3)/((1 - x^2 - x^3)^2 - 4*x^5).

The programs for A376729, the canonical program `A376729.P8504693641458903285` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376729 has offset 0).

The definition of A376729 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` (program `A376729.P8504693641458903285`, by `A376729.P8504693641458903285.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376729.P8504693641458903285

`ogf((1-x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376729

/-- `ogf((1-x^2-x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` -/
def P8504693641458903285.Spec : Prop :=
  ∀ n, P8504693641458903285.a n = A376729 n

theorem P8504693641458903285.correct : P8504693641458903285.Spec := by
  intro n
  simp only [A376729]

end A376729

/-! ## A376729.P3124696091938369878

`2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=1, a(5)=6`
-/

namespace A376729.P3124696091938369878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 1, 1, 6] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6)

end

end A376729.P3124696091938369878

namespace A376729

/-- `2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` -/
def P3124696091938369878.Spec : Prop :=
  ∀ n, P3124696091938369878.a n = A376729 n

/-- Found by the tactic `generating_function`. -/
theorem P3124696091938369878.correct : P3124696091938369878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376729, Nat.add_sub_cancel, A376729.P3124696091938369878.a, A376729.P8504693641458903285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376729

/-! ## A376729.P2263409261366070862

`∑{#}[floor(n/2), C(2*#, 2*n-4*#)]`
-/

namespace A376729.P2263409261366070862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (4 * k : ℤ)).toNat

end

end A376729.P2263409261366070862

namespace A376729

/-- `∑{#}[floor(n/2), C(2*#, 2*n-4*#)]` -/
def P2263409261366070862.Spec : Prop :=
  ∀ n, (P2263409261366070862.a n : ℤ) = A376729 n

end A376729

/-!
# A376730: Expansion of (1 - x^3 - x^4)/((1 - x^3 - x^4)^2 - 4*x^7).

The programs for A376730, the canonical program `A376730.P6586415165842173113` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376730 has offset 0).

The definition of A376730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` (program `A376730.P6586415165842173113`, by `A376730.P6586415165842173113.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376730.P6586415165842173113

`ogf((1-x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376730

/-- `ogf((1-x^3-x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` -/
def P6586415165842173113.Spec : Prop :=
  ∀ n, P6586415165842173113.a n = A376730 n

theorem P6586415165842173113.correct : P6586415165842173113.Spec := by
  intro n
  simp only [A376730]

end A376730

/-! ## A376730.P17170916689160389311

`2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=0, a(6)=1, a(7)=6`
-/

namespace A376730.P17170916689160389311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 1, 0, 1, 6] fun n a =>
  2 * a (n - 3) + 2 * a (n - 4) - a (n - 6) + 2 * a (n - 7) - a (n - 8)

end

end A376730.P17170916689160389311

namespace A376730

/-- `2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` -/
def P17170916689160389311.Spec : Prop :=
  ∀ n, P17170916689160389311.a n = A376730 n

/-- Found by the tactic `generating_function`. -/
theorem P17170916689160389311.correct : P17170916689160389311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376730, Nat.add_sub_cancel, A376730.P17170916689160389311.a, A376730.P6586415165842173113.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376730

/-! ## A376730.P1166575109257264575

`∑{#}[floor(n/3), C(2*#, 2*n-6*#)]`
-/

namespace A376730.P1166575109257264575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (6 * k : ℤ)).toNat

end

end A376730.P1166575109257264575

namespace A376730

/-- `∑{#}[floor(n/3), C(2*#, 2*n-6*#)]` -/
def P1166575109257264575.Spec : Prop :=
  ∀ n, (P1166575109257264575.a n : ℤ) = A376730 n

end A376730

/-! ## A376730.P9417648791750577179

`2*A017817(n)^A000188(A172218(n+1))-A017817(n)`
-/

namespace A376730.P9417648791750577179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (A017817 n : ℚ) ^ (A000188 (A172218 (n + 1)).toNat : ℤ) - (A017817 n : ℚ)

end

end A376730.P9417648791750577179

namespace A376730

/-- `2*A017817(n)^A000188(A172218(n+1))-A017817(n)` -/
def P9417648791750577179.Spec : Prop :=
  ∀ n, P9417648791750577179.a n = (A376730 n : ℚ)

end A376730

/-!
# A376731: Expansion of (1 - x^4 - x^5)/((1 - x^4 - x^5)^2 - 4*x^9).

The programs for A376731, the canonical program `A376731.P11736741856813000298` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376731 has offset 0).

The definition of A376731 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))` (program `A376731.P11736741856813000298`, by `A376731.P11736741856813000298.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376731.P10000612533414797076

`2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=1, a(6)=0, a(7)=0, a(8)=1, a(9)=6`
-/

namespace A376731.P10000612533414797076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 1, 1, 0, 0, 1, 6] fun n a =>
  2 * a (n - 4) + 2 * a (n - 5) - a (n - 8) + 2 * a (n - 9) - a (n - 10)

end

end A376731.P10000612533414797076

namespace A376731

/-- `2*a(n-4)+2*a(n-5)-a(n-8)+2*a(n-9)-a(n-10)` -/
def P10000612533414797076.Spec : Prop :=
  ∀ n, P10000612533414797076.a n = A376731 n

/-- Found by the tactic `generating_function`. -/
theorem P10000612533414797076.correct : P10000612533414797076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376731, Nat.add_sub_cancel, A376731.P10000612533414797076.a, A376731.P11736741856813000298.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376731

/-! ## A376731.P11736741856813000298

`ogf((1-x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376731

/-- `ogf((1-x^4-x^5)/(1-2x^4-2x^5+x^8-2x^9+x^10))` -/
def P11736741856813000298.Spec : Prop :=
  ∀ n, P11736741856813000298.a n = A376731 n

theorem P11736741856813000298.correct : P11736741856813000298.Spec := by
  intro n
  simp only [A376731]

end A376731

/-! ## A376731.P7070551046296687134

`∑{#}[floor(n/4), C(2*#, 2*n-8*#)]`
-/

namespace A376731.P7070551046296687134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (8 * k : ℤ)).toNat

end

end A376731.P7070551046296687134

namespace A376731

/-- `∑{#}[floor(n/4), C(2*#, 2*n-8*#)]` -/
def P7070551046296687134.Spec : Prop :=
  ∀ n, (P7070551046296687134.a n : ℤ) = A376731 n

end A376731

/-! ## A376731.P1173198906467735058

`A000384(A017827(n)^A086867(n+1))`
-/

namespace A376731.P1173198906467735058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (SequenceMachineLib.roundAway ((A017827 n : ℚ) ^ (A086867 (n + 1) : ℤ))).toNat

end

end A376731.P1173198906467735058

namespace A376731

/-- `A000384(A017827(n)^A086867(n+1))` -/
def P1173198906467735058.Spec : Prop :=
  ∀ n, P1173198906467735058.a n = A376731 n

end A376731

/-!
# A376734: Numbers k such that 2*k-1 and 2*k+1 are products of exactly three distinct odd primes (A046389).

The programs for A376734, the canonical program `A376734.P16205018272451621134` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376734 has offset 1).

The definition of A376734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2003 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376734.P16205018272451621134

`∩[A234099(n+1), A234102(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A376734

/-- `∩[A234099(n+1), A234102(n+1)]` -/
def P16205018272451621134.Spec : Prop :=
  ∀ n, (P16205018272451621134.a n : ℤ) = A376734 (n + 1)

theorem P16205018272451621134.correct : P16205018272451621134.Spec := by
  intro n
  simp only [A376734, Nat.add_sub_cancel]

end A376734

/-! ## A376734.P925652632607393623

`∩[A234102(n+1)-1, A234102(n+2)]`
-/

namespace A376734.P925652632607393623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234102 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234102 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376734.P925652632607393623

namespace A376734

/-- `∩[A234102(n+1)-1, A234102(n+2)]` -/
def P925652632607393623.Spec : Prop :=
  ∀ n, (P925652632607393623.a n : ℤ) = A376734 (n + 1)

end A376734

/-! ## A376734.P15833889661604499807

`∩[A234099(n+1)+1, A234099(n+4)]`
-/

namespace A376734.P15833889661604499807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234099 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234099 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376734.P15833889661604499807

namespace A376734

/-- `∩[A234099(n+1)+1, A234099(n+4)]` -/
def P15833889661604499807.Spec : Prop :=
  ∀ n, (P15833889661604499807.a n : ℤ) = A376734 (n + 1)

end A376734

/-! ## A376734.P7058373320532646709

`∩[A234102(n+1), A023443(A234102(n+2))]`
-/

namespace A376734.P7058373320532646709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234102 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A234102 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376734.P7058373320532646709

namespace A376734

/-- `∩[A234102(n+1), A023443(A234102(n+2))]` -/
def P7058373320532646709.Spec : Prop :=
  ∀ n, (P7058373320532646709.a n : ℤ) = A376734 (n + 1)

end A376734

/-! ## A376734.P5845211945397369538

`∩[A001057(A046389(n+1)), A234099(n+1)]`
-/

namespace A376734.P5845211945397369538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A046389 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376734.P5845211945397369538

namespace A376734

/-- `∩[A001057(A046389(n+1)), A234099(n+1)]` -/
def P5845211945397369538.Spec : Prop :=
  ∀ n, (P5845211945397369538.a n : ℤ) = A376734 (n + 1)

end A376734

/-!
# A376735: a(n) = Sum_{k=0..floor(n/4)} (n-3*k+1) * binomial(n-3*k,k)^2.

The programs for A376735, the canonical program `A376735.P8828945050834335508` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376735 has offset 0).

The definition of A376735 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), (n-3*#+1)*C(n-3*#, #)²]` (program `A376735.P8828945050834335508`, by `A376735.P8828945050834335508.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376735.P8828945050834335508

`∑{#}[floor(n/4), (n-3*#+1)*C(n-3*#, #)²]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376735

/-- `∑{#}[floor(n/4), (n-3*#+1)*C(n-3*#, #)²]` -/
def P8828945050834335508.Spec : Prop :=
  ∀ n, P8828945050834335508.a n = A376735 n

theorem P8828945050834335508.correct : P8828945050834335508.Spec := by
  intro n
  simp only [A376735]

end A376735

/-!
# A376736: a(n) is the numerator of the expected number of random moves of a chess knight to reach a position outside an nXn chessboard, starting in one of the corners.

The programs for A376736, there is no canonical definition to state claims against.
-/

/-! ## A376736.P10210517322078260751

`A045880(A003418(n)²)`
-/

namespace A376736.P10210517322078260751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045880 (A003418 n ^ 2).toNat

end

end A376736.P10210517322078260751

/-!
# A376737: a(n) is the denominator corresponding to A376736(n).

The programs for A376737, there is no canonical definition to state claims against.
-/

/-! ## A376737.P16928718507769525159

`A243429(2*a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A376737.P16928718507769525159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A243429 (2 * a (n - 2)).toNat

end

end A376737.P16928718507769525159

/-!
# A376738: Array read by ascending antidiagonals: T(n,k) is the k-th number which is the product of n (possibly non-distinct) primes having the same number of decimal digits.

The programs for A376738, there is no canonical definition to state claims against.
-/

/-! ## A376738.P1958230391404719986

`A078840(A038722(n+1)%A104023(n+1))`
-/

namespace A376738.P1958230391404719986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078840 (Int.tmod (A038722 (n + 1)) (A104023 (n + 1))).toNat

end

end A376738.P1958230391404719986

/-! ## A376738.P15015824593910377887

`A333484(A052040(n+1)*A287384(n))`
-/

namespace A376738.P15015824593910377887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333484 (A052040 (n + 1) * A287384 n).toNat

end

end A376738.P15015824593910377887

/-! ## A376738.P168968124626706907

`A333484(A106000(n+1))`
-/

namespace A376738.P168968124626706907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333484 (A106000 (n + 1)).toNat

end

end A376738.P168968124626706907

/-!
# A376740: Numbers that have at least one two-digit prime factor.

The programs for A376740, there is no canonical definition to state claims against.
-/

/-! ## A376740.P17424003593373047600

`A101080(A186719(3*n+4))+A068191(n+1)`
-/

namespace A376740.P17424003593373047600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101080 (A186719 (3 * n + 4)).toNat + A068191 (n + 1)

end

end A376740.P17424003593373047600

/-!
# A376743: Number of permutations (p(1),p(2),...,p(n)) of (1,2,...,n) such that p(i)-i is in {-2,-1,4} for all i=1,...,n.

The programs for A376743, the canonical program `A376743.P13611313382149031682` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376743 has offset 0).

The definition of A376743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376743.P13611313382149031682

`ogf((1-x^3-x^4-x^6+x^9)/(1-x^3-x^4-x^5-2x^6-x^7+2x^9+2x^10+x^12-x^15))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376743

/-- `ogf((1-x^3-x^4-x^6+x^9)/(1-x^3-x^4-x^5-2x^6-x^7+2x^9+2x^10+x^12-x^15))` -/
def P13611313382149031682.Spec : Prop :=
  ∀ n, P13611313382149031682.a n = A376743 n

theorem P13611313382149031682.correct : P13611313382149031682.Spec := by
  intro n
  simp only [A376743]

end A376743

/-!
# A376745: Numbers that are not pentagonal pyramidal numbers.

The programs for A376745, the canonical program `A376745.P82785336420844439` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376745 has offset 1).

The definition of A376745 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376745.P82785336420844439

`comp[n*∑[n]]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376745

/-- `comp[n*∑[n]]` -/
def P82785336420844439.Spec : Prop :=
  ∀ n, (P82785336420844439.a n : ℤ) = A376745 (n + 1)

theorem P82785336420844439.correct : P82785336420844439.Spec := by
  intro n
  simp only [A376745, Nat.add_sub_cancel]

end A376745

/-! ## A376745.P17057273205806021966

`fp[(n+2)*C(n, 2)]+n`
-/

namespace A376745.P17057273205806021966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A376745.P17057273205806021966

namespace A376745

/-- `fp[(n+2)*C(n, 2)]+n` -/
def P17057273205806021966.Spec : Prop :=
  ∀ n, (P17057273205806021966.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P575723003324080829

`comp[∑[∑[a(n-1)+3]]]` with `a(0)=0, a(1)=1`
-/

namespace A376745.P575723003324080829
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f3 =>
  f3 (n - 1) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A376745.P575723003324080829

namespace A376745

/-- `comp[∑[∑[a(n-1)+3]]]` -/
def P575723003324080829.Spec : Prop :=
  ∀ n, (P575723003324080829.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P5090985450394348970

`fp[(n+3)*∑[n]]+n+1`
-/

namespace A376745.P5090985450394348970
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + (n + 1)

end

end A376745.P5090985450394348970

namespace A376745

/-- `fp[(n+3)*∑[n]]+n+1` -/
def P5090985450394348970.Spec : Prop :=
  ∀ n, (P5090985450394348970.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P17172703716657400445

`comp[n*C(1+n, 2)-1]+1`
-/

namespace A376745.P17172703716657400445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * Nat.choose (1 + n) 2 : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A376745.P17172703716657400445

namespace A376745

/-- `comp[n*C(1+n, 2)-1]+1` -/
def P17172703716657400445.Spec : Prop :=
  ∀ n, (P17172703716657400445.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P17015824709312799084

`comp[(n-col(n))*row(n)-1]+1`
-/

namespace A376745.P17015824709312799084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triRow n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A376745.P17015824709312799084

namespace A376745

/-- `comp[(n-col(n))*row(n)-1]+1` -/
def P17015824709312799084.Spec : Prop :=
  ∀ n, (P17015824709312799084.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P17908361673131146537

`∑[char[(n+3)*∑[n]]]-xor(n, -1)`
-/

namespace A376745.P17908361673131146537
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) * (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - Int.xor (n : ℤ) (-1)

end

end A376745.P17908361673131146537

namespace A376745

/-- `∑[char[(n+3)*∑[n]]]-xor(n, -1)` -/
def P17908361673131146537.Spec : Prop :=
  ∀ n, P17908361673131146537.a n = A376745 (n + 1)

end A376745

/-! ## A376745.P17480297533554373796

`∑[char[3*C(n+2, 3)+∑[n]]+1]`
-/

namespace A376745.P17480297533554373796
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose (n + 2) 3 + ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376745.P17480297533554373796

namespace A376745

/-- `∑[char[3*C(n+2, 3)+∑[n]]+1]` -/
def P17480297533554373796.Spec : Prop :=
  ∀ n, (P17480297533554373796.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P17863603397769612535

`comp[A002411(n)-1]+1`
-/

namespace A376745.P17863603397769612535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A376745.P17863603397769612535

namespace A376745

/-- `comp[A002411(n)-1]+1` -/
def P17863603397769612535.Spec : Prop :=
  ∀ n, (P17863603397769612535.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P6999493397337356875

`comp[n*A000217(n)-1]+1`
-/

namespace A376745.P6999493397337356875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000217 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A376745.P6999493397337356875

namespace A376745

/-- `comp[n*A000217(n)-1]+1` -/
def P6999493397337356875.Spec : Prop :=
  ∀ n, (P6999493397337356875.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P15614420050161229531

`lt[char[n*∑[n]], 1]`
-/

namespace A376745.P15614420050161229531
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f3 j)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f4 j) n

end

end A376745.P15614420050161229531

namespace A376745

/-- `lt[char[n*∑[n]], 1]` -/
def P15614420050161229531.Spec : Prop :=
  ∀ n, (P15614420050161229531.a n : ℤ) = A376745 (n + 1)

end A376745

/-! ## A376745.P10942899254231518264

`fp[n+1-fp[n*∑[n]]]`
-/

namespace A376745.P10942899254231518264
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A376745.P10942899254231518264

namespace A376745

/-- `fp[n+1-fp[n*∑[n]]]` -/
def P10942899254231518264.Spec : Prop :=
  ∀ n, (P10942899254231518264.a n : ℤ) = A376745 (n + 1)

end A376745

/-!
# A376746: Semiprimes whose prime factors are the digit reversal of each other.

The programs for A376746, there is no canonical definition to state claims against.
-/

/-! ## A376746.P17654152371174812296

`∩[A046451(n+1), A305231(n+1)]`
-/

namespace A376746.P17654152371174812296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376746.P17654152371174812296

/-! ## A376746.P10758382044379589080

`∩[A046451(n+1), A331221(n+1)]`
-/

namespace A376746.P10758382044379589080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376746.P10758382044379589080

/-! ## A376746.P10224956595592335664

`∩[A046447(n+1), A078972(n+1)]`
-/

namespace A376746.P10224956595592335664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376746.P10224956595592335664

/-! ## A376746.P17974514062108604338

`∩[A046451(n+1), A078972(n+1)]`
-/

namespace A376746.P17974514062108604338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376746.P17974514062108604338

/-! ## A376746.P16259156933651809772

`∩[A078972(n+1), A192137(n+1)]`
-/

namespace A376746.P16259156933651809772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192137 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376746.P16259156933651809772

/-!
# A376747: Number of non-isomorphic colorings of a toroidal n X n grid using exactly two swappable colors.

The programs for A376747, there is no canonical definition to state claims against.
-/

/-! ## A376747.P4855928391252856252

`A400519(n+1)-1`
-/

namespace A376747.P4855928391252856252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400519 (n + 1) - 1

end

end A376747.P4855928391252856252

/-! ## A376747.P9673832739168093959

`A294791(∑[1+n])`
-/

namespace A376747.P9673832739168093959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294791 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376747.P9673832739168093959

/-! ## A376747.P16048102679032319866

`record[A294791(comp[∑[n-1]])]`
-/

namespace A376747.P16048102679032319866
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294791 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376747.P16048102679032319866

/-! ## A376747.P3998417355327138457

`record[A127672(n)*A294791(n+1)]`
-/

namespace A376747.P3998417355327138457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n * A294791 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376747.P3998417355327138457

/-!
# A376748: Number of non-isomorphic colorings of a toroidal n X n grid using exactly three swappable colors.

The programs for A376748, there is no canonical definition to state claims against.
-/

/-! ## A376748.P17928204439240837396

`A294792(∑[1+n])`
-/

namespace A376748.P17928204439240837396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294792 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376748.P17928204439240837396

/-!
# A376749: Number of non-isomorphic colorings of a toroidal n X n grid using exactly four swappable colors.

The programs for A376749, there is no canonical definition to state claims against.
-/

/-! ## A376749.P6051271256780252210

`A294793(∑[1+n])`
-/

namespace A376749.P6051271256780252210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294793 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376749.P6051271256780252210

/-!
# A376750: Indices n where a run of primes begins in A376198.

The programs for A376750, there is no canonical definition to state claims against.
-/

/-! ## A376750.P11781131504247495670

`A376752(n+1)+1-A376754(n+1)`
-/

namespace A376750.P11781131504247495670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376752 (n + 1) + (1 - A376754 (n + 1))

end

end A376750.P11781131504247495670

/-! ## A376750.P9355555113526884136

`A376199(A376751(n+1))`
-/

namespace A376750.P9355555113526884136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376199 (A376751 (n + 1)).toNat

end

end A376750.P9355555113526884136

/-! ## A376750.P9728393499405760388

`A020725(A376752(n+1)-A376754(n+1))`
-/

namespace A376750.P9728393499405760388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A376752 (n + 1) - A376754 (n + 1)).toNat

end

end A376750.P9728393499405760388

/-! ## A376750.P5799711114739779767

`A112990(A376751(n+1))`
-/

namespace A376750.P5799711114739779767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112990 (A376751 (n + 1)).toNat

end

end A376750.P5799711114739779767

/-!
# A376751: Primes that begin a run of primes in A376198.

The programs for A376751, there is no canonical definition to state claims against.
-/

/-! ## A376751.P7074075484763844571

`floor((A376752(n+1)+A151878(n))/2)`
-/

namespace A376751.P7074075484763844571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A376752 (n + 1) + A151878 n : ℚ) / 2⌋

end

end A376751.P7074075484763844571

/-! ## A376751.P13708176832422617469

`A151800(lcm(2, a(n-1))+1)` with `a(0)=2`
-/

namespace A376751.P13708176832422617469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A151800 (Int.lcm 2 (a (n - 1)) + 1)

end

end A376751.P13708176832422617469

/-! ## A376751.P16583929560703744821

`record[A151800(xor(1, 2*a(n-1)))]` with `a(0)=2, a(1)=1`
-/

namespace A376751.P16583929560703744821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  A151800 (Int.xor 1 (2 * f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376751.P16583929560703744821

/-! ## A376751.P4717704534227422745

`A376198(A376750(n+1))`
-/

namespace A376751.P4717704534227422745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (A376750 (n + 1)).toNat

end

end A376751.P4717704534227422745

/-! ## A376751.P3036910225964680018

`A020484(a(n-1))` with `a(0)=2, a(1)=5`
-/

namespace A376751.P3036910225964680018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  A020484 (a (n - 1)).toNat

end

end A376751.P3036910225964680018

/-!
# A376752: Indices n where a run of primes ends in A376198.

The programs for A376752, there is no canonical definition to state claims against.
-/

/-! ## A376752.P10410131407524369336

`∑[A376764(n+1)]`
-/

namespace A376752.P10410131407524369336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376764 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376752.P10410131407524369336

/-! ## A376752.P891409083934115406

`A376750(n+1)+A376754(n+1)-1`
-/

namespace A376752.P891409083934115406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 1) + (A376754 (n + 1) - 1)

end

end A376752.P891409083934115406

/-! ## A376752.P458604866546936605

`A376750(n+2)-(A376763(n+1)+1)`
-/

namespace A376752.P458604866546936605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 2) - (A376763 (n + 1) + 1)

end

end A376752.P458604866546936605

/-! ## A376752.P9088455530876410353

`A376200(∑[A376754(n+1)])`
-/

namespace A376752.P9088455530876410353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376200 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A376752.P9088455530876410353

/-! ## A376752.P16189360397096939923

`A376199(A376753(n+1))`
-/

namespace A376752.P16189360397096939923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376199 (A376753 (n + 1)).toNat

end

end A376752.P16189360397096939923

/-!
# A376753: Primes that end a run of primes in A376198.

The programs for A376753, there is no canonical definition to state claims against.
-/

/-! ## A376753.P15604351900690843694

`A376198(A376752(n+1))`
-/

namespace A376753.P15604351900690843694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (A376752 (n + 1)).toNat

end

end A376753.P15604351900690843694

/-! ## A376753.P11488393961848010673

`A151799(A376751(n+2))`
-/

namespace A376753.P11488393961848010673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A376751 (n + 2)).toNat

end

end A376753.P11488393961848010673

/-! ## A376753.P16558525086573292863

`A000040(∑[A376754(n+1)])`
-/

namespace A376753.P16558525086573292863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A376753.P16558525086573292863

/-! ## A376753.P9508214378558323198

`A006005(∑[A376754(n+1)])`
-/

namespace A376753.P9508214378558323198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A376753.P9508214378558323198

/-! ## A376753.P10232897440638543644

`A079068(A376751(n+2))`
-/

namespace A376753.P10232897440638543644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A376751 (n + 2)).toNat

end

end A376753.P10232897440638543644

/-!
# A376754: Length of n-th run of primes in A376198.

The programs for A376754, there is no canonical definition to state claims against.
-/

/-! ## A376754.P16151551201480295069

`A376752(n+1)+1-A376750(n+1)`
-/

namespace A376754.P16151551201480295069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376752 (n + 1) + (1 - A376750 (n + 1))

end

end A376754.P16151551201480295069

/-! ## A376754.P9379985208936376503

`Δ[A376750(n+1)]-A376763(n+1)`
-/

namespace A376754.P9379985208936376503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A376763 (n + 1)

end

end A376754.P9379985208936376503

/-! ## A376754.P3758747652070470664

`A376750(n+2)-(A376763(n+1)+A376750(n+1))`
-/

namespace A376754.P3758747652070470664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 2) - (A376763 (n + 1) + A376750 (n + 1))

end

end A376754.P3758747652070470664

/-! ## A376754.P16884453109382702834

`A020725(A376752(n+1)-A376750(n+1))`
-/

namespace A376754.P16884453109382702834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A376752 (n + 1) - A376750 (n + 1)).toNat

end

end A376754.P16884453109382702834

/-! ## A376754.P8692837574424875980

`Δ[A000720(A376751(n+1))]`
-/

namespace A376754.P8692837574424875980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A376751 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376754.P8692837574424875980

/-!
# A376755: a(n) = A376202(6*n+1)/6.

The programs for A376755, there is no canonical definition to state claims against.
-/

/-! ## A376755.P5182851560102426293

`A376202(6*(n+1)+1)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A376755.P5182851560102426293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376202 (6 * (n + 1) + 1) : ℚ) / 6

end

end A376755.P5182851560102426293

/-! ## A376755.P13445786589948799562

`A376203(3*n+4)/3`
-/

namespace A376755.P13445786589948799562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376203 (3 * n + 4) : ℚ) / 3

end

end A376755.P13445786589948799562

/-!
# A376757: Number of pairs 0 <= x <= y <= n-1 such that x^3 == y^3 (mod n).

The programs for A376757, there is no canonical definition to state claims against.
-/

/-! ## A376757.P5850326474200620358

`(n+1+A087786(n+1))/2`
-/

namespace A376757.P5850326474200620358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) + A087786 (n + 1) : ℚ) / 2

end

end A376757.P5850326474200620358

/-! ## A376757.P4379285549384454579

`A001057(A087786(1+n)+n)`
-/

namespace A376757.P4379285549384454579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A087786 (1 + n) + (n : ℤ)).toNat

end

end A376757.P4379285549384454579

/-! ## A376757.P4641382048136696129

`A003602(A087786(1+n)+n)`
-/

namespace A376757.P4641382048136696129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A087786 (1 + n) + (n : ℤ)).toNat

end

end A376757.P4641382048136696129

/-! ## A376757.P7626577786046411454

`A008619(A087786(n+1)+n)`
-/

namespace A376757.P7626577786046411454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A087786 (n + 1) + (n : ℤ)).toNat

end

end A376757.P7626577786046411454

/-! ## A376757.P12685349163574203952

`A110654(A087786(n+1)+n)`
-/

namespace A376757.P12685349163574203952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A087786 (n + 1) + (n : ℤ)).toNat

end

end A376757.P12685349163574203952

/-! ## A376757.P1806748898345954371

`A152271(A087786(n+1)+n)`
-/

namespace A376757.P1806748898345954371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 (A087786 (n + 1) + (n : ℤ)).toNat

end

end A376757.P1806748898345954371

/-! ## A376757.P3469514972519975977

`A032742(1+A087786(n+1)+n)`
-/

namespace A376757.P3469514972519975977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (1 + (A087786 (n + 1) + (n : ℤ))).toNat

end

end A376757.P3469514972519975977

/-! ## A376757.P7036114217508151201

`A060681(A087786(n+1)+n+1)`
-/

namespace A376757.P7036114217508151201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (A087786 (n + 1) + (n + 1 : ℤ)).toNat

end

end A376757.P7036114217508151201

/-! ## A376757.P289027044153911705

`A289439(A087786(n+1)+n+1)`
-/

namespace A376757.P289027044153911705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289439 (A087786 (n + 1) + (n + 1 : ℤ)).toNat

end

end A376757.P289027044153911705

/-! ## A376757.P4777975036424028782

`A289441(A289441(2*(n+1))+A087786(n+1))`
-/

namespace A376757.P4777975036424028782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289441 (A289441 (2 * (n + 1)) + A087786 (n + 1)).toNat

end

end A376757.P4777975036424028782

/-!
# A376759: Number of composite numbers c with n < c <= 2*n.

The programs for A376759, the canonical program `A376759.P6507737170924248319` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376759 has offset 1).

The definition of A376759 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376759.P6507737170924248319

`A000720(n+1)-A000720(2*(n+1))+n+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376759

/-- `A000720(n+1)-A000720(2*(n+1))+n+1` -/
def P6507737170924248319.Spec : Prop :=
  ∀ n, P6507737170924248319.a n = A376759 (n + 1)

theorem P6507737170924248319.correct : P6507737170924248319.Spec := by
  intro n
  simp only [A376759, Nat.add_sub_cancel]

end A376759

/-! ## A376759.P1832135233703909275

`1-A108954(1+n)+n`
-/

namespace A376759.P1832135233703909275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A108954 (1 + n) + (n : ℤ)

end

end A376759.P1832135233703909275

namespace A376759

/-- `1-A108954(1+n)+n` -/
def P1832135233703909275.Spec : Prop :=
  ∀ n, P1832135233703909275.a n = A376759 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1832135233703909275.correct : P1832135233703909275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376759] [A376759.P1832135233703909275.a, A376759.P6507737170924248319.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A108954, A108954.P13763132661793771575.a]

end A376759

/-! ## A376759.P10894823004676450720

`1-A056171(2*(n+1))+n`
-/

namespace A376759.P10894823004676450720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A056171 (2 * (n + 1)) + (n : ℤ)

end

end A376759.P10894823004676450720

namespace A376759

/-- `1-A056171(2*(n+1))+n` -/
def P10894823004676450720.Spec : Prop :=
  ∀ n, P10894823004676450720.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P14408339206145971910

`(A307912(n+1)+1)%(n+1)`
-/

namespace A376759.P14408339206145971910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307912 (n + 1) + 1) (n + 1 : ℤ)

end

end A376759.P14408339206145971910

namespace A376759

/-- `(A307912(n+1)+1)%(n+1)` -/
def P14408339206145971910.Spec : Prop :=
  ∀ n, P14408339206145971910.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P5083135767644164138

`(A060715(n+1)*n)%(n+1)`
-/

namespace A376759.P5083135767644164138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060715 (n + 1) * (n : ℤ)) (n + 1 : ℤ)

end

end A376759.P5083135767644164138

namespace A376759

/-- `(A060715(n+1)*n)%(n+1)` -/
def P5083135767644164138.Spec : Prop :=
  ∀ n, P5083135767644164138.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P808959009455359871

`(A108954(n+1)*n)%(n+1)`
-/

namespace A376759.P808959009455359871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108954 (n + 1) * (n : ℤ)) (n + 1 : ℤ)

end

end A376759.P808959009455359871

namespace A376759

/-- `(A108954(n+1)*n)%(n+1)` -/
def P808959009455359871.Spec : Prop :=
  ∀ n, P808959009455359871.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P8793691871984170942

`n+1-A060715(abs(1-n)+2)`
-/

namespace A376759.P8793691871984170942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A060715 (|1 - (n : ℤ)| + 2).toNat

end

end A376759.P8793691871984170942

namespace A376759

/-- `n+1-A060715(abs(1-n)+2)` -/
def P8793691871984170942.Spec : Prop :=
  ∀ n, P8793691871984170942.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P23194835447836409

`A307989(n+1)+C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A376759.P23194835447836409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307989 (n + 1) + (Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ)

end

end A376759.P23194835447836409

namespace A376759

/-- `A307989(n+1)+C(C(2, ∑{e}[n+1, #]), 2)` -/
def P23194835447836409.Spec : Prop :=
  ∀ n, P23194835447836409.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P11967866361135459826

`A307912(n+1)+A057427(n)`
-/

namespace A376759.P11967866361135459826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307912 (n + 1) + A057427 n

end

end A376759.P11967866361135459826

namespace A376759

/-- `A307912(n+1)+A057427(n)` -/
def P11967866361135459826.Spec : Prop :=
  ∀ n, P11967866361135459826.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P9414613816952827796

`A307912(n+1)-A057428(n)`
-/

namespace A376759.P9414613816952827796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307912 (n + 1) - A057428 n

end

end A376759.P9414613816952827796

namespace A376759

/-- `A307912(n+1)-A057428(n)` -/
def P9414613816952827796.Spec : Prop :=
  ∀ n, P9414613816952827796.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P15097747175818777432

`A062298(n+1)+A060208(n+1)`
-/

namespace A376759.P15097747175818777432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (n + 1) + A060208 (n + 1)

end

end A376759.P15097747175818777432

namespace A376759

/-- `A062298(n+1)+A060208(n+1)` -/
def P15097747175818777432.Spec : Prop :=
  ∀ n, P15097747175818777432.a n = A376759 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15097747175818777432.correct : P15097747175818777432.Spec := by
  intro n
  simp only [A376759, Nat.add_sub_cancel, A376759.P15097747175818777432.a, A376759.P6507737170924248319.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A060208, A060208.P7183975736576041079.a, A062298, A062298.P8226643735375377344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376759

/-! ## A376759.P10484834963358883081

`A077150(n+1)+A051953(n+1)`
-/

namespace A376759.P10484834963358883081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077150 (n + 1) + A051953 (n + 1)

end

end A376759.P10484834963358883081

namespace A376759

/-- `A077150(n+1)+A051953(n+1)` -/
def P10484834963358883081.Spec : Prop :=
  ∀ n, P10484834963358883081.a n = A376759 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10484834963358883081.correct : P10484834963358883081.Spec := by
  intro n
  simp only [A376759, Nat.add_sub_cancel, A376759.P10484834963358883081.a, A376759.P6507737170924248319.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A051953, A051953.P11179276897610979764.a, A077150, A077150.P11374106053638200958.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376759

/-! ## A376759.P15600383288361085437

`A210469(n+1)+A000720(n+1)`
-/

namespace A376759.P15600383288361085437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210469 (n + 1) + A000720 (n + 1)

end

end A376759.P15600383288361085437

namespace A376759

/-- `A210469(n+1)+A000720(n+1)` -/
def P15600383288361085437.Spec : Prop :=
  ∀ n, P15600383288361085437.a n = A376759 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15600383288361085437.correct : P15600383288361085437.Spec := by
  intro n
  simp only [A376759, Nat.add_sub_cancel, A376759.P15600383288361085437.a, A376759.P6507737170924248319.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A210469, A210469.P5188979352257746080.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376759

/-! ## A376759.P5046558429086912975

`A307989(n+1)+A010051(n+1)`
-/

namespace A376759.P5046558429086912975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307989 (n + 1) + A010051 (n + 1)

end

end A376759.P5046558429086912975

namespace A376759

/-- `A307989(n+1)+A010051(n+1)` -/
def P5046558429086912975.Spec : Prop :=
  ∀ n, P5046558429086912975.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P1267594436939488005

`A014683(n+1)-A035250(n+1)`
-/

namespace A376759.P1267594436939488005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014683 (n + 1) - A035250 (n + 1)

end

end A376759.P1267594436939488005

namespace A376759

/-- `A014683(n+1)-A035250(n+1)` -/
def P1267594436939488005.Spec : Prop :=
  ∀ n, P1267594436939488005.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P9489038228862894016

`A065896(n+1)-A065855(n+1)`
-/

namespace A376759.P9489038228862894016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065896 (n + 1) - A065855 (n + 1)

end

end A376759.P9489038228862894016

namespace A376759

/-- `A065896(n+1)-A065855(n+1)` -/
def P9489038228862894016.Spec : Prop :=
  ∀ n, P9489038228862894016.a n = A376759 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9489038228862894016.correct : P9489038228862894016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376759] [A376759.P9489038228862894016.a, A376759.P6507737170924248319.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A065855, A065855.P16805213270251966039.a, A065896, A065896.P6289324140051326496.a, A062298, A062298.P8226643735375377344.a]

end A376759

/-! ## A376759.P3023950903422995494

`A075084(n+1)-A066247(n+1)`
-/

namespace A376759.P3023950903422995494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075084 (n + 1) - A066247 (n + 1)

end

end A376759.P3023950903422995494

namespace A376759

/-- `A075084(n+1)-A066247(n+1)` -/
def P3023950903422995494.Spec : Prop :=
  ∀ n, P3023950903422995494.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P9242156254551373172

`A057427(n)-A060715(n+1)+n`
-/

namespace A376759.P9242156254551373172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n - A060715 (n + 1) + (n : ℤ)

end

end A376759.P9242156254551373172

namespace A376759

/-- `A057427(n)-A060715(n+1)+n` -/
def P9242156254551373172.Spec : Prop :=
  ∀ n, P9242156254551373172.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P228011808413194996

`n-(A060715(n+1)+A057428(n))`
-/

namespace A376759.P228011808413194996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A060715 (n + 1) + A057428 n)

end

end A376759.P228011808413194996

namespace A376759

/-- `n-(A060715(n+1)+A057428(n))` -/
def P228011808413194996.Spec : Prop :=
  ∀ n, P228011808413194996.a n = A376759 (n + 1)

end A376759

/-! ## A376759.P13142182093062346374

`A307912(n+1)+n/A028310(n)`
-/

namespace A376759.P13142182093062346374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307912 (n + 1) : ℚ) + (n : ℚ) / (A028310 n : ℚ)

end

end A376759.P13142182093062346374

namespace A376759

/-- `A307912(n+1)+n/A028310(n)` -/
def P13142182093062346374.Spec : Prop :=
  ∀ n, P13142182093062346374.a n = (A376759 (n + 1) : ℚ)

end A376759

/-!
# A376760: Let c(n) = A002808(n) denote the n-th composite number; a(n) = number of composite numbers c with c(n) <= c <= 2*c(n).

The programs for A376760, the canonical program `A376760.P3377594604691721728` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376760 has offset 1).

The definition of A376760 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376760.P3377594604691721728

`2*A002808(n+1)-A000720(2*A002808(n+1))-(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A376760

/-- `2*A002808(n+1)-A000720(2*A002808(n+1))-(n+1)` -/
def P3377594604691721728.Spec : Prop :=
  ∀ n, P3377594604691721728.a n = A376760 (n + 1)

theorem P3377594604691721728.correct : P3377594604691721728.Spec := by
  intro n
  simp only [A376760, Nat.add_sub_cancel]

end A376760

/-! ## A376760.P3296357125516256446

`A075084(A002808(1+n))`
-/

namespace A376760.P3296357125516256446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075084 (A002808 (1 + n)).toNat

end

end A376760.P3296357125516256446

namespace A376760

/-- `A075084(A002808(1+n))` -/
def P3296357125516256446.Spec : Prop :=
  ∀ n, P3296357125516256446.a n = A376760 (n + 1)

end A376760

/-! ## A376760.P17498676553931852560

`A376759(A002808(n+1))+1`
-/

namespace A376760.P17498676553931852560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376759 (A002808 (n + 1)).toNat + 1

end

end A376760.P17498676553931852560

namespace A376760

/-- `A376759(A002808(n+1))+1` -/
def P17498676553931852560.Spec : Prop :=
  ∀ n, P17498676553931852560.a n = A376760 (n + 1)

end A376760

/-! ## A376760.P11774145904099125419

`A079696(n+1)-A376761(n+1)`
-/

namespace A376760.P11774145904099125419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1) - A376761 (n + 1)

end

end A376760.P11774145904099125419

namespace A376760

/-- `A079696(n+1)-A376761(n+1)` -/
def P11774145904099125419.Spec : Prop :=
  ∀ n, P11774145904099125419.a n = A376760 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11774145904099125419.correct : P11774145904099125419.Spec := by
  intro n
  simp only [A376760, Nat.add_sub_cancel, A376760.P11774145904099125419.a, A376760.P3377594604691721728.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A079696, A079696.P2621453534582977077.a, A376761, A376761.P13913482911145713931.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376760

/-!
# A376761: Number of primes between the n-th composite number c(n) and 2*c(n).

The programs for A376761, the canonical program `A376761.P13913482911145713931` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376761 has offset 1).

The definition of A376761 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376761.P13913482911145713931

`A000720(2*A002808(n+1))-A002808(n+1)+n+1+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A376761

/-- `A000720(2*A002808(n+1))-A002808(n+1)+n+1+1` -/
def P13913482911145713931.Spec : Prop :=
  ∀ n, P13913482911145713931.a n = A376761 (n + 1)

theorem P13913482911145713931.correct : P13913482911145713931.Spec := by
  intro n
  simp only [A376761, Nat.add_sub_cancel]

end A376761

/-! ## A376761.P7080366196969912127

`A035250(A002808(1+n))`
-/

namespace A376761.P7080366196969912127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035250 (A002808 (1 + n)).toNat

end

end A376761.P7080366196969912127

namespace A376761

/-- `A035250(A002808(1+n))` -/
def P7080366196969912127.Spec : Prop :=
  ∀ n, P7080366196969912127.a n = A376761 (n + 1)

end A376761

/-! ## A376761.P4207927742041094915

`A060715(A002808(n+1))`
-/

namespace A376761.P4207927742041094915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A002808 (n + 1)).toNat

end

end A376761.P4207927742041094915

namespace A376761

/-- `A060715(A002808(n+1))` -/
def P4207927742041094915.Spec : Prop :=
  ∀ n, P4207927742041094915.a n = A376761 (n + 1)

end A376761

/-! ## A376761.P12761180866842732942

`A056171(A282671(n+1))`
-/

namespace A376761.P12761180866842732942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (A282671 (n + 1)).toNat

end

end A376761.P12761180866842732942

namespace A376761

/-- `A056171(A282671(n+1))` -/
def P12761180866842732942.Spec : Prop :=
  ∀ n, P12761180866842732942.a n = A376761 (n + 1)

end A376761

/-! ## A376761.P17775346197125121234

`A079696(n+1)-A376760(n+1)`
-/

namespace A376761.P17775346197125121234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1) - A376760 (n + 1)

end

end A376761.P17775346197125121234

namespace A376761

/-- `A079696(n+1)-A376760(n+1)` -/
def P17775346197125121234.Spec : Prop :=
  ∀ n, P17775346197125121234.a n = A376761 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17775346197125121234.correct : P17775346197125121234.Spec := by
  intro n
  simp only [A376761, Nat.add_sub_cancel, A376761.P17775346197125121234.a, A376761.P13913482911145713931.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A079696, A079696.P2621453534582977077.a, A376760, A376760.P3377594604691721728.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376761

/-! ## A376761.P13674052709178488879

`A000720(2*A002808(n+1))-A002808(n+1)+n+2`
-/

namespace A376761.P13674052709178488879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * A002808 (n + 1)).toNat - A002808 (n + 1) + (n + 2 : ℤ)

end

end A376761.P13674052709178488879

namespace A376761

/-- `A000720(2*A002808(n+1))-A002808(n+1)+n+2` -/
def P13674052709178488879.Spec : Prop :=
  ∀ n, P13674052709178488879.a n = A376761 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13674052709178488879.correct : P13674052709178488879.Spec := by
  intro n
  simp only [A376761, Nat.add_sub_cancel, A376761.P13674052709178488879.a, A376761.P13913482911145713931.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A376761

/-! ## A376761.P8696224454261722585

`A108954(A018252(n+2))`
-/

namespace A376761.P8696224454261722585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A018252 (n + 2)).toNat

end

end A376761.P8696224454261722585

namespace A376761

/-- `A108954(A018252(n+2))` -/
def P8696224454261722585.Spec : Prop :=
  ∀ n, P8696224454261722585.a n = A376761 (n + 1)

end A376761

/-! ## A376761.P3082644299613771217

`A294108(A139270(n+2))`
-/

namespace A376761.P3082644299613771217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294108 (A139270 (n + 2)).toNat

end

end A376761.P3082644299613771217

namespace A376761

/-- `A294108(A139270(n+2))` -/
def P3082644299613771217.Spec : Prop :=
  ∀ n, P3082644299613771217.a n = A376761 (n + 1)

end A376761

/-!
# A376762: Number of composite numbers c in the range prime(n) < c <= 2*prime(n+1).

The programs for A376762, the canonical program `A376762.P14200299004774236761` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376762 has offset 1).

The definition of A376762 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376762.P14200299004774236761

`A210497(n+1)-A020900(n+2)+n+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A376762

/-- `A210497(n+1)-A020900(n+2)+n+1` -/
def P14200299004774236761.Spec : Prop :=
  ∀ n, P14200299004774236761.a n = A376762 (n + 1)

theorem P14200299004774236761.correct : P14200299004774236761.Spec := by
  intro n
  simp only [A376762, Nat.add_sub_cancel]

end A376762

/-! ## A376762.P13533528476736754504

`n+1-A000040(n+1)+2*A000040(n+2)-A000720(2*A000040(n+2))`
-/

namespace A376762.P13533528476736754504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000040 (n + 1) + 2 * A000040 (n + 2) - A000720 (2 * A000040 (n + 2)).toNat

end

end A376762.P13533528476736754504

namespace A376762

/-- `n+1-A000040(n+1)+2*A000040(n+2)-A000720(2*A000040(n+2))` -/
def P13533528476736754504.Spec : Prop :=
  ∀ n, P13533528476736754504.a n = A376762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13533528476736754504.correct : P13533528476736754504.Spec := by
  intro n
  simp only [A376762, Nat.add_sub_cancel, A376762.P13533528476736754504.a, A376762.P14200299004774236761.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020900, A020900.P12967914466540950521.a, A210497, A210497.P11511747503835237208.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376762

/-! ## A376762.P8361103183650995247

`A246514(n+2)+A001223(n+1)`
-/

namespace A376762.P8361103183650995247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246514 (n + 2) + A001223 (n + 1)

end

end A376762.P8361103183650995247

namespace A376762

/-- `A246514(n+2)+A001223(n+1)` -/
def P8361103183650995247.Spec : Prop :=
  ∀ n, P8361103183650995247.a n = A376762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8361103183650995247.correct : P8361103183650995247.Spec := by
  intro n
  simp only [A376762, Nat.add_sub_cancel, A376762.P8361103183650995247.a, A376762.P14200299004774236761.a, A001223, A001223.P5034056745985311719.a, A020900, A020900.P12967914466540950521.a, A210497, A210497.P11511747503835237208.a, A246514, A246514.P626080667968607195.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376762

/-! ## A376762.P9848913095660404587

`A120632(n+2)-A000040(n+1)`
-/

namespace A376762.P9848913095660404587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120632 (n + 2) - A000040 (n + 1)

end

end A376762.P9848913095660404587

namespace A376762

/-- `A120632(n+2)-A000040(n+1)` -/
def P9848913095660404587.Spec : Prop :=
  ∀ n, P9848913095660404587.a n = A376762 (n + 1)

end A376762

/-! ## A376762.P3803688286377276679

`A120632(n+2)-A008578(n+2)`
-/

namespace A376762.P3803688286377276679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120632 (n + 2) - A008578 (n + 2)

end

end A376762.P3803688286377276679

namespace A376762

/-- `A120632(n+2)-A008578(n+2)` -/
def P3803688286377276679.Spec : Prop :=
  ∀ n, P3803688286377276679.a n = A376762 (n + 1)

end A376762

/-! ## A376762.P8536993426985258014

`A246514(n+2)+Δ[A000040(n+1)]`
-/

namespace A376762.P8536993426985258014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246514 (n + 2) + (f1 (n + 1) - f1 n)

end

end A376762.P8536993426985258014

namespace A376762

/-- `A246514(n+2)+Δ[A000040(n+1)]` -/
def P8536993426985258014.Spec : Prop :=
  ∀ n, P8536993426985258014.a n = A376762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8536993426985258014.correct : P8536993426985258014.Spec := by
  intro n
  simp only [A376762, Nat.add_sub_cancel, A376762.P8536993426985258014.f1, A376762.P8536993426985258014.a, A376762.P14200299004774236761.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020900, A020900.P12967914466540950521.a, A210497, A210497.P11511747503835237208.a, A246514, A246514.P626080667968607195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376762

/-! ## A376762.P13913158386689031958

`A000040(n+2)+A246514(n+2)-A000040(n+1)`
-/

namespace A376762.P13913158386689031958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) + (A246514 (n + 2) - A000040 (n + 1))

end

end A376762.P13913158386689031958

namespace A376762

/-- `A000040(n+2)+A246514(n+2)-A000040(n+1)` -/
def P13913158386689031958.Spec : Prop :=
  ∀ n, P13913158386689031958.a n = A376762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13913158386689031958.correct : P13913158386689031958.Spec := by
  intro n
  simp only [A376762, Nat.add_sub_cancel, A376762.P13913158386689031958.a, A376762.P14200299004774236761.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020900, A020900.P12967914466540950521.a, A210497, A210497.P11511747503835237208.a, A246514, A246514.P626080667968607195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A376762

/-! ## A376762.P12996653712396975305

`A120632(n+2)-record[A006530(n+2)]`
-/

namespace A376762.P12996653712396975305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120632 (n + 2) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376762.P12996653712396975305

namespace A376762

/-- `A120632(n+2)-record[A006530(n+2)]` -/
def P12996653712396975305.Spec : Prop :=
  ∀ n, P12996653712396975305.a n = A376762 (n + 1)

end A376762

/-! ## A376762.P16345701852959983095

`A112988(n+2)-1-A000040(n+1)`
-/

namespace A376762.P16345701852959983095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112988 (n + 2) - 1 - A000040 (n + 1)

end

end A376762.P16345701852959983095

namespace A376762

/-- `A112988(n+2)-1-A000040(n+1)` -/
def P16345701852959983095.Spec : Prop :=
  ∀ n, P16345701852959983095.a n = A376762 (n + 1)

end A376762

/-!
# A376763: Length of n-th run of composite numbers in A376198.

The programs for A376763, there is no canonical definition to state claims against.
-/

/-! ## A376763.P6924296254454590824

`A376764(n+2)-A376754(n+2)`
-/

namespace A376763.P6924296254454590824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376764 (n + 2) - A376754 (n + 2)

end

end A376763.P6924296254454590824

/-! ## A376763.P11863884029036158141

`Δ[A376750(n+1)]-A376754(n+1)`
-/

namespace A376763.P11863884029036158141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A376754 (n + 1)

end

end A376763.P11863884029036158141

/-! ## A376763.P16813038516142811739

`A376750(n+2)-(A376752(n+1)+1)`
-/

namespace A376763.P16813038516142811739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 2) - (A376752 (n + 1) + 1)

end

end A376763.P16813038516142811739

/-! ## A376763.P18170863155338141269

`A376750(n+2)-(A376754(n+1)+A376750(n+1))`
-/

namespace A376763.P18170863155338141269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376750 (n + 2) - (A376754 (n + 1) + A376750 (n + 1))

end

end A376763.P18170863155338141269

/-! ## A376763.P1868282175413172618

`A376752(n+2)-(A376754(n+2)+A376752(n+1))`
-/

namespace A376763.P1868282175413172618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376752 (n + 2) - (A376754 (n + 2) + A376752 (n + 1))

end

end A376763.P1868282175413172618

/-!
# A376764: Length of n-th region in A376198.

The programs for A376764, there is no canonical definition to state claims against.
-/

/-! ## A376764.P16288660762342377010

`A003019(n+3)+record[A060027(3*n)]`
-/

namespace A376764.P16288660762342377010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060027 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003019 (n + 3) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376764.P16288660762342377010

/-! ## A376764.P17868866847826665560

`A175127(A011782(n+2))-∑{d}[n+1, (#%3)%2]`
-/

namespace A376764.P17868866847826665560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175127 (A011782 (n + 2)).toNat - ((∑ d ∈ Nat.divisors (f1 n), d % 3 % 2 : ℕ) : ℤ)

end

end A376764.P17868866847826665560

/-!
# A376765: a(n) = (1/2)*Sum_{k=0..n} n^binomial(n,k).

The programs for A376765, the canonical program `A376765.P13384293895521910366` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376765 has offset 0).

The definition of A376765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376765.P13384293895521910366

`1/2*∑{#}[n, n^C(n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376765

/-- `1/2*∑{#}[n, n^C(n, #)]` -/
def P13384293895521910366.Spec : Prop :=
  ∀ n, P13384293895521910366.a n = (A376765 n : ℚ)

end A376765

/-! ## A376765.P2749980934419739410

`∑{#}[n, #*n^(C(n, #)-1)]`
-/

namespace A376765.P2749980934419739410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℚ) * (n : ℚ) ^ ((Nat.choose n k : ℤ) - 1 : ℤ)

end

end A376765.P2749980934419739410

namespace A376765

/-- `∑{#}[n, #*n^(C(n, #)-1)]` -/
def P2749980934419739410.Spec : Prop :=
  ∀ n, P2749980934419739410.a n = (A376765 n : ℚ)

end A376765

/-!
# A376766: a(n) = 1 + Sum_{k=1..n, j=1..k} binomial(n,k)*binomial(n,j)*|Stirling_1(k,j)|*j!.

The programs for A376766, there is no canonical definition to state claims against.
-/

/-! ## A376766.P462073285571212585

`A350127(2*(n+1)^n)`
-/

namespace A376766.P462073285571212585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350127 (2 * (n + 1) ^ n)

end

end A376766.P462073285571212585

/-!
# A376767: a(1) = 1; thereafter, a(n) = c*a(n-1)^2 + a(n-1), where c=4 if n is even, c=2 if n is odd.

The programs for A376767, there is no canonical definition to state claims against.
-/

/-! ## A376767.P9638648472848013027

`(4/gcd(2, n)*a(n-1)+1)*a(n-1)` with `a(0)=1`
-/

namespace A376767.P9638648472848013027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 / (Nat.gcd 2 n : ℚ) * a (n - 1) + 1) * a (n - 1)

end

end A376767.P9638648472848013027

/-!
# A376768: a(1) = 2; thereafter, a(n) = c*A376767(n-1) + 1, where c=4 if n is even, c=2 if n is odd.

The programs for A376768, the canonical program `A376768.P13967581828836165332` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376768 has offset 1).

The definition of A376768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376768.P13967581828836165332

`1+a(n-1)*a(n-2)*(a(n-2)-1)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376768

/-- `1+a(n-1)*a(n-2)*(a(n-2)-1)` -/
def P13967581828836165332.Spec : Prop :=
  ∀ n, P13967581828836165332.a n = A376768 (n + 1)

theorem P13967581828836165332.correct : P13967581828836165332.Spec := by
  intro n
  simp only [A376768, Nat.add_sub_cancel]

end A376768

/-! ## A376768.P6721245971417852176

`(a(n-2)²-a(n-2))*a(n-1)+1` with `a(0)=2, a(1)=5`
-/

namespace A376768.P6721245971417852176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  (a (n - 2) ^ 2 - a (n - 2)) * a (n - 1) + 1

end

end A376768.P6721245971417852176

namespace A376768

/-- `(a(n-2)²-a(n-2))*a(n-1)+1` -/
def P6721245971417852176.Spec : Prop :=
  ∀ n, P6721245971417852176.a n = A376768 (n + 1)

end A376768

/-!
# A376769: a(n) = digitsum of A302656(n).

The programs for A376769, there is no canonical definition to state claims against.
-/

/-! ## A376769.P5421410597942045209

`∑{digits}[A302656(1+n), #]`
-/

namespace A376769.P5421410597942045209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A376769.P5421410597942045209

/-! ## A376769.P156591913061378903

`A007953(A302656(1+n))`
-/

namespace A376769.P156591913061378903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A302656 (1 + n)).toNat

end

end A376769.P156591913061378903

/-!
# A376770: a(n) = digitsum of A376769(n).

The programs for A376770, there is no canonical definition to state claims against.
-/

/-! ## A376770.P12536421089909838965

`∑{digits}[A376769(1+n), #]`
-/

namespace A376770.P12536421089909838965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A376770.P12536421089909838965

/-! ## A376770.P1170106708654461363

`A007953(A376769(1+n))`
-/

namespace A376770.P1170106708654461363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A376769 (1 + n)).toNat

end

end A376770.P1170106708654461363

/-! ## A376770.P15893222783102109539

`A169805(A376769(n+1))/2`
-/

namespace A376770.P15893222783102109539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169805 (A376769 (n + 1)).toNat : ℚ) / 2

end

end A376770.P15893222783102109539

/-! ## A376770.P5879573216818933776

`∑{digits}[∑{digits}[A302656(n+1), #], #]`
-/

namespace A376770.P5879573216818933776
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A376770.P5879573216818933776

/-! ## A376770.P11352531394320621658

`A376769(A376772(A376769(n+1)))`
-/

namespace A376770.P11352531394320621658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (A376772 (A376769 (n + 1)).toNat).toNat

end

end A376770.P11352531394320621658

/-!
# A376772: Index where n appears in A302656, or -1 if n does not appear there.

The programs for A376772, there is no canonical definition to state claims against.
-/

/-! ## A376772.P5970344042378303635

`fo[A302656(n+1)-1]+1`
-/

namespace A376772.P5970344042378303635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A376772.P5970344042378303635

/-! ## A376772.P16429536342300804232

`lt[A302656(n+1), 15]+1`
-/

namespace A376772.P16429536342300804232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  15

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A376772.P16429536342300804232

/-! ## A376772.P9086835032679227206

`A376773(A077168(n))`
-/

namespace A376772.P9086835032679227206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376773 (A077168 n).toNat

end

end A376772.P9086835032679227206

/-!
# A376773: Records in A376772.

The programs for A376773, there is no canonical definition to state claims against.
-/

/-! ## A376773.P7352543218841097876

`record[A376772(1+n)]`
-/

namespace A376773.P7352543218841097876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376772 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376773.P7352543218841097876

/-! ## A376773.P12475519896762208285

`A376772(A376774(n+1))`
-/

namespace A376773.P12475519896762208285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376772 (A376774 (n + 1)).toNat

end

end A376773.P12475519896762208285

/-!
# A376774: Indices of records in A376772.

The programs for A376774, there is no canonical definition to state claims against.
-/

/-! ## A376774.P5625384397341319643

`A302656(A376773(n+1))`
-/

namespace A376774.P5625384397341319643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302656 (A376773 (n + 1)).toNat

end

end A376774.P5625384397341319643

/-!
# A376775: a(n) = digitsum of A376773(n).

The programs for A376775, there is no canonical definition to state claims against.
-/

/-! ## A376775.P2992173774648490474

`∑{digits}[A376773(n+1), #]`
-/

namespace A376775.P2992173774648490474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376773 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A376775.P2992173774648490474

/-! ## A376775.P7944317194681449125

`∑{digits}[record[A376772(n+1)], #]`
-/

namespace A376775.P7944317194681449125
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376772 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A376775.P7944317194681449125

/-! ## A376775.P5945483957919459458

`A007953(A376773(n+1))`
-/

namespace A376775.P5945483957919459458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A376773 (n + 1)).toNat

end

end A376775.P5945483957919459458

/-! ## A376775.P8601216503590218443

`∑{digits}[A376772(A376774(n+1)), #]`
-/

namespace A376775.P8601216503590218443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376772 (A376774 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A376775.P8601216503590218443

/-! ## A376775.P11536658281110078545

`A376769(A376772(A376773(A376772(A302656(n+1)))))`
-/

namespace A376775.P11536658281110078545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376769 (A376772 (A376773 (A376772 (A302656 (n + 1)).toNat).toNat).toNat).toNat

end

end A376775.P11536658281110078545

/-!
# A376776: Position of prime(n) in A302656, or -1 if prime(n) does not appear in A302656.

The programs for A376776, there is no canonical definition to state claims against.
-/

/-! ## A376776.P71827684205930730

`A376772(Δ[A007504(n)])`
-/

namespace A376776.P71827684205930730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376772 (f1 (n + 1) - f1 n).toNat

end

end A376776.P71827684205930730

/-!
# A376777: a(n) = Sum_{k=0..n} tan(k*Pi/(1+2*n))^(2*n).

The programs for A376777, there is no canonical definition to state claims against.
-/

/-! ## A376777.P6736418355636895337

`A377657(∑[4*n])`
-/

namespace A376777.P6736418355636895337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377657 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376777.P6736418355636895337

/-!
# A376778: a(n) = (32*n^4 + 80*n^3 + 40*n^2 - 20*n + 3)*(2*n + 1)*n/15.

The programs for A376778, the canonical program `A376778.P5136028725953365497` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376778 has offset 0).

The definition of A376778 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A376778.anchor (n : ℕ) : (A376778 n : ℚ) = (((32 * n ^ 4 + 80 * n ^ 3 + 40 * n ^ 2 : ℤ) - (20 * n : ℤ) + 3) * (2 * n + 1 : ℤ) * (n : ℤ) : ℚ) / 15` in `Proof.A376.A376778`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376778.P15152202325387785946

`n*(32*(2*n*(n+3)+5)*n^3-14*n+3)/15`
-/

namespace A376778.P15152202325387785946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((32 * (2 * n * (n + 3) + 5) * n ^ 3 : ℤ) - (14 * n : ℤ) + 3) : ℚ) / 15

end

end A376778.P15152202325387785946

namespace A376778

/-- `n*(32*(2*n*(n+3)+5)*n^3-14*n+3)/15` -/
def P15152202325387785946.Spec : Prop :=
  ∀ n, P15152202325387785946.a n = (A376778 n : ℚ)

end A376778

/-! ## A376778.P5136028725953365497

`(32*n^4+80*n^3+40*n²-20*n+3)*(2*n+1)*n/15`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376778

/-- `(32*n^4+80*n^3+40*n²-20*n+3)*(2*n+1)*n/15` -/
def P5136028725953365497.Spec : Prop :=
  ∀ n, P5136028725953365497.a n = (A376778 n : ℚ)

end A376778

/-! ## A376778.P14219273743375256766

`A377657(A020739(2*n)+∑[n])`
-/

namespace A376778.P14219273743375256766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377657 (A020739 (2 * n) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A376778.P14219273743375256766

namespace A376778

/-- `A377657(A020739(2*n)+∑[n])` -/
def P14219273743375256766.Spec : Prop :=
  ∀ n, P14219273743375256766.a n = A376778 n

end A376778

/-!
# A376779: The terms of A329447 sorted into increasing order.

The programs for A376779, there is no canonical definition to state claims against.
-/

/-! ## A376779.P13859703443969698286

`eq[1, char[A329447(n)]]`
-/

namespace A376779.P13859703443969698286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329447 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376779.P13859703443969698286

/-! ## A376779.P5836981908696642664

`comp[A000027(comp[A329447(n)])]`
-/

namespace A376779.P5836981908696642664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329447 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A376779.P5836981908696642664

/-! ## A376779.P11286878367579432233

`comp[A317945(comp[A329447(n)])]`
-/

namespace A376779.P11286878367579432233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329447 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317945 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A376779.P11286878367579432233

/-! ## A376779.P576397978254246170

`eq[A017887(n), A017887(A283001(n))]`
-/

namespace A376779.P576397978254246170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017887 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017887 (A283001 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376779.P576397978254246170

/-! ## A376779.P7717922178673090146

`eq[A054054(A004086(n)), A059995(n)]`
-/

namespace A376779.P7717922178673090146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 (A004086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376779.P7717922178673090146

/-! ## A376779.P4648586810588177093

`eq[A261914(A342851(n+1)), A262087(n)]`
-/

namespace A376779.P4648586810588177093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261914 (A342851 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262087 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376779.P4648586810588177093

/-!
# A376780: Triangular table read by rows: T(n,k) is the minimum number of minimal forbidden subgraphs of a graph with n vertices and k edges, n >= 1, 0 <= k <= n*(n-1)/2.

The programs for A376780, there is no canonical definition to state claims against.
-/

/-! ## A376780.P18257452497062784524

`A262750(eq[1, A363943(n+1)])`
-/

namespace A376780.P18257452497062784524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363943 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262750 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A376780.P18257452497062784524

/-! ## A376780.P3381594292928646934

`A001221(A317533(3*n+4)+A116406(n))`
-/

namespace A376780.P3381594292928646934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A317533 (3 * n + 4) + A116406 n).toNat

end

end A376780.P3381594292928646934

/-! ## A376780.P11532299237285936980

`A355532(A352490(n+2))`
-/

namespace A376780.P11532299237285936980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355532 (A352490 (n + 2)).toNat

end

end A376780.P11532299237285936980

/-! ## A376780.P5586034753941923683

`A353929(A353852(n)+A128564(n))`
-/

namespace A376780.P5586034753941923683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353929 (A353852 n + A128564 n).toNat

end

end A376780.P5586034753941923683

/-! ## A376780.P9441541017064805700

`A337772(A396959(n+1))`
-/

namespace A376780.P9441541017064805700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337772 (A396959 (n + 1)).toNat

end

end A376780.P9441541017064805700

/-!
# A376783: Expansion of 1/sqrt((1 - x^2 - x^5)^2 - 4*x^7).

The programs for A376783, there is no canonical definition to state claims against.
-/

/-! ## A376783.P9041950834885006071

`A143619(n+2)^A001142(A353398(n))`
-/

namespace A376783.P9041950834885006071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143619 (n + 2) : ℚ) ^ (A001142 (A353398 n).toNat : ℤ)

end

end A376783.P9041950834885006071

/-! ## A376783.P4485648668153935872

`(A000120(A001333(n))-A173234(n))*A282971(n)`
-/

namespace A376783.P4485648668153935872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000120 (A001333 n).toNat - A173234 n) * A282971 n

end

end A376783.P4485648668153935872

/-! ## A376783.P8634900533072261099

`A282906(n)%A025019(A112493(n))*A282971(n)`
-/

namespace A376783.P8634900533072261099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A282906 n) (A025019 (A112493 n).toNat) * A282971 n

end

end A376783.P8634900533072261099

/-! ## A376783.P10862938493403993290

`(A287722(n+1)+A031346(A073452(n+1)))*A282971(n)`
-/

namespace A376783.P10862938493403993290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A287722 (n + 1) + A031346 (A073452 (n + 1)).toNat) * A282971 n

end

end A376783.P10862938493403993290

/-!
# A376784: Expansion of 1/sqrt((1 - x^3 - x^5)^2 - 4*x^8).

The programs for A376784, there is no canonical definition to state claims against.
-/

/-! ## A376784.P11198236478958296822

`A052920(n)^A091221(A074097(n+1))`
-/

namespace A376784.P11198236478958296822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052920 n : ℚ) ^ (A091221 (A074097 (n + 1)).toNat : ℤ)

end

end A376784.P11198236478958296822

/-! ## A376784.P2810775541594408433

`A052920(n)^A036453(A001970(n))`
-/

namespace A376784.P2810775541594408433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052920 n : ℚ) ^ (A036453 (A001970 n).toNat : ℤ)

end

end A376784.P2810775541594408433

/-! ## A376784.P16066683531924016864

`A052920(n)^A064895(A011782(n))`
-/

namespace A376784.P16066683531924016864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052920 n : ℚ) ^ (A064895 (A011782 n).toNat : ℤ)

end

end A376784.P16066683531924016864

/-!
# A376785: Expansion of (1 + x - x^3)/((1 + x - x^3)^2 - 4*x).

The programs for A376785, the canonical program `A376785.P796211328411199630` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376785 has offset 0).

The definition of A376785 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^3)/(1-2x+x^2-2x^3-2x^4+x^6))` (program `A376785.P796211328411199630`, by `A376785.P796211328411199630.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376785.P796211328411199630

`ogf((1+x-x^3)/(1-2x+x^2-2x^3-2x^4+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376785

/-- `ogf((1+x-x^3)/(1-2x+x^2-2x^3-2x^4+x^6))` -/
def P796211328411199630.Spec : Prop :=
  ∀ n, P796211328411199630.a n = A376785 n

theorem P796211328411199630.correct : P796211328411199630.Spec := by
  intro n
  simp only [A376785]

end A376785

/-! ## A376785.P17487670704965843858

`2*a(n-1)-a(n-2)+2*a(n-3)+2*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=8, a(4)=19, a(5)=46`
-/

namespace A376785.P17487670704965843858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 8, 19, 46] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) + 2 * a (n - 4) - a (n - 6)

end

end A376785.P17487670704965843858

namespace A376785

/-- `2*a(n-1)-a(n-2)+2*a(n-3)+2*a(n-4)-a(n-6)` -/
def P17487670704965843858.Spec : Prop :=
  ∀ n, P17487670704965843858.a n = A376785 n

/-- Found by the tactic `generating_function`. -/
theorem P17487670704965843858.correct : P17487670704965843858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376785, Nat.add_sub_cancel, A376785.P17487670704965843858.a, A376785.P796211328411199630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376785

/-! ## A376785.P8359937235624005003

`∑{#}[floor(n/3), C(2*n-4*#+1, 2*#+1)]`
-/

namespace A376785.P8359937235624005003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (4 * k : ℤ) + 1).toNat (2 * k + 1)

end

end A376785.P8359937235624005003

namespace A376785

/-- `∑{#}[floor(n/3), C(2*n-4*#+1, 2*#+1)]` -/
def P8359937235624005003.Spec : Prop :=
  ∀ n, (P8359937235624005003.a n : ℤ) = A376785 n

end A376785

/-! ## A376785.P12899471260837899319

`A392541(2*n)`
-/

namespace A376785.P12899471260837899319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392541 (2 * n)

end

end A376785.P12899471260837899319

namespace A376785

/-- `A392541(2*n)` -/
def P12899471260837899319.Spec : Prop :=
  ∀ n, P12899471260837899319.a n = A376785 n

end A376785

/-! ## A376785.P911750307002815761

`record[A392541(n%12+n)]`
-/

namespace A376785.P911750307002815761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392541 (n % 12 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376785.P911750307002815761

namespace A376785

/-- `record[A392541(n%12+n)]` -/
def P911750307002815761.Spec : Prop :=
  ∀ n, P911750307002815761.a n = A376785 n

end A376785

/-! ## A376785.P11117202894289309717

`A375278(n)+A375278(n)-A376717(n)`
-/

namespace A376785.P11117202894289309717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375278 n + (A375278 n - A376717 n)

end

end A376785.P11117202894289309717

namespace A376785

/-- `A375278(n)+A375278(n)-A376717(n)` -/
def P11117202894289309717.Spec : Prop :=
  ∀ n, P11117202894289309717.a n = A376785 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11117202894289309717.correct : P11117202894289309717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376785, Nat.add_sub_cancel, A376785.P11117202894289309717.a, A376785.P796211328411199630.a, A375278, A375278.P12232262168327481561.a, A376717, A376717.P16612543795585595717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 0, 1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376785

/-! ## A376785.P11356035803391904598

`2*A375278(n)-A376717(n)`
-/

namespace A376785.P11356035803391904598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A375278 n - A376717 n

end

end A376785.P11356035803391904598

namespace A376785

/-- `2*A375278(n)-A376717(n)` -/
def P11356035803391904598.Spec : Prop :=
  ∀ n, P11356035803391904598.a n = A376785 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11356035803391904598.correct : P11356035803391904598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376785, Nat.add_sub_cancel, A376785.P11356035803391904598.a, A376785.P796211328411199630.a, A375278, A375278.P12232262168327481561.a, A376717, A376717.P16612543795585595717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 0, -1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 0, 1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 1, -2, -2, 0, 1] [1] [1, -2, 1, -2, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376785

/-! ## A376785.P3090215224386959693

`A289918(A000027(2*(n+2)))-A289918(Δ[n²])`
-/

namespace A376785.P3090215224386959693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289918 (A000027 (2 * (n + 2))).toNat - A289918 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A376785.P3090215224386959693

namespace A376785

/-- `A289918(A000027(2*(n+2)))-A289918(Δ[n²])` -/
def P3090215224386959693.Spec : Prop :=
  ∀ n, P3090215224386959693.a n = A376785 n

end A376785

/-! ## A376785.P2727451468402952030

`A005689(2*n+7)-A005689(2*(n+3))`
-/

namespace A376785.P2727451468402952030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005689 (2 * n + 7) - A005689 (2 * (n + 3))

end

end A376785.P2727451468402952030

namespace A376785

/-- `A005689(2*n+7)-A005689(2*(n+3))` -/
def P2727451468402952030.Spec : Prop :=
  ∀ n, P2727451468402952030.a n = A376785 n

end A376785

/-!
# A376786: Expansion of (1 + x - x^4)/((1 + x - x^4)^2 - 4*x).

The programs for A376786, the canonical program `A376786.P12441374873738585333` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376786 has offset 0).

The definition of A376786 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^4)/(1-2x+x^2-2x^4-2x^5+x^8))` (program `A376786.P12441374873738585333`, by `A376786.P12441374873738585333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376786.P12441374873738585333

`ogf((1+x-x^4)/(1-2x+x^2-2x^4-2x^5+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376786

/-- `ogf((1+x-x^4)/(1-2x+x^2-2x^4-2x^5+x^8))` -/
def P12441374873738585333.Spec : Prop :=
  ∀ n, P12441374873738585333.a n = A376786 n

theorem P12441374873738585333.correct : P12441374873738585333.Spec := by
  intro n
  simp only [A376786]

end A376786

/-! ## A376786.P7729539095759459376

`2*a(n-1)-a(n-2)+2*a(n-4)+2*a(n-5)-a(n-8)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=7, a(4)=10, a(5)=21, a(6)=48, a(7)=99`
-/

namespace A376786.P7729539095759459376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 7, 10, 21, 48, 99] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 4) + 2 * a (n - 5) - a (n - 8)

end

end A376786.P7729539095759459376

namespace A376786

/-- `2*a(n-1)-a(n-2)+2*a(n-4)+2*a(n-5)-a(n-8)` -/
def P7729539095759459376.Spec : Prop :=
  ∀ n, P7729539095759459376.a n = A376786 n

/-- Found by the tactic `generating_function`. -/
theorem P7729539095759459376.correct : P7729539095759459376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376786, Nat.add_sub_cancel, A376786.P7729539095759459376.a, A376786.P12441374873738585333.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376786

/-! ## A376786.P7749042187179655949

`∑{#}[floor(n/4), C(2*n-6*#+1, 2*#+1)]`
-/

namespace A376786.P7749042187179655949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (6 * k : ℤ) + 1).toNat (2 * k + 1)

end

end A376786.P7749042187179655949

namespace A376786

/-- `∑{#}[floor(n/4), C(2*n-6*#+1, 2*#+1)]` -/
def P7749042187179655949.Spec : Prop :=
  ∀ n, (P7749042187179655949.a n : ℤ) = A376786 n

end A376786

/-! ## A376786.P3272613717352657880

`A375283(n)+A375283(n)-A376718(n)`
-/

namespace A376786.P3272613717352657880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375283 n + (A375283 n - A376718 n)

end

end A376786.P3272613717352657880

namespace A376786

/-- `A375283(n)+A375283(n)-A376718(n)` -/
def P3272613717352657880.Spec : Prop :=
  ∀ n, P3272613717352657880.a n = A376786 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3272613717352657880.correct : P3272613717352657880.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376786, Nat.add_sub_cancel, A376786.P3272613717352657880.a, A376786.P12441374873738585333.a, A375283, A375283.P528870038181462920.a, A376718, A376718.P659353283662386952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376786

/-! ## A376786.P7142602391236268933

`2*A375283(n)-A376718(n)`
-/

namespace A376786.P7142602391236268933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A375283 n - A376718 n

end

end A376786.P7142602391236268933

namespace A376786

/-- `2*A375283(n)-A376718(n)` -/
def P7142602391236268933.Spec : Prop :=
  ∀ n, P7142602391236268933.a n = A376786 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7142602391236268933.correct : P7142602391236268933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376786, Nat.add_sub_cancel, A376786.P7142602391236268933.a, A376786.P12441374873738585333.a, A375283, A375283.P528870038181462920.a, A376718, A376718.P659353283662386952.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 1, 0, 0, -1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 0, 0, 1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] [1] [1, -2, 1, 0, -2, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376786

/-! ## A376786.P11645852715342422254

`A217838(2*n+1)-A217838(2*n)`
-/

namespace A376786.P11645852715342422254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217838 (2 * n + 1) - A217838 (2 * n)

end

end A376786.P11645852715342422254

namespace A376786

/-- `A217838(2*n+1)-A217838(2*n)` -/
def P11645852715342422254.Spec : Prop :=
  ∀ n, P11645852715342422254.a n = A376786 n

end A376786

/-!
# A376787: Expansion of (1 - x^2 + x^3)/((1 - x^2 + x^3)^2 - 4*x^3).

The programs for A376787, the canonical program `A376787.P2466816987609721850` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376787 has offset 0).

The definition of A376787 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2+x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` (program `A376787.P2466816987609721850`, by `A376787.P2466816987609721850.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376787.P2466816987609721850

`ogf((1-x^2+x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376787

/-- `ogf((1-x^2+x^3)/(1-2x^2-2x^3+x^4-2x^5+x^6))` -/
def P2466816987609721850.Spec : Prop :=
  ∀ n, P2466816987609721850.a n = A376787 n

theorem P2466816987609721850.correct : P2466816987609721850.Spec := by
  intro n
  simp only [A376787]

end A376787

/-! ## A376787.P17487761447693773097

`2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=3, a(4)=1, a(5)=10`
-/

namespace A376787.P17487761447693773097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 3, 1, 10] fun n a =>
  2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6)

end

end A376787.P17487761447693773097

namespace A376787

/-- `2*a(n-2)+2*a(n-3)-a(n-4)+2*a(n-5)-a(n-6)` -/
def P17487761447693773097.Spec : Prop :=
  ∀ n, P17487761447693773097.a n = A376787 n

/-- Found by the tactic `generating_function`. -/
theorem P17487761447693773097.correct : P17487761447693773097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376787, Nat.add_sub_cancel, A376787.P17487761447693773097.a, A376787.P2466816987609721850.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376787

/-! ## A376787.P11475659114395260699

`∑{#}[floor(n/2), C(2*#+1, 2*n-4*#)]`
-/

namespace A376787.P11475659114395260699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (4 * k : ℤ)).toNat

end

end A376787.P11475659114395260699

namespace A376787

/-- `∑{#}[floor(n/2), C(2*#+1, 2*n-4*#)]` -/
def P11475659114395260699.Spec : Prop :=
  ∀ n, (P11475659114395260699.a n : ℤ) = A376787 n

end A376787

/-! ## A376787.P662382048583904466

`A005251(n+2)-A376729(n+1)`
-/

namespace A376787.P662382048583904466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 (n + 2) - A376729 (n + 1)

end

end A376787.P662382048583904466

namespace A376787

/-- `A005251(n+2)-A376729(n+1)` -/
def P662382048583904466.Spec : Prop :=
  ∀ n, P662382048583904466.a n = A376787 n

end A376787

/-! ## A376787.P16597291124217662440

`A376723(n)+A376723(n)-A376726(n)`
-/

namespace A376787.P16597291124217662440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376723 n + (A376723 n - A376726 n)

end

end A376787.P16597291124217662440

namespace A376787

/-- `A376723(n)+A376723(n)-A376726(n)` -/
def P16597291124217662440.Spec : Prop :=
  ∀ n, P16597291124217662440.a n = A376787 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16597291124217662440.correct : P16597291124217662440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376787, Nat.add_sub_cancel, A376787.P16597291124217662440.a, A376787.P2466816987609721850.a, A376723, A376723.P16059863909557285142.a, A376726, A376726.P4018528814134552364.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376787

/-! ## A376787.P3426508347065073661

`2*A376723(n)-A376726(n)`
-/

namespace A376787.P3426508347065073661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A376723 n - A376726 n

end

end A376787.P3426508347065073661

namespace A376787

/-- `2*A376723(n)-A376726(n)` -/
def P3426508347065073661.Spec : Prop :=
  ∀ n, P3426508347065073661.a n = A376787 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3426508347065073661.correct : P3426508347065073661.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376787, Nat.add_sub_cancel, A376787.P3426508347065073661.a, A376787.P2466816987609721850.a, A376723, A376723.P16059863909557285142.a, A376726, A376726.P4018528814134552364.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -1, 1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, 1, -1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 0, -2, -2, 1, -2, 1] [1] [1, 0, -2, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376787

/-!
# A376788: Expansion of (1 - x^3 + x^4)/((1 - x^3 + x^4)^2 - 4*x^4).

The programs for A376788, the canonical program `A376788.P11024339075248225075` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376788 has offset 0).

The definition of A376788 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^3+x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` (program `A376788.P11024339075248225075`, by `A376788.P11024339075248225075.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A376788.P3039607991771596726

`2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=3, a(5)=0, a(6)=1, a(7)=10`
-/

namespace A376788.P3039607991771596726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 3, 0, 1, 10] fun n a =>
  2 * a (n - 3) + 2 * a (n - 4) - a (n - 6) + 2 * a (n - 7) - a (n - 8)

end

end A376788.P3039607991771596726

namespace A376788

/-- `2*a(n-3)+2*a(n-4)-a(n-6)+2*a(n-7)-a(n-8)` -/
def P3039607991771596726.Spec : Prop :=
  ∀ n, P3039607991771596726.a n = A376788 n

/-- Found by the tactic `generating_function`. -/
theorem P3039607991771596726.correct : P3039607991771596726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376788, Nat.add_sub_cancel, A376788.P3039607991771596726.a, A376788.P11024339075248225075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A376788

/-! ## A376788.P11024339075248225075

`ogf((1-x^3+x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376788

/-- `ogf((1-x^3+x^4)/(1-2x^3-2x^4+x^6-2x^7+x^8))` -/
def P11024339075248225075.Spec : Prop :=
  ∀ n, P11024339075248225075.a n = A376788 n

theorem P11024339075248225075.correct : P11024339075248225075.Spec := by
  intro n
  simp only [A376788]

end A376788

/-! ## A376788.P6248753582328046102

`∑{#}[floor(n/3), C(2*#+1, 2*n-6*#)]`
-/

namespace A376788.P6248753582328046102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (6 * k : ℤ)).toNat

end

end A376788.P6248753582328046102

namespace A376788

/-- `∑{#}[floor(n/3), C(2*#+1, 2*n-6*#)]` -/
def P6248753582328046102.Spec : Prop :=
  ∀ n, (P6248753582328046102.a n : ℤ) = A376788 n

end A376788

/-! ## A376788.P16024790898502186577

`A376724(n)+A376724(n)-A376727(n)`
-/

namespace A376788.P16024790898502186577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376724 n + (A376724 n - A376727 n)

end

end A376788.P16024790898502186577

namespace A376788

/-- `A376724(n)+A376724(n)-A376727(n)` -/
def P16024790898502186577.Spec : Prop :=
  ∀ n, P16024790898502186577.a n = A376788 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16024790898502186577.correct : P16024790898502186577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376788, Nat.add_sub_cancel, A376788.P16024790898502186577.a, A376788.P11024339075248225075.a, A376724, A376724.P13054619995178316927.a, A376727, A376727.P6760320787694754328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1, 1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376788

/-! ## A376788.P58009100179647102

`2*A376724(n)-A376727(n)`
-/

namespace A376788.P58009100179647102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A376724 n - A376727 n

end

end A376788.P58009100179647102

namespace A376788

/-- `2*A376724(n)-A376727(n)` -/
def P58009100179647102.Spec : Prop :=
  ∀ n, P58009100179647102.a n = A376788 n

/-- Found by the tactic `common_recurrence`. -/
theorem P58009100179647102.correct : P58009100179647102.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A376788, Nat.add_sub_cancel, A376788.P58009100179647102.a, A376788.P11024339075248225075.a, A376724, A376724.P13054619995178316927.a, A376727, A376727.P6760320787694754328.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, -1, 1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, 0, 1, -1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] [1] [1, 0, 0, -2, -2, 0, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A376788

/-!
# A376789: Table read by antidiagonals: T(n,k) is the number of Lyndon words of length k on the alphabet {0,1} whose prefix is the bitwise complement of the binary expansion of n with n >= 1 and k >= 1.

The programs for A376789, there is no canonical definition to state claims against.
-/

/-! ## A376789.P16642786806080592899

`C(A025581(n), A091972(A187829(n+1)))`
-/

namespace A376789.P16642786806080592899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n).toNat (A091972 (A187829 (n + 1)).toNat).toNat

end

end A376789.P16642786806080592899

/-! ## A376789.P18216975865038264284

`A183558(A003988(n+1)%A109420(3*n+4))`
-/

namespace A376789.P18216975865038264284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183558 (Int.tmod (A003988 (n + 1)) (A109420 (3 * n + 4))).toNat

end

end A376789.P18216975865038264284

/-! ## A376789.P10147275120371263214

`A216638(3*n+1)%A383800(A216620(n+2))`
-/

namespace A376789.P10147275120371263214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216638 (3 * n + 1)) (A383800 (A216620 (n + 2)).toNat)

end

end A376789.P10147275120371263214

/-! ## A376789.P3669205474203284158

`A321933(A070175(n))`
-/

namespace A376789.P3669205474203284158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321933 (A070175 n).toNat

end

end A376789.P3669205474203284158

/-! ## A376789.P4663600768450945033

`C(A025581(n), A001222(A002426(n)))`
-/

namespace A376789.P4663600768450945033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025581 n).toNat (A001222 (A002426 n).toNat).toNat

end

end A376789.P4663600768450945033

/-!
# A376791: Expansion of 1/sqrt((1 - x^3)^2 - 4*x).

The programs for A376791, the canonical program `A376791.P8034359384932340528` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376791 has offset 0).

The definition of A376791 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376791.P8034359384932340528

`∑{#}[floor(n/3), C(2*n-5*#, #)*C(2*n-6*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376791

/-- `∑{#}[floor(n/3), C(2*n-5*#, #)*C(2*n-6*#, n-3*#)]` -/
def P8034359384932340528.Spec : Prop :=
  ∀ n, (P8034359384932340528.a n : ℤ) = A376791 n

theorem P8034359384932340528.correct : P8034359384932340528.Spec := by
  intro n
  simp only [A376791]

end A376791

/-! ## A376791.P18015873177164669278

`A008621(A293606(n)+A026628(n+1))`
-/

namespace A376791.P18015873177164669278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A293606 n + A026628 (n + 1)).toNat

end

end A376791.P18015873177164669278

namespace A376791

/-- `A008621(A293606(n)+A026628(n+1))` -/
def P18015873177164669278.Spec : Prop :=
  ∀ n, P18015873177164669278.a n = A376791 n

end A376791

/-!
# A376792: Expansion of 1/sqrt((1 - x^4)^2 - 4*x).

The programs for A376792, the canonical program `A376792.P12925067480874840878` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376792 has offset 0).

The definition of A376792 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376792.P12925067480874840878

`∑{#}[floor(n/4), C(2*n-7*#, #)*C(2*n-8*#, n-4*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A376792

/-- `∑{#}[floor(n/4), C(2*n-7*#, #)*C(2*n-8*#, n-4*#)]` -/
def P12925067480874840878.Spec : Prop :=
  ∀ n, (P12925067480874840878.a n : ℤ) = A376792 n

theorem P12925067480874840878.correct : P12925067480874840878.Spec := by
  intro n
  simp only [A376792]

end A376792

/-! ## A376792.P6012935480091830659

`A006370(A360267(n)+A000984(n))`
-/

namespace A376792.P6012935480091830659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A360267 n + A000984 n).toNat

end

end A376792.P6012935480091830659

namespace A376792

/-- `A006370(A360267(n)+A000984(n))` -/
def P6012935480091830659.Spec : Prop :=
  ∀ n, P6012935480091830659.a n = A376792 n

end A376792

/-! ## A376792.P12545220525786476794

`A085062(A360267(n)+A000984(n))`
-/

namespace A376792.P12545220525786476794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085062 (A360267 n + A000984 n).toNat

end

end A376792.P12545220525786476794

namespace A376792

/-- `A085062(A360267(n)+A000984(n))` -/
def P12545220525786476794.Spec : Prop :=
  ∀ n, P12545220525786476794.a n = A376792 n

end A376792

/-! ## A376792.P7992156932486528393

`A174221(A360267(n)+A000984(n))`
-/

namespace A376792.P7992156932486528393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174221 (A360267 n + A000984 n).toNat

end

end A376792.P7992156932486528393

namespace A376792

/-- `A174221(A360267(n)+A000984(n))` -/
def P7992156932486528393.Spec : Prop :=
  ∀ n, P7992156932486528393.a n = A376792 n

end A376792

/-!
# A376797: Number of free rooted (or pointed) polycubes with n cells.

The programs for A376797, there is no canonical definition to state claims against.
-/

/-! ## A376797.P8629905144835993194

`A062490(A320175(n+1))`
-/

namespace A376797.P8629905144835993194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062490 (A320175 (n + 1)).toNat

end

end A376797.P8629905144835993194

/-! ## A376797.P12445593783470531313

`A006165(A001147(n)+A000337(n))`
-/

namespace A376797.P12445593783470531313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006165 (A001147 n + A000337 n).toNat

end

end A376797.P12445593783470531313

/-!
# A376798: Least number of inequivalent cells in a polycube with n cells.

The programs for A376798, there is no canonical definition to state claims against.
-/

/-! ## A376798.P10851109104621560465

`fp[n^3]-n%2`
-/

namespace A376798.P10851109104621560465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - ((n % 2 : ℕ) : ℤ)

end

end A376798.P10851109104621560465

/-! ## A376798.P29015427494196769

`fp[n^3]-and(1, n)`
-/

namespace A376798.P29015427494196769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - (Nat.land 1 n : ℤ)

end

end A376798.P29015427494196769

/-! ## A376798.P4005494341841062238

`ceil(n/7)+log2(gcd(2, n))`
-/

namespace A376798.P4005494341841062238
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (⌈(n : ℚ) / 7⌉ : ℝ) + Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A376798.P4005494341841062238

/-! ## A376798.P5483042131667249969

`ceil(char[2*n]+n/7)`
-/

namespace A376798.P5483042131667249969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + (n : ℚ) / 7⌉

end

end A376798.P5483042131667249969

/-! ## A376798.P16289032388606043318

`ceil(n/7)-and(1, n)+1`
-/

namespace A376798.P16289032388606043318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 7⌉ - (Nat.land 1 n : ℤ) + 1

end

end A376798.P16289032388606043318

