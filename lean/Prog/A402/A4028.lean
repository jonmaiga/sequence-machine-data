import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C010
import Seq.B000.C012
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C034
import Seq.B000.C041
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C001
import Seq.B008.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.unfold_grind_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A402801: Signature permutation of Catalan bijection: a(n) = A082357(A082357(n)).

The programs for A402801, there is no canonical definition to state claims against.
-/

/-! ## A402801.P8444587857578856024

`A082357(A082357(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402801.P8444587857578856024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082357 (A082357 n).toNat

end

end A402801.P8444587857578856024

/-! ## A402801.P2765375729735470976

`fo[A402802(n)]`
-/

namespace A402801.P2765375729735470976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402802 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402801.P2765375729735470976

/-! ## A402801.P13510243851934188339

`fo[A082358(A082358(n))]`
-/

namespace A402801.P13510243851934188339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082358 (A082358 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402801.P13510243851934188339

/-! ## A402801.P2718414962841476336

`A082355(A057163(A082355(A057163(n))))`
-/

namespace A402801.P2718414962841476336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082355 (A057163 (A082355 (A057163 n).toNat).toNat).toNat

end

end A402801.P2718414962841476336

/-!
# A402802: Signature permutation of Catalan bijection: a(n) = A082358(A082358(n)).

The programs for A402802, there is no canonical definition to state claims against.
-/

/-! ## A402802.P9107624742138514291

`A082358(A082358(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402802.P9107624742138514291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082358 (A082358 n).toNat

end

end A402802.P9107624742138514291

/-! ## A402802.P10576069888782495131

`fo[A402801(n)]`
-/

namespace A402802.P10576069888782495131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402801 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402802.P10576069888782495131

/-! ## A402802.P17822774305314724356

`fo[A082357(A082357(n))]`
-/

namespace A402802.P17822774305314724356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082357 (A082357 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402802.P17822774305314724356

/-! ## A402802.P8850907029986504509

`A057163(A082356(A057163(A082356(n))))`
-/

namespace A402802.P8850907029986504509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A082356 (A057163 (A082356 n).toNat).toNat).toNat

end

end A402802.P8850907029986504509

/-!
# A402805: a(n) = A051903(A276085(n)), where A051903 is the maximum exponent in the prime factorization, and A276085 is fully additive with a(p) = p#/p.

The programs for A402805, the canonical program `A402805.P6772287638507004327` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402805 has offset 2).

The definition of A402805 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1080 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402805.P6772287638507004327

`A051903(n+2)-A402806(n+2)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A402805

/-- `A051903(n+2)-A402806(n+2)` -/
def P6772287638507004327.Spec : Prop :=
  ∀ n, P6772287638507004327.a n = A402805 (n + 2)

theorem P6772287638507004327.correct : P6772287638507004327.Spec := by
  intro n
  simp only [A402805, Nat.add_sub_cancel]

end A402805

/-!
# A402806: a(n) = A051903(n) - A051903(A276085(n)), where A051903 is the maximum exponent in the prime factorization, and A276085 is fully additive with a(p) = p#/p.

The programs for A402806, the canonical program `A402806.P11749377512286490027` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402806 has offset 2).

The definition of A402806 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, A276085, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402806.P2295464467535120794

`A051903(n+2)-A402805(n+2)`
-/

namespace A402806.P2295464467535120794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 2) - A402805 (n + 2)

end

end A402806.P2295464467535120794

namespace A402806

/-- `A051903(n+2)-A402805(n+2)` -/
def P2295464467535120794.Spec : Prop :=
  ∀ n, P2295464467535120794.a n = A402806 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P2295464467535120794.correct : P2295464467535120794.Spec := by
  sequence_tactic Tactics.unfold_references [A402806] [A402806.P2295464467535120794.a, A402806.P11749377512286490027.a] [A051903, A051903.P2322391309586276104.a, A276085, A276085.P15454204715786806768.a, A402805, A402805.P6772287638507004327.a, A002110, A002110.P13704446489392701398.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A067029, A067029.P8935409760018782162.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a] {features := ["choose"]}

end A402806

/-! ## A402806.P11749377512286490027

`A051903(n+2)-A051903(A276085(n+2))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402806

/-- `A051903(n+2)-A051903(A276085(n+2))` -/
def P11749377512286490027.Spec : Prop :=
  ∀ n, P11749377512286490027.a n = A402806 (n + 2)

theorem P11749377512286490027.correct : P11749377512286490027.Spec := by
  intro n
  simp only [A402806, Nat.add_sub_cancel]

end A402806

/-!
# A402807: a(n) = A276085(A328117(n)), where A276085 is fully additive with a(p) = p#/p, and A328117 lists numbers such that zero or more applications of arithmetic derivative will yield 7.

The programs for A402807, there is no canonical definition to state claims against.
-/

/-! ## A402807.P13939392666108887126

`A276085(A328117(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402807.P13939392666108887126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (A328117 (n + 1)).toNat

end

end A402807.P13939392666108887126

/-!
# A402808: a(n) = A276085(A099308(1+n)), where A276085 is fully additive with a(p) = p#/p, and A099308 lists numbers such that zero or more applications of arithmetic derivative will yield 0.

The programs for A402808, there is no canonical definition to state claims against.
-/

/-! ## A402808.P8381483463894439114

`A276085(A099308(1+n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402808.P8381483463894439114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (A099308 (1 + (n + 1))).toNat

end

end A402808.P8381483463894439114

/-! ## A402808.P8526467558579299785

`filter[A376413(n+1), A328306(#)]`
-/

namespace A402808.P8526467558579299785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A328306 (f1 j).toNat = 1) n)

end

end A402808.P8526467558579299785

/-!
# A402809: a(n) = A099302(A402808(n)).

The programs for A402809, there is no canonical definition to state claims against.
-/

/-! ## A402809.P15975743559703781531

`A347550(A385944(n+1))`
-/

namespace A402809.P15975743559703781531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347550 (A385944 (n + 1)).toNat

end

end A402809.P15975743559703781531

/-!
# A402824: a(n) = p(17*n + 5), where p(k) is the number of partitions of k.

The programs for A402824, there is no canonical definition to state claims against.
-/

/-! ## A402824.P33707394752674771

`A000041(17*n+5)`
-/

namespace A402824.P33707394752674771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (17 * n + 5)

end

end A402824.P33707394752674771

/-!
# A402826: a(n) = p(19*n + 4), where p(k) is the number of partitions of k.

The programs for A402826, there is no canonical definition to state claims against.
-/

/-! ## A402826.P8909129952919588192

`A000041(19*n+4)`
-/

namespace A402826.P8909129952919588192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (19 * n + 4)

end

end A402826.P8909129952919588192

/-!
# A402827: a(n) = p(23*n + 1), where p(k) is the number of partitions of k.

The programs for A402827, there is no canonical definition to state claims against.
-/

/-! ## A402827.P3581134976292225077

`A000041(23*n+1)`
-/

namespace A402827.P3581134976292225077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (23 * n + 1)

end

end A402827.P3581134976292225077

/-!
# A402828: a(n) = p(29*n + 23), where p(k) is the number of partitions of k.

The programs for A402828, there is no canonical definition to state claims against.
-/

/-! ## A402828.P12592881179670003842

`A000041(29*n+23)`
-/

namespace A402828.P12592881179670003842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (29 * n + 23)

end

end A402828.P12592881179670003842

/-!
# A402831: a(n) = p(31*n + 22), where p(k) is the number of partitions of k.

The programs for A402831, there is no canonical definition to state claims against.
-/

/-! ## A402831.P10974675530964722377

`A000041(31*n+22)`
-/

namespace A402831.P10974675530964722377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (31 * n + 22)

end

end A402831.P10974675530964722377

/-!
# A402832: Numbers k such that PrimePi(k) divides Sum_{d|k} PrimePi(d), where PrimePi = A000720.

The programs for A402832, there is no canonical definition to state claims against.
-/

/-! ## A402832.P260080442885307750

`∪[A000040(n+1), A403098(n+1)]`
-/

namespace A402832.P260080442885307750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402832.P260080442885307750

/-! ## A402832.P12364647133908350391

`∪[A116974(n+1), A403098(n+1)]`
-/

namespace A402832.P12364647133908350391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402832.P12364647133908350391

/-! ## A402832.P7826885438124499192

`eq[A134192(n), A400262(n)]`
-/

namespace A402832.P7826885438124499192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134192 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400262 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402832.P7826885438124499192

/-! ## A402832.P13309905340723659644

`eq[A319916(n), A332003(n)]`
-/

namespace A402832.P13309905340723659644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319916 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332003 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402832.P13309905340723659644

/-! ## A402832.P1137897320131753345

`eq[A202385(n), A240205(n)]`
-/

namespace A402832.P1137897320131753345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202385 (n + 31)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240205 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402832.P1137897320131753345

/-!
# A402833: a(n) = (Sum_{d|k} PrimePi(d)) / PrimePi(k), where k = A402832(n) and PrimePi = A000720.

The programs for A402833, there is no canonical definition to state claims against.
-/

/-! ## A402833.P12059560766615257518

`A062774(A402832(n+1))/A000720(A402832(n+1))`
-/

namespace A402833.P12059560766615257518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062774 (A402832 (n + 1)).toNat : ℚ) / (A000720 (A402832 (n + 1)).toNat : ℚ)

end

end A402833.P12059560766615257518

/-! ## A402833.P2795928746676861171

`A307314(A142014(n+2))`
-/

namespace A402833.P2795928746676861171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307314 (A142014 (n + 2)).toNat

end

end A402833.P2795928746676861171

/-! ## A402833.P9182896122754268811

`gcd(A031840(n+1), A089245(n+1))`
-/

namespace A402833.P9182896122754268811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A031840 (n + 1)) (A089245 (n + 1))

end

end A402833.P9182896122754268811

/-! ## A402833.P16446473958016796411

`gcd(A096183(n+1), A290090(n+1))`
-/

namespace A402833.P16446473958016796411
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096183 (n + 1)) (A290090 (n + 1))

end

end A402833.P16446473958016796411

/-! ## A402833.P1696841450885033751

`runs[Δ[A360860(n)]]`
-/

namespace A402833.P1696841450885033751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360860 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A402833.P1696841450885033751

/-!
# A402837: Numbers having no fewer proper factorizations than any predecessor; a(1) = 1.

The programs for A402837, there is no canonical definition to state claims against.
-/

/-! ## A402837.P18070937497604069924

`∩[A175381(n+1), A392969(n+1)]`
-/

namespace A402837.P18070937497604069924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402837.P18070937497604069924

/-! ## A402837.P10991314132428449227

`∩[A392969(n+1), A393379(n+1)]`
-/

namespace A402837.P10991314132428449227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402837.P10991314132428449227

/-! ## A402837.P15182107727577955777

`A147810(A394361(n+1))`
-/

namespace A402837.P15182107727577955777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147810 (A394361 (n + 1)).toNat

end

end A402837.P15182107727577955777

/-! ## A402837.P10690871048923560495

`eq[A048729(n), A285852(n)]`
-/

namespace A402837.P10690871048923560495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285852 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402837.P10690871048923560495

/-! ## A402837.P6611509349896062746

`eq[A082498(n), A330098(n+1)]`
-/

namespace A402837.P6611509349896062746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082498 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402837.P6611509349896062746

/-!
# A402838: Intersection of A025487 and A060735.

The programs for A402838, there is no canonical definition to state claims against.
-/

/-! ## A402838.P1466998489123020872

`∪[A369541(n+1), A378133(n)]`
-/

namespace A402838.P1466998489123020872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378133 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P1466998489123020872

/-! ## A402838.P16790460405745332623

`∩[A025487(n+1), A288784(n)]`
-/

namespace A402838.P16790460405745332623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288784 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P16790460405745332623

/-! ## A402838.P13397930337416828307

`∩[A025487(n+1), A060735(n+1)]`
-/

namespace A402838.P13397930337416828307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P13397930337416828307

/-! ## A402838.P17169312936593680455

`∩[A025487(n+1), A244052(n+1)]`
-/

namespace A402838.P17169312936593680455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244052 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P17169312936593680455

/-! ## A402838.P14192559741773121072

`∩[A025487(n+1), A392612(n+1)]`
-/

namespace A402838.P14192559741773121072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P14192559741773121072

/-! ## A402838.P18025359605078371189

`∩[A025487(n+1), A392613(n+1)]`
-/

namespace A402838.P18025359605078371189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P18025359605078371189

/-! ## A402838.P6385810813827673215

`∩[A385722(n+1), A392612(n+1)]`
-/

namespace A402838.P6385810813827673215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P6385810813827673215

/-! ## A402838.P10292318037636279887

`∩[A385722(n+1), A392613(n+1)]`
-/

namespace A402838.P10292318037636279887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402838.P10292318037636279887

/-!
# A402840: a(n) = n/A107286(n) - A107286(n) = abs(n/A020639(n) - A020639(n)).

The programs for A402840, the canonical program `A402840.P17272769191608318780` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402840 has offset 1).

The definition of A402840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402840.P17272769191608318780

`abs(A032742(n+1)-A020639(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A402840

/-- `abs(A032742(n+1)-A020639(n+1))` -/
def P17272769191608318780.Spec : Prop :=
  ∀ n, P17272769191608318780.a n = A402840 (n + 1)

theorem P17272769191608318780.correct : P17272769191608318780.Spec := by
  intro n
  simp only [A402840, Nat.add_sub_cancel]

end A402840

/-! ## A402840.P1187469713547118151

`(n+1)/A107286(n+1)-A107286(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402840.P1187469713547118151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A107286 (n + 1) : ℚ) - (A107286 (n + 1) : ℚ)

end

end A402840.P1187469713547118151

namespace A402840

/-- `(n+1)/A107286(n+1)-A107286(n+1)` -/
def P1187469713547118151.Spec : Prop :=
  ∀ n, P1187469713547118151.a n = (A402840 (n + 1) : ℚ)

end A402840

/-! ## A402840.P7328347874965783897

`abs((n+1)/A020639(n+1)-A020639(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402840.P7328347874965783897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℚ) / (A020639 (n + 1) : ℚ) - (A020639 (n + 1) : ℚ)|

end

end A402840.P7328347874965783897

namespace A402840

/-- `abs((n+1)/A020639(n+1)-A020639(n+1))` -/
def P7328347874965783897.Spec : Prop :=
  ∀ n, P7328347874965783897.a n = (A402840 (n + 1) : ℚ)

end A402840

/-! ## A402840.P1962897938115607965

`A322982(n+1)-A020639(n+1)`
-/

namespace A402840.P1962897938115607965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322982 (n + 1) - A020639 (n + 1)

end

end A402840.P1962897938115607965

namespace A402840

/-- `A322982(n+1)-A020639(n+1)` -/
def P1962897938115607965.Spec : Prop :=
  ∀ n, P1962897938115607965.a n = A402840 (n + 1)

end A402840

/-! ## A402840.P17418819502005828682

`n%A288966(n+1)`
-/

namespace A402840.P17418819502005828682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A288966 (n + 1))

end

end A402840.P17418819502005828682

namespace A402840

/-- `n%A288966(n+1)` -/
def P17418819502005828682.Spec : Prop :=
  ∀ n, P17418819502005828682.a n = A402840 (n + 1)

end A402840

/-!
# A402844: Number of squares bounded by the sides and diagonals of a regular 4n-gon.

The programs for A402844, there is no canonical definition to state claims against.
-/

/-! ## A402844.P14018794185432090686

`(n+1)*A370291((n+1)^(n+1))`
-/

namespace A402844.P14018794185432090686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A370291 ((n + 1) ^ (n + 1))

end

end A402844.P14018794185432090686

/-!
# A402847: Sum of the greatest common divisor of k and n that is a square for integers k from 1 to n.

The programs for A402847, the canonical program `A402847.P8616810229528711488` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402847 has offset 1).

The definition of A402847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402847.P8616810229528711488

`∑{d}[n+1, A008833(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402847

/-- `∑{d}[n+1, A008833(#)*A000010((n+1)/#)]` -/
def P8616810229528711488.Spec : Prop :=
  ∀ n, P8616810229528711488.a n = A402847 (n + 1)

theorem P8616810229528711488.correct : P8616810229528711488.Spec := by
  intro n
  simp only [A402847, Nat.add_sub_cancel]

end A402847

/-! ## A402847.P4814190672362160657

`∑{#}[n, A008833(gcd(#+1, n+1))]`
-/

namespace A402847.P4814190672362160657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008833 (Nat.gcd (k + 1) (n + 1))

end

end A402847.P4814190672362160657

namespace A402847

/-- `∑{#}[n, A008833(gcd(#+1, n+1))]` -/
def P4814190672362160657.Spec : Prop :=
  ∀ n, P4814190672362160657.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P7632861800638124823

`∑{d}[n+1, A000010(#)*A008833((n+1)/#)]`
-/

namespace A402847.P7632861800638124823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A008833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402847.P7632861800638124823

namespace A402847

/-- `∑{d}[n+1, A000010(#)*A008833((n+1)/#)]` -/
def P7632861800638124823.Spec : Prop :=
  ∀ n, P7632861800638124823.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P14231818000728509086

`∑{d}[n+1, A035316(#)*A130107((n+1)/#)]`
-/

namespace A402847.P14231818000728509086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035316 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402847.P14231818000728509086

namespace A402847

/-- `∑{d}[n+1, A035316(#)*A130107((n+1)/#)]` -/
def P14231818000728509086.Spec : Prop :=
  ∀ n, P14231818000728509086.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P12853224639706268475

`∑{d}[n+1, A001615(#)*A358272((n+1)/#)]`
-/

namespace A402847.P12853224639706268475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001615 d * A358272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402847.P12853224639706268475

namespace A402847

/-- `∑{d}[n+1, A001615(#)*A358272((n+1)/#)]` -/
def P12853224639706268475.Spec : Prop :=
  ∀ n, P12853224639706268475.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P8238169902537740419

`∑{d}[n+1, A061019(#)*A322577((n+1)/#)]`
-/

namespace A402847.P8238169902537740419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A061019 d * A322577 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402847.P8238169902537740419

namespace A402847

/-- `∑{d}[n+1, A061019(#)*A322577((n+1)/#)]` -/
def P8238169902537740419.Spec : Prop :=
  ∀ n, P8238169902537740419.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P15493694852157975019

`∑{d}[n+1, A158523(#)*A327251((n+1)/#)]`
-/

namespace A402847.P15493694852157975019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158523 d * A327251 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402847.P15493694852157975019

namespace A402847

/-- `∑{d}[n+1, A158523(#)*A327251((n+1)/#)]` -/
def P15493694852157975019.Spec : Prop :=
  ∀ n, P15493694852157975019.a n = A402847 (n + 1)

end A402847

/-! ## A402847.P15496524564992423073

`A087726(n+1)/(n+1)`
-/

namespace A402847.P15496524564992423073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087726 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A402847.P15496524564992423073

namespace A402847

/-- `A087726(n+1)/(n+1)` -/
def P15496524564992423073.Spec : Prop :=
  ∀ n, P15496524564992423073.a n = (A402847 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15496524564992423073.correct : P15496524564992423073.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A402847] [A402847.P15496524564992423073.a, A402847.P8616810229528711488.f1, A402847.P8616810229528711488.a] [A000010, A000010.P4673923239450215316.a, A008833, A008833.P11016767941717339701.f1, A008833.P11016767941717339701.a, A087726, A087726.P17976031717760744030.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A402847

/-!
# A402848: Sum of the greatest common divisor of k and n that is a cube for integers k from 1 to n.

The programs for A402848, the canonical program `A402848.P16034173114442358228` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402848 has offset 1).

The definition of A402848 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008834, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402848.P16034173114442358228

`∑{d}[n+1, A008834(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402848

/-- `∑{d}[n+1, A008834(#)*A000010((n+1)/#)]` -/
def P16034173114442358228.Spec : Prop :=
  ∀ n, P16034173114442358228.a n = A402848 (n + 1)

theorem P16034173114442358228.correct : P16034173114442358228.Spec := by
  intro n
  simp only [A402848, Nat.add_sub_cancel]

end A402848

/-! ## A402848.P2977304562529484075

`∑{#}[n, A008834(gcd(#+1, n+1))]`
-/

namespace A402848.P2977304562529484075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A008834 (Nat.gcd (k + 1) (n + 1))

end

end A402848.P2977304562529484075

namespace A402848

/-- `∑{#}[n, A008834(gcd(#+1, n+1))]` -/
def P2977304562529484075.Spec : Prop :=
  ∀ n, P2977304562529484075.a n = A402848 (n + 1)

end A402848

/-! ## A402848.P7348814680330149901

`∑{d}[n+1, A000010(#)*A008834((n+1)/#)]`
-/

namespace A402848.P7348814680330149901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A008834 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402848.P7348814680330149901

namespace A402848

/-- `∑{d}[n+1, A000010(#)*A008834((n+1)/#)]` -/
def P7348814680330149901.Spec : Prop :=
  ∀ n, P7348814680330149901.a n = A402848 (n + 1)

end A402848

/-!
# A402849: Sum of the greatest common divisor of k and n that is an exponentially odd number for integers k from 1 to n.

The programs for A402849, the canonical program `A402849.P14737961005900572072` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402849 has offset 1).

The definition of A402849 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402849.P14737961005900572072

`∑{d}[n+1, A350390(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402849

/-- `∑{d}[n+1, A350390(#)*A000010((n+1)/#)]` -/
def P14737961005900572072.Spec : Prop :=
  ∀ n, P14737961005900572072.a n = A402849 (n + 1)

theorem P14737961005900572072.correct : P14737961005900572072.Spec := by
  intro n
  simp only [A402849, Nat.add_sub_cancel]

end A402849

/-! ## A402849.P14507461836575917555

`∑{#}[n, A350390(gcd(#+1, n+1))]`
-/

namespace A402849.P14507461836575917555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A350390 (Nat.gcd (k + 1) (n + 1))

end

end A402849.P14507461836575917555

namespace A402849

/-- `∑{#}[n, A350390(gcd(#+1, n+1))]` -/
def P14507461836575917555.Spec : Prop :=
  ∀ n, P14507461836575917555.a n = A402849 (n + 1)

end A402849

/-! ## A402849.P11343365984195036505

`∑{d}[n+1, A000010(#)*A350390((n+1)/#)]`
-/

namespace A402849.P11343365984195036505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A350390 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402849.P11343365984195036505

namespace A402849

/-- `∑{d}[n+1, A000010(#)*A350390((n+1)/#)]` -/
def P11343365984195036505.Spec : Prop :=
  ∀ n, P11343365984195036505.a n = A402849 (n + 1)

end A402849

/-!
# A402850: Sum of the greatest common divisor of k and n that is a powerful number for integers k from 1 to n.

The programs for A402850, the canonical program `A402850.P6642862366917552194` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402850 has offset 1).

The definition of A402850 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402850.P6642862366917552194

`∑{d}[n+1, A057521(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402850

/-- `∑{d}[n+1, A057521(#)*A000010((n+1)/#)]` -/
def P6642862366917552194.Spec : Prop :=
  ∀ n, P6642862366917552194.a n = A402850 (n + 1)

theorem P6642862366917552194.correct : P6642862366917552194.Spec := by
  intro n
  simp only [A402850, Nat.add_sub_cancel]

end A402850

/-! ## A402850.P7917264516485758724

`∑{#}[n, A057521(gcd(#+1, n+1))]`
-/

namespace A402850.P7917264516485758724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A057521 (Nat.gcd (k + 1) (n + 1))

end

end A402850.P7917264516485758724

namespace A402850

/-- `∑{#}[n, A057521(gcd(#+1, n+1))]` -/
def P7917264516485758724.Spec : Prop :=
  ∀ n, P7917264516485758724.a n = A402850 (n + 1)

end A402850

/-! ## A402850.P17403202210917854962

`∑{d}[n+1, #*A349379((n+1)/#)]`
-/

namespace A402850.P17403202210917854962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A349379 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402850.P17403202210917854962

namespace A402850

/-- `∑{d}[n+1, #*A349379((n+1)/#)]` -/
def P17403202210917854962.Spec : Prop :=
  ∀ n, P17403202210917854962.a n = A402850 (n + 1)

end A402850

/-! ## A402850.P7416544109151591503

`∑{d}[n+1, A000010(#)*A057521((n+1)/#)]`
-/

namespace A402850.P7416544109151591503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A057521 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402850.P7416544109151591503

namespace A402850

/-- `∑{d}[n+1, A000010(#)*A057521((n+1)/#)]` -/
def P7416544109151591503.Spec : Prop :=
  ∀ n, P7416544109151591503.a n = A402850 (n + 1)

end A402850

/-! ## A402850.P3084131680797949666

`∑{d}[n+1, A018804(#)*A349441((n+1)/#)]`
-/

namespace A402850.P3084131680797949666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A018804 d * A349441 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402850.P3084131680797949666

namespace A402850

/-- `∑{d}[n+1, A018804(#)*A349441((n+1)/#)]` -/
def P3084131680797949666.Spec : Prop :=
  ∀ n, P3084131680797949666.a n = A402850 (n + 1)

end A402850

/-!
# A402851: Sum of the greatest common divisor of k and n that is a cubefull number for integers k from 1 to n.

The programs for A402851, the canonical program `A402851.P1859551992730819098` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402851 has offset 1).

The definition of A402851 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A360540, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402851.P1859551992730819098

`∑{d}[n+1, A360540(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402851

/-- `∑{d}[n+1, A360540(#)*A000010((n+1)/#)]` -/
def P1859551992730819098.Spec : Prop :=
  ∀ n, P1859551992730819098.a n = A402851 (n + 1)

theorem P1859551992730819098.correct : P1859551992730819098.Spec := by
  intro n
  simp only [A402851, Nat.add_sub_cancel]

end A402851

/-! ## A402851.P10329847698426401380

`∑{#}[n, A360540(gcd(#+1, n+1))]`
-/

namespace A402851.P10329847698426401380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A360540 (Nat.gcd (k + 1) (n + 1))

end

end A402851.P10329847698426401380

namespace A402851

/-- `∑{#}[n, A360540(gcd(#+1, n+1))]` -/
def P10329847698426401380.Spec : Prop :=
  ∀ n, P10329847698426401380.a n = A402851 (n + 1)

end A402851

/-! ## A402851.P9482543293136566847

`∑{d}[n+1, A000010(#)*A360540((n+1)/#)]`
-/

namespace A402851.P9482543293136566847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A360540 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402851.P9482543293136566847

namespace A402851

/-- `∑{d}[n+1, A000010(#)*A360540((n+1)/#)]` -/
def P9482543293136566847.Spec : Prop :=
  ∀ n, P9482543293136566847.a n = A402851 (n + 1)

end A402851

/-!
# A402852: Sum of the greatest common divisor of k and n that is cubefree for integers k from 1 to n.

The programs for A402852, the canonical program `A402852.P5601100179016818354` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402852 has offset 1).

The definition of A402852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402852.P5601100179016818354

`∑{d}[n+1, A007948(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402852

/-- `∑{d}[n+1, A007948(#)*A000010((n+1)/#)]` -/
def P5601100179016818354.Spec : Prop :=
  ∀ n, P5601100179016818354.a n = A402852 (n + 1)

theorem P5601100179016818354.correct : P5601100179016818354.Spec := by
  intro n
  simp only [A402852, Nat.add_sub_cancel]

end A402852

/-! ## A402852.P14426269495944051828

`∑{#}[n, A007948(gcd(#+1, n+1))]`
-/

namespace A402852.P14426269495944051828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A007948 (Nat.gcd (k + 1) (n + 1))

end

end A402852.P14426269495944051828

namespace A402852

/-- `∑{#}[n, A007948(gcd(#+1, n+1))]` -/
def P14426269495944051828.Spec : Prop :=
  ∀ n, P14426269495944051828.a n = A402852 (n + 1)

end A402852

/-! ## A402852.P10897463872680947331

`∑{d}[n+1, A000010(#)*A007948((n+1)/#)]`
-/

namespace A402852.P10897463872680947331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A007948 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402852.P10897463872680947331

namespace A402852

/-- `∑{d}[n+1, A000010(#)*A007948((n+1)/#)]` -/
def P10897463872680947331.Spec : Prop :=
  ∀ n, P10897463872680947331.a n = A402852 (n + 1)

end A402852

/-!
# A402853: Sum of the greatest common divisor of k and n that is 3-smooth for integers k from 1 to n.

The programs for A402853, the canonical program `A402853.P12991703695338623607` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402853 has offset 1).

The definition of A402853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402853.P12991703695338623607

`∑{d}[n+1, A065331(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402853

/-- `∑{d}[n+1, A065331(#)*A000010((n+1)/#)]` -/
def P12991703695338623607.Spec : Prop :=
  ∀ n, P12991703695338623607.a n = A402853 (n + 1)

theorem P12991703695338623607.correct : P12991703695338623607.Spec := by
  intro n
  simp only [A402853, Nat.add_sub_cancel]

end A402853

/-! ## A402853.P6166540501760323060

`∑{#}[n, A065331(gcd(#+1, n+1))]`
-/

namespace A402853.P6166540501760323060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A065331 (Nat.gcd (k + 1) (n + 1))

end

end A402853.P6166540501760323060

namespace A402853

/-- `∑{#}[n, A065331(gcd(#+1, n+1))]` -/
def P6166540501760323060.Spec : Prop :=
  ∀ n, P6166540501760323060.a n = A402853 (n + 1)

end A402853

/-! ## A402853.P1275210581508897946

`∑{d}[n+1, A000010(#)*A065331((n+1)/#)]`
-/

namespace A402853.P1275210581508897946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A065331 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402853.P1275210581508897946

namespace A402853

/-- `∑{d}[n+1, A000010(#)*A065331((n+1)/#)]` -/
def P1275210581508897946.Spec : Prop :=
  ∀ n, P1275210581508897946.a n = A402853 (n + 1)

end A402853

/-! ## A402853.P8737190496252221734

`∑{d}[n+1, A065332(#)*A384042((n+1)/#)]`
-/

namespace A402853.P8737190496252221734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A065332 d * A384042 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402853.P8737190496252221734

namespace A402853

/-- `∑{d}[n+1, A065332(#)*A384042((n+1)/#)]` -/
def P8737190496252221734.Spec : Prop :=
  ∀ n, P8737190496252221734.a n = A402853 (n + 1)

end A402853

/-! ## A402853.P1524313786889016844

`A267092(n+1)*A368736(n+1)/A402854(n+1)`
-/

namespace A402853.P1524313786889016844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267092 (n + 1) * A368736 (n + 1) : ℚ) / (A402854 (n + 1) : ℚ)

end

end A402853.P1524313786889016844

namespace A402853

/-- `A267092(n+1)*A368736(n+1)/A402854(n+1)` -/
def P1524313786889016844.Spec : Prop :=
  ∀ n, P1524313786889016844.a n = (A402853 (n + 1) : ℚ)

end A402853

/-!
# A402854: Sum of the greatest common divisor of k and n that is 5-rough for integers k from 1 to n.

The programs for A402854, the canonical program `A402854.P1565530094314978246` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402854 has offset 1).

The definition of A402854 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402854.P1565530094314978246

`∑{d}[n+1, A065330(#)*A000010((n+1)/#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402854

/-- `∑{d}[n+1, A065330(#)*A000010((n+1)/#)]` -/
def P1565530094314978246.Spec : Prop :=
  ∀ n, P1565530094314978246.a n = A402854 (n + 1)

theorem P1565530094314978246.correct : P1565530094314978246.Spec := by
  intro n
  simp only [A402854, Nat.add_sub_cancel]

end A402854

/-! ## A402854.P6976944293429617487

`∑{#}[n, A065330(gcd(#+1, n+1))]`
-/

namespace A402854.P6976944293429617487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A065330 (Nat.gcd (k + 1) (n + 1))

end

end A402854.P6976944293429617487

namespace A402854

/-- `∑{#}[n, A065330(gcd(#+1, n+1))]` -/
def P6976944293429617487.Spec : Prop :=
  ∀ n, P6976944293429617487.a n = A402854 (n + 1)

end A402854

/-! ## A402854.P3306831816961228787

`∑{d}[n+1, A000010(#)*A065330((n+1)/#)]`
-/

namespace A402854.P3306831816961228787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A065330 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A402854.P3306831816961228787

namespace A402854

/-- `∑{d}[n+1, A000010(#)*A065330((n+1)/#)]` -/
def P3306831816961228787.Spec : Prop :=
  ∀ n, P3306831816961228787.a n = A402854 (n + 1)

end A402854

/-! ## A402854.P8577571337083066427

`A368736(n+1)*A368738(n+1)/A018804(n+1)`
-/

namespace A402854.P8577571337083066427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368736 (n + 1) * A368738 (n + 1) : ℚ) / (A018804 (n + 1) : ℚ)

end

end A402854.P8577571337083066427

namespace A402854

/-- `A368736(n+1)*A368738(n+1)/A018804(n+1)` -/
def P8577571337083066427.Spec : Prop :=
  ∀ n, P8577571337083066427.a n = (A402854 (n + 1) : ℚ)

end A402854

/-! ## A402854.P15860910654213934377

`A267092(n+1)*A368736(n+1)/A402853(n+1)`
-/

namespace A402854.P15860910654213934377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267092 (n + 1) * A368736 (n + 1) : ℚ) / (A402853 (n + 1) : ℚ)

end

end A402854.P15860910654213934377

namespace A402854

/-- `A267092(n+1)*A368736(n+1)/A402853(n+1)` -/
def P15860910654213934377.Spec : Prop :=
  ∀ n, P15860910654213934377.a n = (A402854 (n + 1) : ℚ)

end A402854

/-!
# A402860: a(n) = (n - binomial(t+4,5))*2^t + Sum_{k=0..t-1} binomial(k+4,4)*2^k, where t is the largest integer such that binomial(t+4,5) <= n.

The programs for A402860, there is no canonical definition to state claims against.
-/

/-! ## A402860.P11031570015696739971

`eq[A022079(n), A185246(n)]`
-/

namespace A402860.P11031570015696739971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185246 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402860.P11031570015696739971

/-! ## A402860.P787592192529517721

`eq[A135498(n+1), A369657(n+1)]`
-/

namespace A402860.P787592192529517721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135498 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369657 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402860.P787592192529517721

/-! ## A402860.P17232529607113032108

`eq[A022079(n), A297046(n+1)]`
-/

namespace A402860.P17232529607113032108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297046 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402860.P17232529607113032108

/-! ## A402860.P13266186921167409183

`eq[A100225(n), A369731(n)]`
-/

namespace A402860.P13266186921167409183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100225 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402860.P13266186921167409183

/-! ## A402860.P793593780932300274

`eq[A172395(n), A369731(n)]`
-/

namespace A402860.P793593780932300274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172395 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369731 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A402860.P793593780932300274

/-!
# A402869: Distance to travel to n through all smaller integers, 1,2,...,n-1, in the ECG sequence (A064413): a(1)=1, a(n) = a(n-1) + abs(A064421(n)-A064421(n-1)).

The programs for A402869, there is no canonical definition to state claims against.
-/

/-! ## A402869.P1466089982378222875

`a(n-1)+abs(A064421(n+1)-A064421(n))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402869.P1466089982378222875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + |A064421 (n + 1) - A064421 n|

end

end A402869.P1466089982378222875

/-!
# A402872: Maximum number of edges in a simple graph on n vertices with no cycle of length 6.

The programs for A402872, there is no canonical definition to state claims against.
-/

/-! ## A402872.P7106499931892092547

`A357866(A100531(n))`
-/

namespace A402872.P7106499931892092547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357866 (A100531 n).toNat

end

end A402872.P7106499931892092547

/-!
# A402878: Square array A(n, k), n >= 0, k >= 0, read by antidiagonals downwards: A(n, k) is the number of pairs of integer partitions (lambda, mu) with |lambda| = n + k, |mu| = n and lambda_1 >= mu_1 >= lambda_2 >= mu_2 >= ... >= 0 (equivalently, the skew diagram lambda / mu is a horizontal strip of size k).

The programs for A402878, there is no canonical definition to state claims against.
-/

/-! ## A402878.P14683129322839972258

`A103919(C(2*col(n)+row(n)-col(n)+1, 2)+row(n)-col(n))`
-/

namespace A402878.P14683129322839972258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103919 ((Nat.choose ((2 * SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1).toNat 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A402878.P14683129322839972258

/-! ## A402878.P1750426250983795115

`A103923(A061579(n))`
-/

namespace A402878.P1750426250983795115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103923 (A061579 n).toNat

end

end A402878.P1750426250983795115

/-! ## A402878.P10160974545883971477

`A359778(A036565(n))`
-/

namespace A402878.P10160974545883971477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359778 (A036565 n).toNat

end

end A402878.P10160974545883971477

/-! ## A402878.P3299029140340897042

`A114575(A258219(n))`
-/

namespace A402878.P3299029140340897042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114575 (A258219 n).toNat

end

end A402878.P3299029140340897042

/-! ## A402878.P5545626850790084438

`A269482(A238903(n+2))`
-/

namespace A402878.P5545626850790084438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269482 (A238903 (n + 2)).toNat

end

end A402878.P5545626850790084438

/-!
# A402882: Number of ways to write n = x*y with 1 <= x <= n, 1 <= y <= n, where x or y (or both) is divisible by a square > 1.

The programs for A402882, the canonical program `A402882.P7951576975555594372` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402882 has offset 1).

The definition of A402882 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402882.P11683580279936418247

`2*A048105(n+1)-A402325(n+1)`
-/

namespace A402882.P11683580279936418247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A048105 (n + 1) - A402325 (n + 1)

end

end A402882.P11683580279936418247

namespace A402882

/-- `2*A048105(n+1)-A402325(n+1)` -/
def P11683580279936418247.Spec : Prop :=
  ∀ n, P11683580279936418247.a n = A402882 (n + 1)

end A402882

/-! ## A402882.P7951576975555594372

`∑{d}[n+1, 1-A008683(#)²*A008683((n+1)/#)²]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402882

/-- `∑{d}[n+1, 1-A008683(#)²*A008683((n+1)/#)²]` -/
def P7951576975555594372.Spec : Prop :=
  ∀ n, P7951576975555594372.a n = A402882 (n + 1)

theorem P7951576975555594372.correct : P7951576975555594372.Spec := by
  intro n
  simp only [A402882, Nat.add_sub_cancel]

end A402882

/-! ## A402882.P671435765062348007

`A000005(n+1)-A007427(n+1)*A008836(n+1)`
-/

namespace A402882.P671435765062348007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A007427 (n + 1) * A008836 (n + 1)

end

end A402882.P671435765062348007

namespace A402882

/-- `A000005(n+1)-A007427(n+1)*A008836(n+1)` -/
def P671435765062348007.Spec : Prop :=
  ∀ n, P671435765062348007.a n = A402882 (n + 1)

end A402882

/-! ## A402882.P1666441482524691869

`A399829(n+1)%A037289(n+1)`
-/

namespace A402882.P1666441482524691869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399829 (n + 1)) (A037289 (n + 1))

end

end A402882.P1666441482524691869

namespace A402882

/-- `A399829(n+1)%A037289(n+1)` -/
def P1666441482524691869.Spec : Prop :=
  ∀ n, P1666441482524691869.a n = A402882 (n + 1)

end A402882

/-! ## A402882.P10118146132131478005

`A399830(n+1)%A037289(n+1)`
-/

namespace A402882.P10118146132131478005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399830 (n + 1)) (A037289 (n + 1))

end

end A402882.P10118146132131478005

namespace A402882

/-- `A399830(n+1)%A037289(n+1)` -/
def P10118146132131478005.Spec : Prop :=
  ∀ n, P10118146132131478005.a n = A402882 (n + 1)

end A402882

/-!
# A402884: Number of nonisomorphic trees with independence number n.

The programs for A402884, there is no canonical definition to state claims against.
-/

/-! ## A402884.P14157517449668202390

`A298423(A129955(n))`
-/

namespace A402884.P14157517449668202390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298423 (A129955 n).toNat

end

end A402884.P14157517449668202390

/-! ## A402884.P1866690625855294665

`filter[A079005(n+1), A131735(#)]`
-/

namespace A402884.P1866690625855294665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131735 (f1 j).toNat = 1) n)

end

end A402884.P1866690625855294665

/-!
# A402885: Number of arrangements of n non-attacking rooks on a right triangular board with every square controlled by at least one rook.

The programs for A402885, there is no canonical definition to state claims against.
-/

/-! ## A402885.P13927594548752669736

`A213908(n*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A402885.P13927594548752669736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A213908 ((n : ℤ) * a (n - 1)).toNat

end

end A402885.P13927594548752669736

/-!
# A402887: Maximum number of maximal irredundant sets in a graph on vertices.

The programs for A402887, there is no canonical definition to state claims against.
-/

/-! ## A402887.P10679051916910442898

`A029451(A133231(n))`
-/

namespace A402887.P10679051916910442898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029451 (A133231 n).toNat

end

end A402887.P10679051916910442898

/-! ## A402887.P3417186836353778089

`A246102(A074134(n+1))`
-/

namespace A402887.P3417186836353778089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246102 (A074134 (n + 1)).toNat

end

end A402887.P3417186836353778089

/-! ## A402887.P5444259801032768476

`A168112(n)+A061902(n+1)`
-/

namespace A402887.P5444259801032768476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168112 n + A061902 (n + 1)

end

end A402887.P5444259801032768476

/-! ## A402887.P17283968589314467718

`A199935(n+2)+A122433(n)`
-/

namespace A402887.P17283968589314467718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199935 (n + 2) + A122433 n

end

end A402887.P17283968589314467718

/-!
# A402891: Triangle read by rows: T(n,k) is the number of minimally vertex connected simple graphs on n unlabeled vertices with vertex connectivity equal to k, 0 <= k < n.

The programs for A402891, there is no canonical definition to state claims against.
-/

/-! ## A402891.P6789931494056102935

`A114108(A181783(n+1))`
-/

namespace A402891.P6789931494056102935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114108 (A181783 (n + 1)).toNat

end

end A402891.P6789931494056102935

/-!
# A402897: Smallest k such that row k of triangle A402788 contains n.

The programs for A402897, there is no canonical definition to state claims against.
-/

/-! ## A402897.P7989098063251755167

`A225745(A281493(n+1))`
-/

namespace A402897.P7989098063251755167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225745 (A281493 (n + 1)).toNat

end

end A402897.P7989098063251755167

/-!
# A402898: Numbers k such that there are oblong numbers (A002378) with 2k digits such that the digits are concatenations of two consecutive numbers.

The programs for A402898, there is no canonical definition to state claims against.
-/

/-! ## A402898.P17015474055151096468

`∪[A016825(n), A215804(n+1)]`
-/

namespace A402898.P17015474055151096468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215804 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402898.P17015474055151096468

/-! ## A402898.P250084947714994214

`∪[A111284(n+1), A215804(n+1)]`
-/

namespace A402898.P250084947714994214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215804 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A402898.P250084947714994214

