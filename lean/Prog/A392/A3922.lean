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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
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
import Seq.B005.C002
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A392200: a(n) = gcd(A381466(n-1), n).

The programs for A392200, there is no canonical definition to state claims against.
-/

/-! ## A392200.P5555230271413910501

`gcd(A381466(n), n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392200.P5555230271413910501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A381466 n) (n + 1 : ℤ)

end

end A392200.P5555230271413910501

/-! ## A392200.P13766919119729392711

`floor(n/A381466(n+1))+1`
-/

namespace A392200.P13766919119729392711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A381466 (n + 1) : ℚ)⌋ + 1

end

end A392200.P13766919119729392711

/-! ## A392200.P5115116434087498020

`ceil(A252463(2*(n+1))/A381466(n+1))`
-/

namespace A392200.P5115116434087498020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A252463 (2 * (n + 1)) : ℚ) / (A381466 (n + 1) : ℚ)⌉

end

end A392200.P5115116434087498020

/-! ## A392200.P10207917535407401304

`A070939(gcd(A000203(3*n+1), A099971(n)))`
-/

namespace A392200.P10207917535407401304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Int.gcd (A000203 (3 * n + 1)) (A099971 n))

end

end A392200.P10207917535407401304

/-! ## A392200.P9169671834406450186

`A247004(A363645(n+2))`
-/

namespace A392200.P9169671834406450186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247004 (A363645 (n + 2)).toNat

end

end A392200.P9169671834406450186

/-!
# A392201: Positive k such that the quadratic Diophantine equation x^2 + y^2 + z^2 = k * (x*y - x*z + y*z) has nontrivial integer solutions.

The programs for A392201, there is no canonical definition to state claims against.
-/

/-! ## A392201.P18266309084965098453

`A331605(n+1)+1`
-/

namespace A392201.P18266309084965098453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331605 (n + 1) + 1

end

end A392201.P18266309084965098453

/-! ## A392201.P9053740157214645454

`∩[A003136(n+1)+1, A003136(n+1)-2]+1`
-/

namespace A392201.P9053740157214645454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003136 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A392201.P9053740157214645454

/-! ## A392201.P4929366546603801991

`A020725(A331605(1+n))`
-/

namespace A392201.P4929366546603801991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A331605 (1 + n)).toNat

end

end A392201.P4929366546603801991

/-! ## A392201.P8150155778735401070

`A182659(A331605(n+1))`
-/

namespace A392201.P8150155778735401070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182659 (A331605 (n + 1)).toNat

end

end A392201.P8150155778735401070

/-! ## A392201.P5041220596493503286

`A031396(n+1)+A170976(3*n+2)!`
-/

namespace A392201.P5041220596493503286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1) + (Nat.factorial (A170976 (3 * n + 2)).toNat : ℤ)

end

end A392201.P5041220596493503286

/-!
# A392203: G.f. A(x) satisfies A(x - A(x)) = x^2 + x*A(x).

The programs for A392203, there is no canonical definition to state claims against.
-/

/-! ## A392203.P7940553639786112303

`A064216(∑[∑[A279644(n)]])`
-/

namespace A392203.P7940553639786112303
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279644 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A392203.P7940553639786112303

/-!
# A392204: G.f. A(x) satisfies A(x - A(x)) = x^2 + x^3.

The programs for A392204, there is no canonical definition to state claims against.
-/

/-! ## A392204.P14146057449010436438

`A016729(A052203(n))`
-/

namespace A392204.P14146057449010436438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016729 (A052203 n).toNat

end

end A392204.P14146057449010436438

/-!
# A392205: G.f. A(x) satisfies A(x - A(x)) = x^3 + x^4.

The programs for A392205, there is no canonical definition to state claims against.
-/

/-! ## A392205.P11570905558992380133

`A216265(A150547(n+1))`
-/

namespace A392205.P11570905558992380133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216265 (A150547 (n + 1)).toNat

end

end A392205.P11570905558992380133

/-!
# A392206: E.g.f. A(x) satisfies A'(x) = exp( A(x)*A'(x)^2 ), with A(0)=0.

The programs for A392206, there is no canonical definition to state claims against.
-/

/-! ## A392206.P12302330670391977312

`A026144(A177385(n))`
-/

namespace A392206.P12302330670391977312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026144 (A177385 n).toNat

end

end A392206.P12302330670391977312

/-!
# A392207: G.f. satisfies A(x) = A( x^3 + 2*x*A(x)^3 ) / A( x^2 + x*A(x)^2 ).

The programs for A392207, there is no canonical definition to state claims against.
-/

/-! ## A392207.P6844486994897564886

`A037918(A001181(n))`
-/

namespace A392207.P6844486994897564886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037918 (A001181 n).toNat

end

end A392207.P6844486994897564886

/-! ## A392207.P2611940462159964318

`A097992(∑[A150660(n)])`
-/

namespace A392207.P2611940462159964318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150660 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A392207.P2611940462159964318

/-! ## A392207.P16588220274962423566

`A195174(A049152(n+1))`
-/

namespace A392207.P16588220274962423566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195174 (A049152 (n + 1)).toNat

end

end A392207.P16588220274962423566

/-!
# A392208: E.g.f. A(x) satisfies A'(x) = exp( A(x)*A'(x)^3 ), with A(0)=0.

The programs for A392208, there is no canonical definition to state claims against.
-/

/-! ## A392208.P14114016294817484463

`A098593(n)+A057359(A113671(n))`
-/

namespace A392208.P14114016294817484463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098593 n + A057359 (A113671 n).toNat

end

end A392208.P14114016294817484463

/-!
# A392209: G.f. A(x) satisfies A( x*A(x)^3 + A(x)^5 ) = A(x)^4.

The programs for A392209, there is no canonical definition to state claims against.
-/

/-! ## A392209.P5678867692882107981

`ceil(1/A391496(n))*A063021(n+1)`
-/

namespace A392209.P5678867692882107981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / (A391496 n : ℚ)⌉ * A063021 (n + 1)

end

end A392209.P5678867692882107981

/-! ## A392209.P12129554914700073896

`A063021(n+1)+A007814(A006723(n))`
-/

namespace A392209.P12129554914700073896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063021 (n + 1) + A007814 (A006723 n).toNat

end

end A392209.P12129554914700073896

/-! ## A392209.P13292645068321504035

`A063021(n+1)+A020987(A060818(n))`
-/

namespace A392209.P13292645068321504035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063021 (n + 1) + A020987 (A060818 n).toNat

end

end A392209.P13292645068321504035

/-! ## A392209.P2831221236751685274

`A079979(A104545(n))+A063021(n+1)`
-/

namespace A392209.P2831221236751685274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079979 (A104545 n).toNat + A063021 (n + 1)

end

end A392209.P2831221236751685274

/-! ## A392209.P2538196828914310579

`A320841(A124777(n))+A063021(n+1)`
-/

namespace A392209.P2538196828914310579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320841 (A124777 n).toNat + A063021 (n + 1)

end

end A392209.P2538196828914310579

/-!
# A392210: G.f.: x + sq(x/(1-x) + sq(x/(1-2*x) + sq(x/(1-3*x) + sq(x/(1-4*x) + ...)))) where sq(x) = x^2, an infinitely nested square.

The programs for A392210, there is no canonical definition to state claims against.
-/

/-! ## A392210.P17959673767530204969

`A194171(A371870(n)+A002293(n))`
-/

namespace A392210.P17959673767530204969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194171 (A371870 n + A002293 n).toNat

end

end A392210.P17959673767530204969

/-! ## A392210.P10554601402476191553

`A152392(n)-A185238(A055999(n))`
-/

namespace A392210.P10554601402476191553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152392 n - A185238 (A055999 n).toNat

end

end A392210.P10554601402476191553

/-!
# A392211: G.f. satisfies A(x) = (1 - sqrt(1 + 4*A(-x) - 4*A(-x)^2))/2.

The programs for A392211, there is no canonical definition to state claims against.
-/

/-! ## A392211.P12718850968827549076

`A378456(A289436(n+2)+A212685(n))`
-/

namespace A392211.P12718850968827549076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378456 (A289436 (n + 2) + A212685 n).toNat

end

end A392211.P12718850968827549076

/-!
# A392212: G.f. A(x) satisfies A(x) - A(x)^2 - x is an even function and A(x) - 2*A(x)^2 + x^2 is an odd function.

The programs for A392212, there is no canonical definition to state claims against.
-/

/-! ## A392212.P11638403247862757462

`A154788(A041033(n))`
-/

namespace A392212.P11638403247862757462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154788 (A041033 n).toNat

end

end A392212.P11638403247862757462

/-! ## A392212.P1353511354051434960

`A050362(A025749(n)+2)`
-/

namespace A392212.P1353511354051434960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050362 (A025749 n + 2).toNat

end

end A392212.P1353511354051434960

/-!
# A392213: G.f. A(x) satisfies [x^n] A(x)^prime(n) = prime(n) * n^n for n >= 1.

The programs for A392213, there is no canonical definition to state claims against.
-/

/-! ## A392213.P4828620017962863070

`A340417(n)+A117078(A389387(n))`
-/

namespace A392213.P4828620017962863070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340417 n + A117078 (A389387 n).toNat

end

end A392213.P4828620017962863070

/-!
# A392214: G.f. A(x) satisfies [x^n] A(x)^prime(n) = prime(n)^n for n >= 1.

The programs for A392214, there is no canonical definition to state claims against.
-/

/-! ## A392214.P14612533454633256579

`A269757(n^C(n, 2))`
-/

namespace A392214.P14612533454633256579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269757 (n ^ Nat.choose n 2)

end

end A392214.P14612533454633256579

/-!
# A392217: Irregular triangle read by rows: the n-th row gives the divisors of phi(n).

The programs for A392217, there is no canonical definition to state claims against.
-/

/-! ## A392217.P13114452880143563663

`A374740(A375317(n+1))`
-/

namespace A392217.P13114452880143563663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374740 (A375317 (n + 1)).toNat

end

end A392217.P13114452880143563663

/-! ## A392217.P5642618981625275192

`A069288(A069011(n)+A001642(n+2))`
-/

namespace A392217.P5642618981625275192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069288 (A069011 n + A001642 (n + 2)).toNat

end

end A392217.P5642618981625275192

/-! ## A392217.P17740883959036116119

`A051903(A001519(n)+A000203(n+5))`
-/

namespace A392217.P17740883959036116119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A001519 n + A000203 (n + 5)).toNat

end

end A392217.P17740883959036116119

/-! ## A392217.P11907904955023191176

`gcd(A000005(A001519(n)), A007086(n+1))`
-/

namespace A392217.P11907904955023191176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (A001519 n).toNat) (A007086 (n + 1))

end

end A392217.P11907904955023191176

/-! ## A392217.P11372601228069008743

`A086435(A270882(n+4)+A050376(n+1))`
-/

namespace A392217.P11372601228069008743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086435 (A270882 (n + 4) + A050376 (n + 1)).toNat

end

end A392217.P11372601228069008743

/-!
# A392218: Product of the divisors of phi(n).

The programs for A392218, the canonical program `A392218.P16910627991504591076` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392218 has offset 1).

The definition of A392218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5182 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392218.P5718680406349402542

`∏{d}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #]`
-/

namespace A392218.P5718680406349402542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A392218.P5718680406349402542

namespace A392218

/-- `∏{d}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #]` -/
def P5718680406349402542.Spec : Prop :=
  ∀ n, (P5718680406349402542.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P8203479595664785251

`∏{d}[Δ[A002088(n)], #]`
-/

namespace A392218.P8203479595664785251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P8203479595664785251

namespace A392218

/-- `∏{d}[Δ[A002088(n)], #]` -/
def P8203479595664785251.Spec : Prop :=
  ∀ n, (P8203479595664785251.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P17924371598463135282

`∏{d}[Δ[A005728(n)], #]`
-/

namespace A392218.P17924371598463135282
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P17924371598463135282

namespace A392218

/-- `∏{d}[Δ[A005728(n)], #]` -/
def P17924371598463135282.Spec : Prop :=
  ∀ n, (P17924371598463135282.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P15756175006665096330

`∏{d}[A000010(1+n), #]`
-/

namespace A392218.P15756175006665096330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P15756175006665096330

namespace A392218

/-- `∏{d}[A000010(1+n), #]` -/
def P15756175006665096330.Spec : Prop :=
  ∀ n, (P15756175006665096330.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P2853802179886124388

`∏{d}[sqrt(A127473(n+1)), #]`
-/

namespace A392218.P2853802179886124388
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127473 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A392218.P2853802179886124388

namespace A392218

/-- `∏{d}[sqrt(A127473(n+1)), #]` -/
def P2853802179886124388.Spec : Prop :=
  ∀ n, (P2853802179886124388.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P7279706297510136855

`∏{d}[Δ[A100449(n)/4], #]`
-/

namespace A392218.P7279706297510136855
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A392218.P7279706297510136855

namespace A392218

/-- `∏{d}[Δ[A100449(n)/4], #]` -/
def P7279706297510136855.Spec : Prop :=
  ∀ n, (P7279706297510136855.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P87939615136628738

`∏{d}[A109606(n+1)+1, #]`
-/

namespace A392218.P87939615136628738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P87939615136628738

namespace A392218

/-- `∏{d}[A109606(n+1)+1, #]` -/
def P87939615136628738.Spec : Prop :=
  ∀ n, (P87939615136628738.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P16910627991504591076

`∏{d}[A349137(2*n+1), #]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A392218

/-- `∏{d}[A349137(2*n+1), #]` -/
def P16910627991504591076.Spec : Prop :=
  ∀ n, (P16910627991504591076.a n : ℤ) = A392218 (n + 1)

theorem P16910627991504591076.correct : P16910627991504591076.Spec := by
  intro n
  simp only [A392218, Nat.add_sub_cancel]

end A392218

/-! ## A392218.P43129084746375905

`A007955(A000010(n+1))`
-/

namespace A392218.P43129084746375905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007955 (A000010 (n + 1)).toNat

end

end A392218.P43129084746375905

namespace A392218

/-- `A007955(A000010(n+1))` -/
def P43129084746375905.Spec : Prop :=
  ∀ n, P43129084746375905.a n = A392218 (n + 1)

end A392218

/-! ## A392218.P11757637109832592413

`∏{d}[A067541(2*n+1), #]`
-/

namespace A392218.P11757637109832592413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067541 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P11757637109832592413

namespace A392218

/-- `∏{d}[A067541(2*n+1), #]` -/
def P11757637109832592413.Spec : Prop :=
  ∀ n, (P11757637109832592413.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P3433092281579239205

`∏{d}[A309563(2*n+1), #]`
-/

namespace A392218.P3433092281579239205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309563 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P3433092281579239205

namespace A392218

/-- `∏{d}[A309563(2*n+1), #]` -/
def P3433092281579239205.Spec : Prop :=
  ∀ n, (P3433092281579239205.a n : ℤ) = A392218 (n + 1)

end A392218

/-! ## A392218.P4233444493703977510

`∏{d}[∑{#}[n, 1-floor(1/gcd(n+1, #))]-(n+1), #]`
-/

namespace A392218.P4233444493703977510
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) - (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A392218.P4233444493703977510

namespace A392218

/-- `∏{d}[∑{#}[n, 1-floor(1/gcd(n+1, #))]-(n+1), #]` -/
def P4233444493703977510.Spec : Prop :=
  ∀ n, (P4233444493703977510.a n : ℤ) = A392218 (n + 1)

end A392218

/-!
# A392219: Primes p such that the Chebyshev distance from 1 to p in the Ulam spiral is a prime number.

The programs for A392219, there is no canonical definition to state claims against.
-/

/-! ## A392219.P1865985121778094002

`record[A006530(A392353(n+1)+1)]`
-/

namespace A392219.P1865985121778094002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A392353 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392219.P1865985121778094002

/-! ## A392219.P2877284265079141647

`record[A020639(A392353(1+n)+1)]`
-/

namespace A392219.P2877284265079141647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A392353 (1 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392219.P2877284265079141647

/-! ## A392219.P5888346383606640273

`∩[A392353(n+1)+1, A000040(n+1)]`
-/

namespace A392219.P5888346383606640273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392353 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392219.P5888346383606640273

/-! ## A392219.P9531706284586209883

`A120533(∑[A196017(n+2)^A092528(n+1)])`
-/

namespace A392219.P9531706284586209883
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196017 (n + 2) : ℚ) ^ (A092528 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120533 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A392219.P9531706284586209883

/-! ## A392219.P16115265622170183330

`p?[A029612(n+1)]`
-/

namespace A392219.P16115265622170183330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029612 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A392219.P16115265622170183330

/-!
# A392220: A modified Sisyphus function: a(n) = concatenation of (number of digits in n) (number of odd digits in n) (number of even digits in n).

The programs for A392220, there is no canonical definition to state claims against.
-/

/-! ## A392220.P16346230291159220929

`A171797(and(A001189(2*n+5), A355504(n)))`
-/

namespace A392220.P16346230291159220929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171797 (Int.land (A001189 (2 * n + 5)) (A355504 n)).toNat

end

end A392220.P16346230291159220929

/-! ## A392220.P17036028900244866347

`A171797(A048379(n)%A253053(n+1))`
-/

namespace A392220.P17036028900244866347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171797 (Int.tmod (A048379 n) (A253053 (n + 1))).toNat

end

end A392220.P17036028900244866347

/-! ## A392220.P4120505635774061929

`A171797(and(A008778(n), A320797(n)))`
-/

namespace A392220.P4120505635774061929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171797 (Int.land (A008778 n) (A320797 n)).toNat

end

end A392220.P4120505635774061929

/-! ## A392220.P3072075772911479820

`A138509(A171797(n))+2`
-/

namespace A392220.P3072075772911479820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138509 (A171797 n).toNat + 2

end

end A392220.P3072075772911479820

/-! ## A392220.P12820674458421741059

`A138509(A171797(n)-2)`
-/

namespace A392220.P12820674458421741059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138509 (A171797 n - 2).toNat

end

end A392220.P12820674458421741059

/-!
# A392221: Sum of depths of leaves in a complete binary tree with n nodes.

The programs for A392221, the canonical program `A392221.P14770571749547042733` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392221 has offset 1).

The definition of A392221 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392221.P14770571749547042733

`∑[gcd(n%2, floor(log2(n+1)))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392221

/-- `∑[gcd(n%2, floor(log2(n+1)))]` -/
def P14770571749547042733.Spec : Prop :=
  ∀ n, (P14770571749547042733.a n : ℤ) = A392221 (n + 1)

theorem P14770571749547042733.correct : P14770571749547042733.Spec := by
  intro n
  simp only [A392221, Nat.add_sub_cancel]

end A392221

/-! ## A392221.P9550890839277529649

`fp[2^n]+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A392221.P9550890839277529649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + a (n - 2)

end

end A392221.P9550890839277529649

namespace A392221

/-- `fp[2^n]+a(n-2)` -/
def P9550890839277529649.Spec : Prop :=
  ∀ n, (P9550890839277529649.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P12696687146138155111

`∑[fp[2^n]-a(n-1)]` with `a(0)=0`
-/

namespace A392221.P12696687146138155111
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392221.P12696687146138155111

namespace A392221

/-- `∑[fp[2^n]-a(n-1)]` -/
def P12696687146138155111.Spec : Prop :=
  ∀ n, P12696687146138155111.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P15796728237727087276

`floor(log2(n))+1+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A392221.P15796728237727087276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.log 2 n + 1 + a (n - 2)

end

end A392221.P15796728237727087276

namespace A392221

/-- `floor(log2(n))+1+a(n-2)` -/
def P15796728237727087276.Spec : Prop :=
  ∀ n, (P15796728237727087276.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P12385427154495954699

`a(n-2)+ceil(log2(n+1))` with `a(0)=0, a(1)=1`
-/

namespace A392221.P12385427154495954699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + ⌈Real.logb 2 (n + 1 : ℝ)⌉

end

end A392221.P12385427154495954699

namespace A392221

/-- `a(n-2)+ceil(log2(n+1))` -/
def P12385427154495954699.Spec : Prop :=
  ∀ n, P12385427154495954699.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P14355928345979371977

`∑[floor(log2(n+1))^((n+1)%2)]`
-/

namespace A392221.P14355928345979371977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 1) ^ ((n + 1) % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392221.P14355928345979371977

namespace A392221

/-- `∑[floor(log2(n+1))^((n+1)%2)]` -/
def P14355928345979371977.Spec : Prop :=
  ∀ n, (P14355928345979371977.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P3551858326939746640

`∑[gcd(A000523(n+1), n%2)]`
-/

namespace A392221.P3551858326939746640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000523 (n + 1)) ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392221.P3551858326939746640

namespace A392221

/-- `∑[gcd(A000523(n+1), n%2)]` -/
def P3551858326939746640.Spec : Prop :=
  ∀ n, (P3551858326939746640.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P5047093090635571667

`A070939(n)+abs(a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A392221.P5047093090635571667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A070939 n + |a (n - 2)|

end

end A392221.P5047093090635571667

namespace A392221

/-- `A070939(n)+abs(a(n-2))` -/
def P5047093090635571667.Spec : Prop :=
  ∀ n, P5047093090635571667.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P16004594495073061420

`∑[C(A000523(n), a(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A392221.P16004594495073061420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Nat.choose (A000523 n).toNat (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392221.P16004594495073061420

namespace A392221

/-- `∑[C(A000523(n), a(n-1))]` -/
def P16004594495073061420.Spec : Prop :=
  ∀ n, (P16004594495073061420.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P17952788186194472355

`∪[A003314(n+1), A123753(n)]`
-/

namespace A392221.P17952788186194472355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003314 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123753 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392221.P17952788186194472355

namespace A392221

/-- `∪[A003314(n+1), A123753(n)]` -/
def P17952788186194472355.Spec : Prop :=
  ∀ n, (P17952788186194472355.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P1918120624336543220

`A110654(n)+A001855(A110654(n+1))`
-/

namespace A392221.P1918120624336543220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A001855 (A110654 (n + 1)).toNat

end

end A392221.P1918120624336543220

namespace A392221

/-- `A110654(n)+A001855(A110654(n+1))` -/
def P1918120624336543220.Spec : Prop :=
  ∀ n, P1918120624336543220.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P16211990610176747452

`∑[ceil(log2(A057979(n+1)+1))]`
-/

namespace A392221.P16211990610176747452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A057979 (n + 1) + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392221.P16211990610176747452

namespace A392221

/-- `∑[ceil(log2(A057979(n+1)+1))]` -/
def P16211990610176747452.Spec : Prop :=
  ∀ n, P16211990610176747452.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P10555601528023281755

`eq[1, A306297(n)]`
-/

namespace A392221.P10555601528023281755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306297 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A392221.P10555601528023281755

namespace A392221

/-- `eq[1, A306297(n)]` -/
def P10555601528023281755.Spec : Prop :=
  ∀ n, (P10555601528023281755.a n : ℤ) = A392221 (n + 1)

end A392221

/-! ## A392221.P12724121028727310752

`A392681(∑[n]+1)`
-/

namespace A392221.P12724121028727310752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392681 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A392221.P12724121028727310752

namespace A392221

/-- `A392681(∑[n]+1)` -/
def P12724121028727310752.Spec : Prop :=
  ∀ n, P12724121028727310752.a n = A392221 (n + 1)

end A392221

/-! ## A392221.P6225542978430040340

`record[A392681(n+1)]`
-/

namespace A392221.P6225542978430040340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392221.P6225542978430040340

namespace A392221

/-- `record[A392681(n+1)]` -/
def P6225542978430040340.Spec : Prop :=
  ∀ n, P6225542978430040340.a n = A392221 (n + 1)

end A392221

/-!
# A392222: Let P(m,k) = 1-(m-1)*...*(m-k+1)/m^(k-1) be the probability that at least two out of k people share a birthday out of m possible days. Sequence gives values of m for which P(m,k(m)) sets a new minimum, where k(m) is the smallest k such that P(m,k) > 1/2.

The programs for A392222, there is no canonical definition to state claims against.
-/

/-! ## A392222.P9904777959077609884

`A145979(A281777(n))+A001414(n+1)`
-/

namespace A392222.P9904777959077609884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145979 (A281777 n).toNat + A001414 (n + 1)

end

end A392222.P9904777959077609884

/-! ## A392222.P17782607297215118944

`∑[A027623(A005635(n)*A036037(n+1))]`
-/

namespace A392222.P17782607297215118944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027623 (A005635 n * A036037 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392222.P17782607297215118944

/-!
# A392223: Let P(m,k) = 1-(m-1)*...*(m-k+1)/m^(k-1) be the probability that at least two out of k people share a birthday out of m possible days. Sequence gives values of m for which P(m,k(m)) sets a new maximum, where k(m) = A033810(m)-1 is the largest k such that P(m,k) < 1/2.

The programs for A392223, there is no canonical definition to state claims against.
-/

/-! ## A392223.P2484369326008578943

`∩[A094739(n+1), A308699(n)]`
-/

namespace A392223.P2484369326008578943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308699 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392223.P2484369326008578943

/-!
# A392224: A set of 46 squarefree numbers whose reciprocals add to a number that is close to 1, with the property that each number has exactly two distinct prime factors.

The programs for A392224, there is no canonical definition to state claims against.
-/

/-! ## A392224.P13983903296489233506

`lt[A337787(n+1), A378527(n+1)]+1`
-/

namespace A392224.P13983903296489233506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378527 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392224.P13983903296489233506

/-! ## A392224.P5352392921660988530

`A061767(lt[A337787(n+1), A378527(n+1)])`
-/

namespace A392224.P5352392921660988530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337787 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378527 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A392224.P5352392921660988530

/-! ## A392224.P17049539272706903219

`filter[A357304(n+2), A280710(#)]`
-/

namespace A392224.P17049539272706903219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357304 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A392224.P17049539272706903219

/-! ## A392224.P10863702166532701584

`filter[A357304(n+3), A353629(#)]`
-/

namespace A392224.P10863702166532701584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357304 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353629 (f1 j).toNat = 1) n)

end

end A392224.P10863702166532701584

/-! ## A392224.P10246127161070614735

`∩[A006881(n+1), A357304(n+1)]`
-/

namespace A392224.P10246127161070614735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392224.P10246127161070614735

/-!
# A392227: Primes that are the concatenation of x, 1 and x for some x.

The programs for A392227, there is no canonical definition to state claims against.
-/

/-! ## A392227.P12441134790955956565

`A392225(A103967(1+n))`
-/

namespace A392227.P12441134790955956565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392225 (A103967 (1 + n)).toNat

end

end A392227.P12441134790955956565

/-! ## A392227.P2662463295362307112

`∩[A154270(n+1), A392225(n+1)]`
-/

namespace A392227.P2662463295362307112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154270 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392225 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392227.P2662463295362307112

/-! ## A392227.P4207988399314489567

`p?[A392225(n+1)]`
-/

namespace A392227.P4207988399314489567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A392227.P4207988399314489567

/-! ## A392227.P2770235660754852870

`filter[A392225(n+1), A001222(#)]`
-/

namespace A392227.P2770235660754852870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A392227.P2770235660754852870

/-! ## A392227.P12953097269298373665

`filter[A392225(n+1), A010051(#)]`
-/

namespace A392227.P12953097269298373665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A392227.P12953097269298373665

/-!
# A392228: Array read by antidiagonals: Place k points in general position on each side of a regular n-gon and join every pair of the k*n boundary points by a chord; T(n,k) (n >= 3, k >= 0) gives the number of regions in the resulting planar graph.

The programs for A392228, there is no canonical definition to state claims against.
-/

/-! ## A392228.P13953757064211373724

`A392282(n+3)+1-A392261(n+3)`
-/

namespace A392228.P13953757064211373724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392282 (n + 3) + 1 - A392261 (n + 3)

end

end A392228.P13953757064211373724

/-!
# A392229: Index of first occurrence of n in A391449.

The programs for A392229, the canonical program `A392229.P16727386480757077401` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392229 has offset 0).

The definition of A392229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 512 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392229.P16727386480757077401

`fo[A391449(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A392229

/-- `fo[A391449(n+1)]+1` -/
def P16727386480757077401.Spec : Prop :=
  ∀ n, (P16727386480757077401.a n : ℤ) = A392229 n

theorem P16727386480757077401.correct : P16727386480757077401.Spec := by
  intro n
  simp only [A392229]

end A392229

/-!
# A392233: Composite numbers (not multiples of 10) whose constant congruence speed equals the product of the constant congruence speeds of all their prime factors.

The programs for A392233, there is no canonical definition to state claims against.
-/

/-! ## A392233.P11177175921921906494

`A391434(n+1)+A010051(A319565(n))`
-/

namespace A392233.P11177175921921906494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391434 (n + 1) + A010051 (A319565 n).toNat

end

end A392233.P11177175921921906494

/-! ## A392233.P6936491777760493428

`A391434(C(A005349(n+1), A004086(n)))`
-/

namespace A392233.P6936491777760493428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391434 (Nat.choose (A005349 (n + 1)).toNat (A004086 n).toNat)

end

end A392233.P6936491777760493428

/-! ## A392233.P17524325119769196340

`A391434(n+1)+A353556(A243770(n+1))`
-/

namespace A392233.P17524325119769196340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391434 (n + 1) + A353556 (A243770 (n + 1)).toNat

end

end A392233.P17524325119769196340

/-! ## A392233.P6709995773651680070

`A391434(A062399(n+1))`
-/

namespace A392233.P6709995773651680070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391434 (A062399 (n + 1)).toNat

end

end A392233.P6709995773651680070

/-! ## A392233.P9091549954483270130

`A391434(A032555(n+1))`
-/

namespace A392233.P9091549954483270130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391434 (A032555 (n + 1)).toNat

end

end A392233.P9091549954483270130

/-!
# A392234: Number of partitions of [n] having a gapless set of block sizes.

The programs for A392234, there is no canonical definition to state claims against.
-/

/-! ## A392234.P3510373032525931248

`A108602(A194349(n+1)+1)`
-/

namespace A392234.P3510373032525931248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108602 (A194349 (n + 1) + 1).toNat

end

end A392234.P3510373032525931248

/-! ## A392234.P9920395039597782241

`A193990(4+n*A155069(n)-n)`
-/

namespace A392234.P9920395039597782241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193990 (4 + ((n : ℤ) * A155069 n - (n : ℤ))).toNat

end

end A392234.P9920395039597782241

/-!
# A392236: Positions of zeros in A309983.

The programs for A392236, the canonical program `A392236.P3767480464349034148` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392236 has offset 1).

The definition of A392236 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392236.P3767480464349034148

`eq[A145037(n), A393336(n)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392236

/-- `eq[A145037(n), A393336(n)]` -/
def P3767480464349034148.Spec : Prop :=
  ∀ n, (P3767480464349034148.a n : ℤ) = A392236 (n + 1)

theorem P3767480464349034148.correct : P3767480464349034148.Spec := by
  intro n
  simp only [A392236, Nat.add_sub_cancel]

end A392236

/-! ## A392236.P11815579336832786104

`A143124(A143095(3*n))+n`
-/

namespace A392236.P11815579336832786104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143124 (A143095 (3 * n)).toNat + (n : ℤ)

end

end A392236.P11815579336832786104

namespace A392236

/-- `A143124(A143095(3*n))+n` -/
def P11815579336832786104.Spec : Prop :=
  ∀ n, P11815579336832786104.a n = A392236 (n + 1)

end A392236

/-!
# A392237: Number of maximal irredundant sets in the n-double cone graph.

The programs for A392237, the canonical program `A392237.P2178225879805223355` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392237 has offset 1).

The definition of A392237 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392237.P2178225879805223355

`A286954(n+1)²+1`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A392237

/-- `A286954(n+1)²+1` -/
def P2178225879805223355.Spec : Prop :=
  ∀ n, P2178225879805223355.a n = A392237 (n + 1)

theorem P2178225879805223355.correct : P2178225879805223355.Spec := by
  intro n
  simp only [A392237, Nat.add_sub_cancel]

end A392237

/-! ## A392237.P504754238633652839

`(A291063(2+n)-1)*(A291063(2+n)-1)+1`
-/

namespace A392237.P504754238633652839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A291063 (2 + n) - 1) * (A291063 (2 + n) - 1) + 1

end

end A392237.P504754238633652839

namespace A392237

/-- `(A291063(2+n)-1)*(A291063(2+n)-1)+1` -/
def P504754238633652839.Spec : Prop :=
  ∀ n, P504754238633652839.a n = A392237 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P504754238633652839.correct : P504754238633652839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392237] [A392237.P504754238633652839.a, A392237.P2178225879805223355.a] [A286954, A286954.P6025142867200452986.a, A291063, A291063.P15940287224991673704.a]

end A392237

/-! ## A392237.P1687921406833797767

`A002522(A286954(n+1))`
-/

namespace A392237.P1687921406833797767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A286954 (n + 1)).toNat

end

end A392237.P1687921406833797767

namespace A392237

/-- `A002522(A286954(n+1))` -/
def P1687921406833797767.Spec : Prop :=
  ∀ n, P1687921406833797767.a n = A392237 (n + 1)

end A392237

/-! ## A392237.P18136787113928260958

`A098749(A291063(n+2))`
-/

namespace A392237.P18136787113928260958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098749 (A291063 (n + 2)).toNat

end

end A392237.P18136787113928260958

namespace A392237

/-- `A098749(A291063(n+2))` -/
def P18136787113928260958.Spec : Prop :=
  ∀ n, P18136787113928260958.a n = A392237 (n + 1)

end A392237

/-! ## A392237.P8937611248571863809

`A261327(2*(A291063(2+n)-1))`
-/

namespace A392237.P8937611248571863809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261327 (2 * (A291063 (2 + n) - 1)).toNat

end

end A392237.P8937611248571863809

namespace A392237

/-- `A261327(2*(A291063(2+n)-1))` -/
def P8937611248571863809.Spec : Prop :=
  ∀ n, P8937611248571863809.a n = A392237 (n + 1)

end A392237

/-!
# A392240: Largest prime factor of 6*n+1.

The programs for A392240, the canonical program `A392240.P12035626656294445076` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392240 has offset 1).

The definition of A392240 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392240.P12035626656294445076

`A006530(A016921(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A392240

/-- `A006530(A016921(n+1))` -/
def P12035626656294445076.Spec : Prop :=
  ∀ n, P12035626656294445076.a n = A392240 (n + 1)

theorem P12035626656294445076.correct : P12035626656294445076.Spec := by
  intro n
  simp only [A392240, Nat.add_sub_cancel]

end A392240

/-! ## A392240.P7147358536161925650

`A006530(6*(n+1)+1)`
-/

namespace A392240.P7147358536161925650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (6 * (n + 1) + 1)

end

end A392240.P7147358536161925650

namespace A392240

/-- `A006530(6*(n+1)+1)` -/
def P7147358536161925650.Spec : Prop :=
  ∀ n, P7147358536161925650.a n = A392240 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7147358536161925650.correct : P7147358536161925650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392240] [A392240.P7147358536161925650.a, A392240.P12035626656294445076.a] [A006530, A006530.P7497384957521200611.a, A016921, A016921.P18318603358862595186.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A392240

/-! ## A392240.P479232782503684535

`A076569(3*n+1)`
-/

namespace A392240.P479232782503684535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076569 (3 * n + 1)

end

end A392240.P479232782503684535

namespace A392240

/-- `A076569(3*n+1)` -/
def P479232782503684535.Spec : Prop :=
  ∀ n, P479232782503684535.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P8714547831907907190

`A076565(3*(1+n))`
-/

namespace A392240.P8714547831907907190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076565 (3 * (1 + n))

end

end A392240.P8714547831907907190

namespace A392240

/-- `A076565(3*(1+n))` -/
def P8714547831907907190.Spec : Prop :=
  ∀ n, P8714547831907907190.a n = A392240 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8714547831907907190.correct : P8714547831907907190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392240] [A392240.P8714547831907907190.a, A392240.P12035626656294445076.a] [A006530, A006530.P7497384957521200611.a, A016921, A016921.P18318603358862595186.a, A076565, A076565.P14706420899526487685.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A392240

/-! ## A392240.P13437461989704959760

`A076567(2+n*3)`
-/

namespace A392240.P13437461989704959760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076567 (2 + n * 3)

end

end A392240.P13437461989704959760

namespace A392240

/-- `A076567(2+n*3)` -/
def P13437461989704959760.Spec : Prop :=
  ∀ n, P13437461989704959760.a n = A392240 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13437461989704959760.correct : P13437461989704959760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392240] [A392240.P13437461989704959760.a, A392240.P12035626656294445076.a] [A006530, A006530.P7497384957521200611.a, A016921, A016921.P18318603358862595186.a, A076567, A076567.P1168870904317662066.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A076565, A076565.P14706420899526487685.a]

end A392240

/-! ## A392240.P2945910523485993189

`A076566(6*(n+1))`
-/

namespace A392240.P2945910523485993189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076566 (6 * (n + 1))

end

end A392240.P2945910523485993189

namespace A392240

/-- `A076566(6*(n+1))` -/
def P2945910523485993189.Spec : Prop :=
  ∀ n, P2945910523485993189.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P9490756645162592296

`A076568(A016969(n))`
-/

namespace A392240.P9490756645162592296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076568 (A016969 n).toNat

end

end A392240.P9490756645162592296

namespace A392240

/-- `A076568(A016969(n))` -/
def P9490756645162592296.Spec : Prop :=
  ∀ n, P9490756645162592296.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P9531076263502873570

`A111089(A271114(n+1))`
-/

namespace A392240.P9531076263502873570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (A271114 (n + 1)).toNat

end

end A392240.P9531076263502873570

namespace A392240

/-- `A111089(A271114(n+1))` -/
def P9531076263502873570.Spec : Prop :=
  ∀ n, P9531076263502873570.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P6983095353244128698

`A081812(A017545(n+1))`
-/

namespace A392240.P6983095353244128698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081812 (A017545 (n + 1)).toNat

end

end A392240.P6983095353244128698

namespace A392240

/-- `A081812(A017545(n+1))` -/
def P6983095353244128698.Spec : Prop :=
  ∀ n, P6983095353244128698.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P4957521013723326089

`A085392(A063140(n+2))`
-/

namespace A392240.P4957521013723326089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (A063140 (n + 2)).toNat

end

end A392240.P4957521013723326089

namespace A392240

/-- `A085392(A063140(n+2))` -/
def P4957521013723326089.Spec : Prop :=
  ∀ n, P4957521013723326089.a n = A392240 (n + 1)

end A392240

/-! ## A392240.P3468296282774158035

`A085392(A270700(n+1))`
-/

namespace A392240.P3468296282774158035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (A270700 (n + 1)).toNat

end

end A392240.P3468296282774158035

namespace A392240

/-- `A085392(A270700(n+1))` -/
def P3468296282774158035.Spec : Prop :=
  ∀ n, P3468296282774158035.a n = A392240 (n + 1)

end A392240

/-!
# A392243: a(n) = Sum_{i=1..n} i*(-1)^ceiling(sqrt(i)).

The programs for A392243, the canonical program `A392243.P8467302254302906154` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392243 has offset 1).

The definition of A392243 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392243.P8467302254302906154

`∑[(n+1)*A033999(ceil(sqrt(n+1)))]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A392243

/-- `∑[(n+1)*A033999(ceil(sqrt(n+1)))]` -/
def P8467302254302906154.Spec : Prop :=
  ∀ n, P8467302254302906154.a n = A392243 (n + 1)

theorem P8467302254302906154.correct : P8467302254302906154.Spec := by
  intro n
  simp only [A392243, Nat.add_sub_cancel]

end A392243

/-! ## A392243.P9908789462759027998

`∑[(n+1)/A033999(A006218(n)+1)]`
-/

namespace A392243.P9908789462759027998
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A033999 (A006218 n + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392243.P9908789462759027998

namespace A392243

/-- `∑[(n+1)/A033999(A006218(n)+1)]` -/
def P9908789462759027998.Spec : Prop :=
  ∀ n, P9908789462759027998.a n = (A392243 (n + 1) : ℚ)

end A392243

/-! ## A392243.P5365631009384655414

`∑[(n+1)/A033999(A076240(2*(n+2))²)]`
-/

namespace A392243.P5365631009384655414
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A033999 (A076240 (2 * (n + 2)) ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392243.P5365631009384655414

namespace A392243

/-- `∑[(n+1)/A033999(A076240(2*(n+2))²)]` -/
def P5365631009384655414.Spec : Prop :=
  ∀ n, P5365631009384655414.a n = (A392243 (n + 1) : ℚ)

end A392243

/-!
# A392244: Number of primes of the form b^2 + (b+1)^2 for b <= 10^n.

The programs for A392244, there is no canonical definition to state claims against.
-/

/-! ## A392244.P16985434899050624861

`A076436(A004987(n)+n)`
-/

namespace A392244.P16985434899050624861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076436 (A004987 n + (n : ℤ)).toNat

end

end A392244.P16985434899050624861

/-!
# A392245: Number computed by Wolfram's 2-state 2-symbol Turing machine 1285 when started with n on the tape.

The programs for A392245, there is no canonical definition to state claims against.
-/

/-! ## A392245.P9420753730552298992

`and(1+n, A396674(n+1))`
-/

namespace A392245.P9420753730552298992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 + n : ℤ) (A396674 (n + 1))

end

end A392245.P9420753730552298992

/-! ## A392245.P239726585236143045

`A129760(A396674(n+1))`
-/

namespace A392245.P239726585236143045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129760 (A396674 (n + 1)).toNat

end

end A392245.P239726585236143045

/-! ## A392245.P17877016416419413051

`A352729(A396674(1+n)-1)`
-/

namespace A392245.P17877016416419413051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352729 (A396674 (1 + n) - 1).toNat

end

end A392245.P17877016416419413051

/-! ## A392245.P17738839781956924201

`floor(A393292(A396674(2*n+3))/2)`
-/

namespace A392245.P17738839781956924201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A393292 (A396674 (2 * n + 3)).toNat : ℚ) / 2⌋

end

end A392245.P17738839781956924201

/-! ## A392245.P18308272735936285374

`A393292(A396674(n+1))-A166486(A023443(3*n+4))`
-/

namespace A392245.P18308272735936285374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393292 (A396674 (n + 1)).toNat - A166486 (A023443 (3 * n + 4)).toNat

end

end A392245.P18308272735936285374

/-!
# A392249: Numbers k such that k-1 is a perfect square and k+1 is prime.

The programs for A392249, there is no canonical definition to state claims against.
-/

/-! ## A392249.P8642381195824117070

`A067201(n+1)²+1`
-/

namespace A392249.P8642381195824117070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067201 (n + 1) ^ 2 + 1

end

end A392249.P8642381195824117070

/-! ## A392249.P93153983767239518

`A056899(1+n)-1`
-/

namespace A392249.P93153983767239518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056899 (1 + n) - 1

end

end A392249.P93153983767239518

/-! ## A392249.P17032554183154496609

`xor(2, A056899(n+1))+1`
-/

namespace A392249.P17032554183154496609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A056899 (n + 1)) + 1

end

end A392249.P17032554183154496609

/-! ## A392249.P16526875988470567557

`record[A056899(A291769(n))-1]`
-/

namespace A392249.P16526875988470567557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056899 (A291769 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392249.P16526875988470567557

/-! ## A392249.P1799150219903325469

`A002522(A067201(n+1))`
-/

namespace A392249.P1799150219903325469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A067201 (n + 1)).toNat

end

end A392249.P1799150219903325469

/-! ## A392249.P4405651057299867865

`∩[A163492(n+1), A002522(n)]`
-/

namespace A392249.P4405651057299867865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P4405651057299867865

/-! ## A392249.P1395292575447445110

`∩[A163492(n+1), A081346(n)]`
-/

namespace A392249.P1395292575447445110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081346 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P1395292575447445110

/-! ## A392249.P13116278934915482710

`∩[A163492(n+1), A105770(n)]`
-/

namespace A392249.P13116278934915482710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105770 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P13116278934915482710

/-! ## A392249.P6961789467395053951

`A160457(A067201(n+1)+1)`
-/

namespace A392249.P6961789467395053951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160457 (A067201 (n + 1) + 1).toNat

end

end A392249.P6961789467395053951

/-! ## A392249.P310212440318797523

`∩[A329582(n+1), A002522(n)]`
-/

namespace A392249.P310212440318797523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329582 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P310212440318797523

/-! ## A392249.P302960248026127211

`∩[A329582(n+1), A081346(n)]`
-/

namespace A392249.P302960248026127211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329582 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081346 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P302960248026127211

/-! ## A392249.P1733312882680358114

`∩[A163492(n+1), A363283(n+1)]`
-/

namespace A392249.P1733312882680358114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P1733312882680358114

/-! ## A392249.P2163735132241108429

`∩[A329582(n+1), A363283(n+1)]`
-/

namespace A392249.P2163735132241108429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329582 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392249.P2163735132241108429

/-! ## A392249.P9960137546509007002

`p?[n²+2]-1`
-/

namespace A392249.P9960137546509007002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1

end

end A392249.P9960137546509007002

/-!
# A392250: a(n) = Sum_{k=0..floor(n/2)} binomial(k,2*(n-2*k)).

The programs for A392250, the canonical program `A392250.P7558612081347904618` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392250 has offset 0).

The definition of A392250 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#, 2*(n-2*#))]` (program `A392250.P7558612081347904618`, by `A392250.P7558612081347904618.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392250.P14116822937811271695

`ogf((1-x^2)/(1-2x^2+x^4-x^5))`
-/

namespace A392250.P14116822937811271695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, 0, -2, 0, 1, -1] n

end

end A392250.P14116822937811271695

namespace A392250

/-- `ogf((1-x^2)/(1-2x^2+x^4-x^5))` -/
def P14116822937811271695.Spec : Prop :=
  ∀ n, P14116822937811271695.a n = A392250 n

end A392250

/-! ## A392250.P897853649052432994

`2*a(n-2)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1`
-/

namespace A392250.P897853649052432994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 1] fun n a =>
  2 * a (n - 2) - a (n - 4) + a (n - 5)

end

end A392250.P897853649052432994

namespace A392250

/-- `2*a(n-2)-a(n-4)+a(n-5)` -/
def P897853649052432994.Spec : Prop :=
  ∀ n, P897853649052432994.a n = A392250 n

end A392250

/-! ## A392250.P7558612081347904618

`∑{#}[floor(n/2), C(#, 2*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392250

/-- `∑{#}[floor(n/2), C(#, 2*(n-2*#))]` -/
def P7558612081347904618.Spec : Prop :=
  ∀ n, (P7558612081347904618.a n : ℤ) = A392250 n

theorem P7558612081347904618.correct : P7558612081347904618.Spec := by
  intro n
  simp only [A392250]

end A392250

/-! ## A392250.P6934271358359371202

`A017827(2*n)`
-/

namespace A392250.P6934271358359371202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017827 (2 * n)

end

end A392250.P6934271358359371202

namespace A392250

/-- `A017827(2*n)` -/
def P6934271358359371202.Spec : Prop :=
  ∀ n, P6934271358359371202.a n = A392250 n

end A392250

/-! ## A392250.P13823596905291538380

`A127839(2*(n+3))`
-/

namespace A392250.P13823596905291538380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127839 (2 * (n + 3))

end

end A392250.P13823596905291538380

namespace A392250

/-- `A127839(2*(n+3))` -/
def P13823596905291538380.Spec : Prop :=
  ∀ n, P13823596905291538380.a n = A392250 n

end A392250

/-! ## A392250.P6072758794283169649

`Δ[A124789(2*n+3)]`
-/

namespace A392250.P6072758794283169649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124789 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392250.P6072758794283169649

namespace A392250

/-- `Δ[A124789(2*n+3)]` -/
def P6072758794283169649.Spec : Prop :=
  ∀ n, P6072758794283169649.a n = A392250 n

end A392250

/-! ## A392250.P14246665019976080639

`A124746(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A392250.P14246665019976080639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A124746 (2 * n) - a (n - 1)

end

end A392250.P14246665019976080639

namespace A392250

/-- `A124746(2*n)-a(n-1)` -/
def P14246665019976080639.Spec : Prop :=
  ∀ n, P14246665019976080639.a n = A392250 n

end A392250

/-!
# A392251: a(n) = Sum_{k=0..floor(n/2)} (k+1) * binomial(k,2*(n-2*k)).

The programs for A392251, the canonical program `A392251.P7977411306237090907` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392251 has offset 0).

The definition of A392251 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), (#+1)*C(#, 2*(n-2*#))]` (program `A392251.P7977411306237090907`, by `A392251.P7977411306237090907.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392251.P1812008968534068910

`ogf((1-2x^2+x^4+x^5)/(1-4x^2+6x^4-2x^5-4x^6+4x^7+x^8-2x^9+x^10))`
-/

namespace A392251.P1812008968534068910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, 1, 1] [1, 0, -4, 0, 6, -2, -4, 4, 1, -2, 1] n

end

end A392251.P1812008968534068910

namespace A392251

/-- `ogf((1-2x^2+x^4+x^5)/(1-4x^2+6x^4-2x^5-4x^6+4x^7+x^8-2x^9+x^10))` -/
def P1812008968534068910.Spec : Prop :=
  ∀ n, P1812008968534068910.a n = A392251 n

end A392251

/-! ## A392251.P7977411306237090907

`∑{#}[floor(n/2), (#+1)*C(#, 2*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392251

/-- `∑{#}[floor(n/2), (#+1)*C(#, 2*(n-2*#))]` -/
def P7977411306237090907.Spec : Prop :=
  ∀ n, (P7977411306237090907.a n : ℤ) = A392251 n

theorem P7977411306237090907.correct : P7977411306237090907.Spec := by
  intro n
  simp only [A392251]

end A392251

/-!
# A392252: a(n) = Sum_{k=0..floor(n/2)} binomial(k+2,2) * binomial(k,2*(n-2*k)).

The programs for A392252, the canonical program `A392252.P13409112181282924934` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392252 has offset 0).

The definition of A392252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+2, 2)*C(#, 2*(n-2*#))]` (program `A392252.P13409112181282924934`, by `A392252.P13409112181282924934.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392252.P1629914195034651432

`ogf((1-3x^2+3x^4+3x^5-x^6-3x^7)/(1-6x^2+15x^4-3x^5-20x^6+12x^7+15x^8-18x^9-3x^10+12x^11-5x^12-3x^13+3x^14-x^15))`
-/

namespace A392252.P1629914195034651432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, 0, 3, 3, -1, -3] [1, 0, -6, 0, 15, -3, -20, 12, 15, -18, -3, 12, -5, -3, 3, -1] n

end

end A392252.P1629914195034651432

namespace A392252

/-- `ogf((1-3x^2+3x^4+3x^5-x^6-3x^7)/(1-6x^2+15x^4-3x^5-20x^6+12x^7+15x^8-18x^9-3x^10+12x^11-5x^12-3x^13+3x^14-x^15))` -/
def P1629914195034651432.Spec : Prop :=
  ∀ n, P1629914195034651432.a n = A392252 n

end A392252

/-! ## A392252.P13409112181282924934

`∑{#}[floor(n/2), C(#+2, 2)*C(#, 2*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392252

/-- `∑{#}[floor(n/2), C(#+2, 2)*C(#, 2*(n-2*#))]` -/
def P13409112181282924934.Spec : Prop :=
  ∀ n, (P13409112181282924934.a n : ℤ) = A392252 n

theorem P13409112181282924934.correct : P13409112181282924934.Spec := by
  intro n
  simp only [A392252]

end A392252

/-!
# A392253: a(n) = Sum_{k=0..floor(n/2)} binomial(k,3*(n-2*k)).

The programs for A392253, the canonical program `A392253.P7747716415958909875` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392253 has offset 0).

The definition of A392253 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#, 3*(n-2*#))]` (program `A392253.P7747716415958909875`, by `A392253.P7747716415958909875.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392253.P14089259677435837634

`ogf((1-2x^2+x^4)/(1-3x^2+3x^4-x^6-x^7))`
-/

namespace A392253.P14089259677435837634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, 1] [1, 0, -3, 0, 3, 0, -1, -1] n

end

end A392253.P14089259677435837634

namespace A392253

/-- `ogf((1-2x^2+x^4)/(1-3x^2+3x^4-x^6-x^7))` -/
def P14089259677435837634.Spec : Prop :=
  ∀ n, P14089259677435837634.a n = A392253 n

end A392253

/-! ## A392253.P1575022005452008621

`3*a(n-2)-3*a(n-4)+a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1, a(5)=0, a(6)=1`
-/

namespace A392253.P1575022005452008621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 1, 0, 1] fun n a =>
  3 * a (n - 2) - 3 * a (n - 4) + a (n - 6) + a (n - 7)

end

end A392253.P1575022005452008621

namespace A392253

/-- `3*a(n-2)-3*a(n-4)+a(n-6)+a(n-7)` -/
def P1575022005452008621.Spec : Prop :=
  ∀ n, P1575022005452008621.a n = A392253 n

end A392253

/-! ## A392253.P7747716415958909875

`∑{#}[floor(n/2), C(#, 3*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392253

/-- `∑{#}[floor(n/2), C(#, 3*(n-2*#))]` -/
def P7747716415958909875.Spec : Prop :=
  ∀ n, (P7747716415958909875.a n : ℤ) = A392253 n

theorem P7747716415958909875.correct : P7747716415958909875.Spec := by
  intro n
  simp only [A392253]

end A392253

/-! ## A392253.P9167821167718504147

`A017847(3*n)`
-/

namespace A392253.P9167821167718504147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017847 (3 * n)

end

end A392253.P9167821167718504147

namespace A392253

/-- `A017847(3*n)` -/
def P9167821167718504147.Spec : Prop :=
  ∀ n, P9167821167718504147.a n = A392253 n

end A392253

/-! ## A392253.P6098114473993699895

`A127841(3*n+8)`
-/

namespace A392253.P6098114473993699895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127841 (3 * n + 8)

end

end A392253.P6098114473993699895

namespace A392253

/-- `A127841(3*n+8)` -/
def P6098114473993699895.Spec : Prop :=
  ∀ n, P6098114473993699895.a n = A392253 n

end A392253

/-! ## A392253.P17037754536007430145

`Δ[A376647(3*n+4)]`
-/

namespace A392253.P17037754536007430145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376647 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392253.P17037754536007430145

namespace A392253

/-- `Δ[A376647(3*n+4)]` -/
def P17037754536007430145.Spec : Prop :=
  ∀ n, P17037754536007430145.a n = A392253 n

end A392253

/-!
# A392254: a(n) = Sum_{k=0..floor(n/2)} (k+1) * binomial(k,3*(n-2*k)).

The programs for A392254, the canonical program `A392254.P16634410931546868881` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392254 has offset 0).

The definition of A392254 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), (#+1)*C(#, 3*(n-2*#))]` (program `A392254.P16634410931546868881`, by `A392254.P16634410931546868881.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392254.P12710275173232836667

`ogf((1-4x^2+6x^4-4x^6+2x^7+x^8-2x^9)/(1-6x^2+15x^4-20x^6-2x^7+15x^8+6x^9-6x^10-6x^11+x^12+2x^13+x^14))`
-/

namespace A392254.P12710275173232836667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 0, 6, 0, -4, 2, 1, -2] [1, 0, -6, 0, 15, 0, -20, -2, 15, 6, -6, -6, 1, 2, 1] n

end

end A392254.P12710275173232836667

namespace A392254

/-- `ogf((1-4x^2+6x^4-4x^6+2x^7+x^8-2x^9)/(1-6x^2+15x^4-20x^6-2x^7+15x^8+6x^9-6x^10-6x^11+x^12+2x^13+x^14))` -/
def P12710275173232836667.Spec : Prop :=
  ∀ n, P12710275173232836667.a n = A392254 n

end A392254

/-! ## A392254.P16634410931546868881

`∑{#}[floor(n/2), (#+1)*C(#, 3*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392254

/-- `∑{#}[floor(n/2), (#+1)*C(#, 3*(n-2*#))]` -/
def P16634410931546868881.Spec : Prop :=
  ∀ n, (P16634410931546868881.a n : ℤ) = A392254 n

theorem P16634410931546868881.correct : P16634410931546868881.Spec := by
  intro n
  simp only [A392254]

end A392254

/-! ## A392254.P7334771320149865892

`A279346(A000079(n+1))*A392253(n)`
-/

namespace A392254.P7334771320149865892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279346 (A000079 (n + 1)).toNat * A392253 n

end

end A392254.P7334771320149865892

namespace A392254

/-- `A279346(A000079(n+1))*A392253(n)` -/
def P7334771320149865892.Spec : Prop :=
  ∀ n, P7334771320149865892.a n = A392254 n

end A392254

/-!
# A392255: a(n) = Sum_{k=0..floor(n/2)} binomial(k+2,2) * binomial(k,3*(n-2*k)).

The programs for A392255, the canonical program `A392255.P4950539925146357485` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392255 has offset 0).

The definition of A392255 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+2, 2)*C(#, 3*(n-2*#))]` (program `A392255.P4950539925146357485`, by `A392255.P4950539925146357485.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392255.P4950539925146357485

`∑{#}[floor(n/2), C(#+2, 2)*C(#, 3*(n-2*#))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392255

/-- `∑{#}[floor(n/2), C(#+2, 2)*C(#, 3*(n-2*#))]` -/
def P4950539925146357485.Spec : Prop :=
  ∀ n, (P4950539925146357485.a n : ℤ) = A392255 n

theorem P4950539925146357485.correct : P4950539925146357485.Spec := by
  intro n
  simp only [A392255]

end A392255

/-!
# A392257: Smallest value of rad(t*(n-t)) where t is coprime to n and in the range 1 <= t <= n/2 where rad = A007947.

The programs for A392257, there is no canonical definition to state claims against.
-/

/-! ## A392257.P3271116606780465357

`A147298(2+n)/A007947(n+2)`
-/

namespace A392257.P3271116606780465357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147298 (2 + n) : ℚ) / (A007947 (n + 2) : ℚ)

end

end A392257.P3271116606780465357

/-! ## A392257.P13641806730913490602

`gcd(A084715(n+2), A147298(n+2))`
-/

namespace A392257.P13641806730913490602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084715 (n + 2)) (A147298 (n + 2))

end

end A392257.P13641806730913490602

/-! ## A392257.P12050851038433679237

`A007947(n+1)-A369135(n)%A374211(n+1)`
-/

namespace A392257.P12050851038433679237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - Int.tmod (A369135 n) (A374211 (n + 1))

end

end A392257.P12050851038433679237

/-! ## A392257.P8856440690596486374

`∏{p}[n+1, #]-A122287(A356302(2*(n+1)))`
-/

namespace A392257.P8856440690596486374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) - A122287 (A356302 (2 * (n + 1))).toNat

end

end A392257.P8856440690596486374

/-! ## A392257.P6464946660242037722

`A007947(n+1)-A008437(A001631(n))`
-/

namespace A392257.P6464946660242037722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) - A008437 (A001631 n).toNat

end

end A392257.P6464946660242037722

/-!
# A392261: Array read by antidiagonals: Place k points in general position on each side of a regular n-gon and join every pair of the k*n boundary points by a chord; T(n,k) (n >= 3, k >= 0) gives the number of vertices in the resulting planar graph.

The programs for A392261, there is no canonical definition to state claims against.
-/

/-! ## A392261.P10021621321738617007

`A392282(n+3)+1-A392228(n+3)`
-/

namespace A392261.P10021621321738617007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392282 (n + 3) + 1 - A392228 (n + 3)

end

end A392261.P10021621321738617007

/-!
# A392262: Even composite numbers that are squarefree or powers of 2.

The programs for A392262, the canonical program `A392262.P15746952953362006359` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392262 has offset 1).

The definition of A392262 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9941 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392262.P5038266700801266013

`filter[2*(n+2), A340596(#)]`
-/

namespace A392262.P5038266700801266013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340596 (f1 j) = 1) n)

end

end A392262.P5038266700801266013

namespace A392262

/-- `filter[2*(n+2), A340596(#)]` -/
def P5038266700801266013.Spec : Prop :=
  ∀ n, (P5038266700801266013.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P9348005623208600639

`2*(2+eq[1, A340654(2*(n+2))])`
-/

namespace A392262.P9348005623208600639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340654 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A392262.P9348005623208600639

namespace A392262

/-- `2*(2+eq[1, A340654(2*(n+2))])` -/
def P9348005623208600639.Spec : Prop :=
  ∀ n, (P9348005623208600639.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P15746952953362006359

`filter[A367586(n+3), A353627(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A392262

/-- `filter[A367586(n+3), A353627(#)]` -/
def P15746952953362006359.Spec : Prop :=
  ∀ n, P15746952953362006359.a n = A392262 (n + 1)

theorem P15746952953362006359.correct : P15746952953362006359.Spec := by
  intro n
  simp only [A392262, Nat.add_sub_cancel]

end A392262

/-! ## A392262.P11490453526054986570

`∩[2*n, A388427(n+1)]`
-/

namespace A392262.P11490453526054986570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P11490453526054986570

namespace A392262

/-- `∩[2*n, A388427(n+1)]` -/
def P11490453526054986570.Spec : Prop :=
  ∀ n, (P11490453526054986570.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P13598658566703554878

`filter[A388427(n+1), A373252(#)]`
-/

namespace A392262.P13598658566703554878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373252 (f1 j).toNat = 1) n)

end

end A392262.P13598658566703554878

namespace A392262

/-- `filter[A388427(n+1), A373252(#)]` -/
def P13598658566703554878.Spec : Prop :=
  ∀ n, P13598658566703554878.a n = A392262 (n + 1)

end A392262

/-! ## A392262.P1708998092224013502

`∩[A388427(n+1), A004271(n)]`
-/

namespace A392262.P1708998092224013502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004271 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P1708998092224013502

namespace A392262

/-- `∩[A388427(n+1), A004271(n)]` -/
def P1708998092224013502.Spec : Prop :=
  ∀ n, (P1708998092224013502.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P2083201707489456882

`∩[A388427(n+1), A004275(n)]`
-/

namespace A392262.P2083201707489456882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P2083201707489456882

namespace A392262

/-- `∩[A388427(n+1), A004275(n)]` -/
def P2083201707489456882.Spec : Prop :=
  ∀ n, (P2083201707489456882.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P3612479344462314783

`∩[A388427(n+1), A004277(n)]`
-/

namespace A392262.P3612479344462314783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P3612479344462314783

namespace A392262

/-- `∩[A388427(n+1), A004277(n)]` -/
def P3612479344462314783.Spec : Prop :=
  ∀ n, (P3612479344462314783.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P17390087333756224136

`∩[A388427(n+1), A004279(n)]`
-/

namespace A392262.P17390087333756224136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004279 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P17390087333756224136

namespace A392262

/-- `∩[A388427(n+1), A004279(n)]` -/
def P17390087333756224136.Spec : Prop :=
  ∀ n, (P17390087333756224136.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P4299788025443669750

`∩[A388427(n+1), A005843(n)]`
-/

namespace A392262.P4299788025443669750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P4299788025443669750

namespace A392262

/-- `∩[A388427(n+1), A005843(n)]` -/
def P4299788025443669750.Spec : Prop :=
  ∀ n, (P4299788025443669750.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P2377146003772777252

`∩[A388427(n+1), A103517(n)]`
-/

namespace A392262.P2377146003772777252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P2377146003772777252

namespace A392262

/-- `∩[A388427(n+1), A103517(n)]` -/
def P2377146003772777252.Spec : Prop :=
  ∀ n, (P2377146003772777252.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P2734621177657543361

`∩[A388427(n+1), A004272(n)]`
-/

namespace A392262.P2734621177657543361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004272 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P2734621177657543361

namespace A392262

/-- `∩[A388427(n+1), A004272(n)]` -/
def P2734621177657543361.Spec : Prop :=
  ∀ n, (P2734621177657543361.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P9176375899692788319

`∩[2*n, A303554(n+3)]`
-/

namespace A392262.P9176375899692788319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392262.P9176375899692788319

namespace A392262

/-- `∩[2*n, A303554(n+3)]` -/
def P9176375899692788319.Spec : Prop :=
  ∀ n, (P9176375899692788319.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P5659127533121904425

`filter[A303554(n+3), A373252(#)]`
-/

namespace A392262.P5659127533121904425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373252 (f1 j).toNat = 1) n)

end

end A392262.P5659127533121904425

namespace A392262

/-- `filter[A303554(n+3), A373252(#)]` -/
def P5659127533121904425.Spec : Prop :=
  ∀ n, P5659127533121904425.a n = A392262 (n + 1)

end A392262

/-! ## A392262.P17911141922317807782

`filter[A065200(n+3), A373252(#)]`
-/

namespace A392262.P17911141922317807782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065200 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373252 (f1 j).toNat = 1) n)

end

end A392262.P17911141922317807782

namespace A392262

/-- `filter[A065200(n+3), A373252(#)]` -/
def P17911141922317807782.Spec : Prop :=
  ∀ n, P17911141922317807782.a n = A392262 (n + 1)

end A392262

/-! ## A392262.P17147573349440686778

`eq[A105234(n), A111113(n)]`
-/

namespace A392262.P17147573349440686778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105234 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111113 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A392262.P17147573349440686778

namespace A392262

/-- `eq[A105234(n), A111113(n)]` -/
def P17147573349440686778.Spec : Prop :=
  ∀ n, (P17147573349440686778.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P11872349272491250875

`eq[A131731(n), A388303(n)]`
-/

namespace A392262.P11872349272491250875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131731 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388303 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A392262.P11872349272491250875

namespace A392262

/-- `eq[A131731(n), A388303(n)]` -/
def P11872349272491250875.Spec : Prop :=
  ∀ n, (P11872349272491250875.a n : ℤ) = A392262 (n + 1)

end A392262

/-! ## A392262.P1179431305456086831

`filter[A388427(n+1), A059841(#)]`
-/

namespace A392262.P1179431305456086831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A392262.P1179431305456086831

namespace A392262

/-- `filter[A388427(n+1), A059841(#)]` -/
def P1179431305456086831.Spec : Prop :=
  ∀ n, P1179431305456086831.a n = A392262 (n + 1)

end A392262

/-! ## A392262.P10362528571933943907

`filter[A388427(n+1), A135528(#)]`
-/

namespace A392262.P10362528571933943907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A392262.P10362528571933943907

namespace A392262

/-- `filter[A388427(n+1), A135528(#)]` -/
def P10362528571933943907.Spec : Prop :=
  ∀ n, P10362528571933943907.a n = A392262 (n + 1)

end A392262

/-! ## A392262.P2863096725165425125

`filter[A303554(n+1), A267043(#)]`
-/

namespace A392262.P2863096725165425125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A392262.P2863096725165425125

namespace A392262

/-- `filter[A303554(n+1), A267043(#)]` -/
def P2863096725165425125.Spec : Prop :=
  ∀ n, P2863096725165425125.a n = A392262 (n + 1)

end A392262

/-!
# A392263: Numbers k such that sigma(k) = psi(k) + tau(k) + omega(k)^3.

The programs for A392263, the canonical program `A392263.P10060575615498331970` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392263 has offset 1).

The definition of A392263 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392263.P10060575615498331970

`record[lcm(13, A001248(n+1))]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A392263

/-- `record[lcm(13, A001248(n+1))]` -/
def P10060575615498331970.Spec : Prop :=
  ∀ n, (P10060575615498331970.a n : ℤ) = A392263 (n + 1)

theorem P10060575615498331970.correct : P10060575615498331970.Spec := by
  intro n
  simp only [A392263, Nat.add_sub_cancel]

end A392263

/-! ## A392263.P3610081116564058315

`∩[A030515(n+1), A152742(n)]`
-/

namespace A392263.P3610081116564058315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392263.P3610081116564058315

namespace A392263

/-- `∩[A030515(n+1), A152742(n)]` -/
def P3610081116564058315.Spec : Prop :=
  ∀ n, (P3610081116564058315.a n : ℤ) = A392263 (n + 1)

end A392263

/-! ## A392263.P14951827909368607711

`filter[A152742(n+1), A353798(#)]`
-/

namespace A392263.P14951827909368607711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353798 (f1 j).toNat = 1) n)

end

end A392263.P14951827909368607711

namespace A392263

/-- `filter[A152742(n+1), A353798(#)]` -/
def P14951827909368607711.Spec : Prop :=
  ∀ n, P14951827909368607711.a n = A392263 (n + 1)

end A392263

/-! ## A392263.P13240545309860191468

`filter[A152742(n+1), A359474(#)]`
-/

namespace A392263.P13240545309860191468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A392263.P13240545309860191468

namespace A392263

/-- `filter[A152742(n+1), A359474(#)]` -/
def P13240545309860191468.Spec : Prop :=
  ∀ n, P13240545309860191468.a n = A392263 (n + 1)

end A392263

/-! ## A392263.P10984371682571523990

`filter[A152742(n+1), A359475(#)]`
-/

namespace A392263.P10984371682571523990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A392263.P10984371682571523990

namespace A392263

/-- `filter[A152742(n+1), A359475(#)]` -/
def P10984371682571523990.Spec : Prop :=
  ∀ n, P10984371682571523990.a n = A392263 (n + 1)

end A392263

/-!
# A392264: a(n) is the least prime p such that n + p is the digit reversal of a prime.

The programs for A392264, there is no canonical definition to state claims against.
-/

/-! ## A392264.P8915534584637298718

`A020639(C(A114202(3*n+4)+A372787(n+4), 2))`
-/

namespace A392264.P8915534584637298718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.choose (A114202 (3 * n + 4) + A372787 (n + 4)).toNat 2)

end

end A392264.P8915534584637298718

/-! ## A392264.P2587721367097775533

`A053760(A400242(n)+A064289(3*n+2))`
-/

namespace A392264.P2587721367097775533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053760 (A400242 n + A064289 (3 * n + 2)).toNat

end

end A392264.P2587721367097775533

/-!
# A392265: Number of divisors d | A286708(n) such that d is also in A286708.

The programs for A392265, there is no canonical definition to state claims against.
-/

/-! ## A392265.P2132327220006286158

`A005361(A286708(n+1))-A046660(A286708(n+1))-1`
-/

namespace A392265.P2132327220006286158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A286708 (n + 1)).toNat - A046660 (A286708 (n + 1)).toNat - 1

end

end A392265.P2132327220006286158

/-! ## A392265.P5935011170604051375

`A343660(A365787(n+1))`
-/

namespace A392265.P5935011170604051375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343660 (A365787 (n + 1)).toNat

end

end A392265.P5935011170604051375

/-!
# A392266: a(n) = (3^n + 2*n*3^(n-1) - 1)/4.

The programs for A392266, the canonical program `A392266.P17295911882647806289` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392266 has offset 0).

The definition of A392266 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392266.P4035936248850932489

`ogf((x-2x^2)/(1-7x+15x^2-9x^3))`
-/

namespace A392266.P4035936248850932489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2] [1, -7, 15, -9] n

end

end A392266.P4035936248850932489

namespace A392266

/-- `ogf((x-2x^2)/(1-7x+15x^2-9x^3))` -/
def P4035936248850932489.Spec : Prop :=
  ∀ n, P4035936248850932489.a n = A392266 n

end A392266

/-! ## A392266.P17295911882647806289

`(3^n+2*n*3^(n-1)-1)/4`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392266

/-- `(3^n+2*n*3^(n-1)-1)/4` -/
def P17295911882647806289.Spec : Prop :=
  ∀ n, P17295911882647806289.a n = (A392266 n : ℚ)

end A392266

/-! ## A392266.P12054567637472284099

`∑[ogf((x-2x^2)/(1-6x+9x^2))]`
-/

namespace A392266.P12054567637472284099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2] [1, -6, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392266.P12054567637472284099

namespace A392266

/-- `∑[ogf((x-2x^2)/(1-6x+9x^2))]` -/
def P12054567637472284099.Spec : Prop :=
  ∀ n, P12054567637472284099.a n = A392266 n

end A392266

/-! ## A392266.P4315134815052723120

`∑[(3/(n+1)+3)*a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A392266.P4315134815052723120
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (3 / (n + 1 : ℚ) + 3) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392266.P4315134815052723120

namespace A392266

/-- `∑[(3/(n+1)+3)*a(n-1)]` -/
def P4315134815052723120.Spec : Prop :=
  ∀ n, P4315134815052723120.a n = (A392266 n : ℚ)

end A392266

/-! ## A392266.P6139038396248535461

`A087448(n)-A111277(n)`
-/

namespace A392266.P6139038396248535461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087448 n - A111277 n

end

end A392266.P6139038396248535461

namespace A392266

/-- `A087448(n)-A111277(n)` -/
def P6139038396248535461.Spec : Prop :=
  ∀ n, P6139038396248535461.a n = A392266 n

end A392266

/-! ## A392266.P15276248407647475416

`A082306(n)-A164039(n)`
-/

namespace A392266.P15276248407647475416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082306 n - A164039 n

end

end A392266.P15276248407647475416

namespace A392266

/-- `A082306(n)-A164039(n)` -/
def P15276248407647475416.Spec : Prop :=
  ∀ n, P15276248407647475416.a n = A392266 n

end A392266

/-! ## A392266.P3600795552741168673

`floor(A086972(n)/2)`
-/

namespace A392266.P3600795552741168673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A086972 n : ℚ) / 2⌋

end

end A392266.P3600795552741168673

namespace A392266

/-- `floor(A086972(n)/2)` -/
def P3600795552741168673.Spec : Prop :=
  ∀ n, P3600795552741168673.a n = A392266 n

end A392266

/-! ## A392266.P12939711897781372032

`A372874(n+1)-A360715(n+1)`
-/

namespace A392266.P12939711897781372032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372874 (n + 1) - A360715 (n + 1)

end

end A392266.P12939711897781372032

namespace A392266

/-- `A372874(n+1)-A360715(n+1)` -/
def P12939711897781372032.Spec : Prop :=
  ∀ n, P12939711897781372032.a n = A392266 n

end A392266

/-! ## A392266.P3901336880151413428

`A113071(n+1)-(A081038(n)+A014915(n+2))`
-/

namespace A392266.P3901336880151413428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113071 (n + 1) - (A081038 n + A014915 (n + 2))

end

end A392266.P3901336880151413428

namespace A392266

/-- `A113071(n+1)-(A081038(n)+A014915(n+2))` -/
def P3901336880151413428.Spec : Prop :=
  ∀ n, P3901336880151413428.a n = A392266 n

end A392266

/-! ## A392266.P17124901686799186406

`A020988(n)-A083586(n)`
-/

namespace A392266.P17124901686799186406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020988 n - A083586 n

end

end A392266.P17124901686799186406

namespace A392266

/-- `A020988(n)-A083586(n)` -/
def P17124901686799186406.Spec : Prop :=
  ∀ n, P17124901686799186406.a n = A392266 n

end A392266

/-!
# A392267: a(n) = Sum_{k=0..floor(2*n/3)} (k+1) * binomial(k,2*n-3*k).

The programs for A392267, the canonical program `A392267.P16792093734310696551` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392267 has offset 0).

The definition of A392267 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), (#+1)*C(#, 2*n-3*#)]` (program `A392267.P16792093734310696551`, by `A392267.P16792093734310696551.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392267.P1668953950015422929

`ogf((1-2x^2+x^3+x^4)/(1-4x^2-2x^3+6x^4+4x^5-3x^6-2x^7+x^8))`
-/

namespace A392267.P1668953950015422929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 1, 1] [1, 0, -4, -2, 6, 4, -3, -2, 1] n

end

end A392267.P1668953950015422929

namespace A392267

/-- `ogf((1-2x^2+x^3+x^4)/(1-4x^2-2x^3+6x^4+4x^5-3x^6-2x^7+x^8))` -/
def P1668953950015422929.Spec : Prop :=
  ∀ n, P1668953950015422929.a n = A392267 n

end A392267

/-! ## A392267.P16792093734310696551

`∑{#}[floor(2*n/3), (#+1)*C(#, 2*n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392267

/-- `∑{#}[floor(2*n/3), (#+1)*C(#, 2*n-3*#)]` -/
def P16792093734310696551.Spec : Prop :=
  ∀ n, (P16792093734310696551.a n : ℤ) = A392267 n

theorem P16792093734310696551.correct : P16792093734310696551.Spec := by
  intro n
  simp only [A392267]

end A392267

/-!
# A392268: a(n) = Sum_{k=0..floor(2*n/5)} (k+1) * binomial(k,2*n-5*k).

The programs for A392268, the canonical program `A392268.P13571264635298587312` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392268 has offset 0).

The definition of A392268 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), (#+1)*C(#, 2*n-5*#)]` (program `A392268.P13571264635298587312`, by `A392268.P13571264635298587312.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392268.P15239618727423796850

`ogf((1-2x^3+x^5+x^6)/(1-4x^3-2x^5+6x^6+4x^8-4x^9+x^10-2x^11+x^12))`
-/

namespace A392268.P15239618727423796850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 0, 1, 1] [1, 0, 0, -4, 0, -2, 6, 0, 4, -4, 1, -2, 1] n

end

end A392268.P15239618727423796850

namespace A392268

/-- `ogf((1-2x^3+x^5+x^6)/(1-4x^3-2x^5+6x^6+4x^8-4x^9+x^10-2x^11+x^12))` -/
def P15239618727423796850.Spec : Prop :=
  ∀ n, P15239618727423796850.a n = A392268 n

end A392268

/-! ## A392268.P13571264635298587312

`∑{#}[floor(2*n/5), (#+1)*C(#, 2*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392268

/-- `∑{#}[floor(2*n/5), (#+1)*C(#, 2*n-5*#)]` -/
def P13571264635298587312.Spec : Prop :=
  ∀ n, (P13571264635298587312.a n : ℤ) = A392268 n

theorem P13571264635298587312.correct : P13571264635298587312.Spec := by
  intro n
  simp only [A392268]

end A392268

/-!
# A392269: a(n) = Sum_{k=0..floor(2*n/3)} binomial(k+2,2) * binomial(k,2*n-3*k).

The programs for A392269, the canonical program `A392269.P18088266892522378352` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392269 has offset 0).

The definition of A392269 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(#+2, 2)*C(#, 2*n-3*#)]` (program `A392269.P18088266892522378352`, by `A392269.P18088266892522378352.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392269.P11930389034956831819

`ogf((1-3x^2+3x^3+3x^4-3x^5-x^6)/(1-6x^2-3x^3+15x^4+12x^5-17x^6-18x^7+9x^8+11x^9-3x^10-3x^11+x^12))`
-/

namespace A392269.P11930389034956831819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, 3, 3, -3, -1] [1, 0, -6, -3, 15, 12, -17, -18, 9, 11, -3, -3, 1] n

end

end A392269.P11930389034956831819

namespace A392269

/-- `ogf((1-3x^2+3x^3+3x^4-3x^5-x^6)/(1-6x^2-3x^3+15x^4+12x^5-17x^6-18x^7+9x^8+11x^9-3x^10-3x^11+x^12))` -/
def P11930389034956831819.Spec : Prop :=
  ∀ n, P11930389034956831819.a n = A392269 n

end A392269

/-! ## A392269.P18088266892522378352

`∑{#}[floor(2*n/3), C(#+2, 2)*C(#, 2*n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392269

/-- `∑{#}[floor(2*n/3), C(#+2, 2)*C(#, 2*n-3*#)]` -/
def P18088266892522378352.Spec : Prop :=
  ∀ n, (P18088266892522378352.a n : ℤ) = A392269 n

theorem P18088266892522378352.correct : P18088266892522378352.Spec := by
  intro n
  simp only [A392269]

end A392269

/-!
# A392270: a(n) = Sum_{k=0..floor(2*n/5)} binomial(k+2,2) * binomial(k,2*n-5*k).

The programs for A392270, the canonical program `A392270.P10670904554050809279` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392270 has offset 0).

The definition of A392270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(#+2, 2)*C(#, 2*n-5*#)]` (program `A392270.P10670904554050809279`, by `A392270.P10670904554050809279.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392270.P17664840323000014409

`ogf((1-3x^3+3x^5+3x^6-3x^8-x^9)/(1-6x^3-3x^5+15x^6+12x^8-20x^9+3x^10-18x^11+15x^12-6x^13+12x^14-7x^15+3x^16-3x^17+x^18))`
-/

namespace A392270.P17664840323000014409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -3, 0, 3, 3, 0, -3, -1] [1, 0, 0, -6, 0, -3, 15, 0, 12, -20, 3, -18, 15, -6, 12, -7, 3, -3, 1] n

end

end A392270.P17664840323000014409

namespace A392270

/-- `ogf((1-3x^3+3x^5+3x^6-3x^8-x^9)/(1-6x^3-3x^5+15x^6+12x^8-20x^9+3x^10-18x^11+15x^12-6x^13+12x^14-7x^15+3x^16-3x^17+x^18))` -/
def P17664840323000014409.Spec : Prop :=
  ∀ n, P17664840323000014409.a n = A392270 n

end A392270

/-! ## A392270.P10670904554050809279

`∑{#}[floor(2*n/5), C(#+2, 2)*C(#, 2*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392270

/-- `∑{#}[floor(2*n/5), C(#+2, 2)*C(#, 2*n-5*#)]` -/
def P10670904554050809279.Spec : Prop :=
  ∀ n, (P10670904554050809279.a n : ℤ) = A392270 n

theorem P10670904554050809279.correct : P10670904554050809279.Spec := by
  intro n
  simp only [A392270]

end A392270

/-!
# A392271: a(n) = Sum_{k=0..floor(3*n/5)} binomial(k,3*n-5*k).

The programs for A392271, the canonical program `A392271.P16331743195658221255` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392271 has offset 0).

The definition of A392271 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/5), C(#, 3*n-5*#)]` (program `A392271.P16331743195658221255`, by `A392271.P16331743195658221255.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392271.P4360478490653510938

`ogf((1-2x^2+x^4)/(1-3x^2+3x^4-x^5-x^6))`
-/

namespace A392271.P4360478490653510938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 0, 1] [1, 0, -3, 0, 3, -1, -1] n

end

end A392271.P4360478490653510938

namespace A392271

/-- `ogf((1-2x^2+x^4)/(1-3x^2+3x^4-x^5-x^6))` -/
def P4360478490653510938.Spec : Prop :=
  ∀ n, P4360478490653510938.a n = A392271 n

end A392271

/-! ## A392271.P3563500365068188376

`3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1, a(5)=1`
-/

namespace A392271.P3563500365068188376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 1, 1] fun n a =>
  3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6)

end

end A392271.P3563500365068188376

namespace A392271

/-- `3*a(n-2)-3*a(n-4)+a(n-5)+a(n-6)` -/
def P3563500365068188376.Spec : Prop :=
  ∀ n, P3563500365068188376.a n = A392271 n

end A392271

/-! ## A392271.P16331743195658221255

`∑{#}[floor(3*n/5), C(#, 3*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392271

/-- `∑{#}[floor(3*n/5), C(#, 3*n-5*#)]` -/
def P16331743195658221255.Spec : Prop :=
  ∀ n, (P16331743195658221255.a n : ℤ) = A392271 n

theorem P16331743195658221255.correct : P16331743195658221255.Spec := by
  intro n
  simp only [A392271]

end A392271

/-! ## A392271.P10936099474981386750

`A017837(3*n)`
-/

namespace A392271.P10936099474981386750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017837 (3 * n)

end

end A392271.P10936099474981386750

namespace A392271

/-- `A017837(3*n)` -/
def P10936099474981386750.Spec : Prop :=
  ∀ n, P10936099474981386750.a n = A392271 n

end A392271

/-! ## A392271.P3892528875461171156

`A127840(3*n+7)`
-/

namespace A392271.P3892528875461171156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127840 (3 * n + 7)

end

end A392271.P3892528875461171156

namespace A392271

/-- `A127840(3*n+7)` -/
def P3892528875461171156.Spec : Prop :=
  ∀ n, P3892528875461171156.a n = A392271 n

end A392271

/-!
# A392272: a(n) = Sum_{k=0..floor(3*n/8)} binomial(k,3*n-8*k).

The programs for A392272, the canonical program `A392272.P1351638691327856429` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392272 has offset 0).

The definition of A392272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/8), C(#, 3*n-8*#)]` (program `A392272.P1351638691327856429`, by `A392272.P1351638691327856429.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392272.P11463420920717592237

`ogf((1-2x^3+x^6)/(1-3x^3+3x^6-x^8-x^9))`
-/

namespace A392272.P11463420920717592237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 0, 0, 1] [1, 0, 0, -3, 0, 0, 3, 0, -1, -1] n

end

end A392272.P11463420920717592237

namespace A392272

/-- `ogf((1-2x^3+x^6)/(1-3x^3+3x^6-x^8-x^9))` -/
def P11463420920717592237.Spec : Prop :=
  ∀ n, P11463420920717592237.a n = A392272 n

end A392272

/-! ## A392272.P715007451280986353

`3*a(n-3)-3*a(n-6)+a(n-8)+a(n-9)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=0, a(6)=1, a(7)=0, a(8)=1`
-/

namespace A392272.P715007451280986353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 0, 0, 1, 0, 1] fun n a =>
  3 * a (n - 3) - 3 * a (n - 6) + a (n - 8) + a (n - 9)

end

end A392272.P715007451280986353

namespace A392272

/-- `3*a(n-3)-3*a(n-6)+a(n-8)+a(n-9)` -/
def P715007451280986353.Spec : Prop :=
  ∀ n, P715007451280986353.a n = A392272 n

end A392272

/-! ## A392272.P1351638691327856429

`∑{#}[floor(3*n/8), C(#, 3*n-8*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392272

/-- `∑{#}[floor(3*n/8), C(#, 3*n-8*#)]` -/
def P1351638691327856429.Spec : Prop :=
  ∀ n, (P1351638691327856429.a n : ℤ) = A392272 n

theorem P1351638691327856429.correct : P1351638691327856429.Spec := by
  intro n
  simp only [A392272]

end A392272

/-! ## A392272.P13858886122191168193

`A017867(3*n)`
-/

namespace A392272.P13858886122191168193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017867 (3 * n)

end

end A392272.P13858886122191168193

namespace A392272

/-- `A017867(3*n)` -/
def P13858886122191168193.Spec : Prop :=
  ∀ n, P13858886122191168193.a n = A392272 n

end A392272

/-! ## A392272.P11372109699415595506

`A127843(1+3*(n+3))`
-/

namespace A392272.P11372109699415595506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127843 (1 + 3 * (n + 3))

end

end A392272.P11372109699415595506

namespace A392272

/-- `A127843(1+3*(n+3))` -/
def P11372109699415595506.Spec : Prop :=
  ∀ n, P11372109699415595506.a n = A392272 n

end A392272

/-!
# A392273: a(n) = Sum_{k=0..floor(n/3)} binomial(k,3*n-9*k).

The programs for A392273, the canonical program `A392273.P11778890741756494747` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392273 has offset 0).

The definition of A392273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#, 3*n-9*#)]` (program `A392273.P11778890741756494747`, by `A392273.P11778890741756494747.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392273.P10281992598543298904

`ogf((1-2x^3+x^6)/(1-3x^3+3x^6-x^9-x^10))`
-/

namespace A392273.P10281992598543298904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2, 0, 0, 1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1, -1] n

end

end A392273.P10281992598543298904

namespace A392273

/-- `ogf((1-2x^3+x^6)/(1-3x^3+3x^6-x^9-x^10))` -/
def P10281992598543298904.Spec : Prop :=
  ∀ n, P10281992598543298904.a n = A392273 n

end A392273

/-! ## A392273.P11078980793188720100

`3*a(n-3)-3*a(n-6)+a(n-9)+a(n-10)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=0, a(5)=0, a(6)=1, a(7)=0, a(8)=0, a(9)=1`
-/

namespace A392273.P11078980793188720100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 0, 0, 1, 0, 0, 1] fun n a =>
  3 * a (n - 3) - 3 * a (n - 6) + a (n - 9) + a (n - 10)

end

end A392273.P11078980793188720100

namespace A392273

/-- `3*a(n-3)-3*a(n-6)+a(n-9)+a(n-10)` -/
def P11078980793188720100.Spec : Prop :=
  ∀ n, P11078980793188720100.a n = A392273 n

end A392273

/-! ## A392273.P11778890741756494747

`∑{#}[floor(n/3), C(#, 3*n-9*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392273

/-- `∑{#}[floor(n/3), C(#, 3*n-9*#)]` -/
def P11778890741756494747.Spec : Prop :=
  ∀ n, (P11778890741756494747.a n : ℤ) = A392273 n

theorem P11778890741756494747.correct : P11778890741756494747.Spec := by
  intro n
  simp only [A392273]

end A392273

/-! ## A392273.P15410946697400783007

`A017877(3*n)`
-/

namespace A392273.P15410946697400783007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017877 (3 * n)

end

end A392273.P15410946697400783007

namespace A392273

/-- `A017877(3*n)` -/
def P15410946697400783007.Spec : Prop :=
  ∀ n, P15410946697400783007.a n = A392273 n

end A392273

/-!
# A392274: Number of length n words over the alphabet [5] such that any prefix satisfies c(1) >= c(2), c(1) >= c(3), c(2) >= c(4), c(3) >= c(5), and c(4) >= c(5), where c(i) is the number of occurrences of the letter i.

The programs for A392274, there is no canonical definition to state claims against.
-/

/-! ## A392274.P7585879244147939436

`A024417(A149771(n))`
-/

namespace A392274.P7585879244147939436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A149771 n).toNat

end

end A392274.P7585879244147939436

/-! ## A392274.P7760636417871558004

`A321018(A363441(n+1))`
-/

namespace A392274.P7760636417871558004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321018 (A363441 (n + 1)).toNat

end

end A392274.P7760636417871558004

/-! ## A392274.P14952288384698229067

`row(A000203(A320350(n)))+col(n)`
-/

namespace A392274.P14952288384698229067
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A000203 (A320350 n).toNat).toNat + SequenceMachineLib.triCol n

end

end A392274.P14952288384698229067

/-!
# A392275: The maximum exponent in the prime factorization of the smallest number whose cube is divisible by n.

The programs for A392275, the canonical program `A392275.P6230307979190573459` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392275 has offset 1).

The definition of A392275 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392275.P6230307979190573459

`ceil(A051903(n+1)/3)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392275

/-- `ceil(A051903(n+1)/3)` -/
def P6230307979190573459.Spec : Prop :=
  ∀ n, P6230307979190573459.a n = A392275 (n + 1)

theorem P6230307979190573459.correct : P6230307979190573459.Spec := by
  intro n
  simp only [A392275, Nat.add_sub_cancel]

end A392275

/-! ## A392275.P14418153660078406711

`A051903(A019555(n+1))`
-/

namespace A392275.P14418153660078406711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A019555 (n + 1)).toNat

end

end A392275.P14418153660078406711

namespace A392275

/-- `A051903(A019555(n+1))` -/
def P14418153660078406711.Spec : Prop :=
  ∀ n, P14418153660078406711.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P15349827896123103501

`A051903(A053149(n+1))/3`
-/

namespace A392275.P15349827896123103501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051903 (A053149 (n + 1)).toNat : ℚ) / 3

end

end A392275.P15349827896123103501

namespace A392275

/-- `A051903(A053149(n+1))/3` -/
def P15349827896123103501.Spec : Prop :=
  ∀ n, P15349827896123103501.a n = (A392275 (n + 1) : ℚ)

end A392275

/-! ## A392275.P11752727449987307119

`val(4*A046523(n+1), 8)`
-/

namespace A392275.P11752727449987307119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (4 * A046523 (n + 1)).toNat 8

end

end A392275.P11752727449987307119

namespace A392275

/-- `val(4*A046523(n+1), 8)` -/
def P11752727449987307119.Spec : Prop :=
  ∀ n, (P11752727449987307119.a n : ℤ) = A392275 (n + 1)

end A392275

/-! ## A392275.P6775266836534640535

`floor((A067132(n+1)+1)/3)`
-/

namespace A392275.P6775266836534640535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A067132 (n + 1) + 1 : ℚ) / 3⌋

end

end A392275.P6775266836534640535

namespace A392275

/-- `floor((A067132(n+1)+1)/3)` -/
def P6775266836534640535.Spec : Prop :=
  ∀ n, P6775266836534640535.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P4792172658318858098

`ceil((A067132(1+n)-1)/3)`
-/

namespace A392275.P4792172658318858098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A067132 (1 + n) - 1 : ℚ) / 3⌉

end

end A392275.P4792172658318858098

namespace A392275

/-- `ceil((A067132(1+n)-1)/3)` -/
def P4792172658318858098.Spec : Prop :=
  ∀ n, P4792172658318858098.a n = A392275 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4792172658318858098.correct : P4792172658318858098.Spec := by
  sequence_tactic Tactics.window7_closers_references [A392275] [A392275.P4792172658318858098.a, A392275.P6230307979190573459.a] [A051903, A051903.P2322391309586276104.a, A067132, A067132.P2149404699775634079.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A067029, A067029.P8935409760018782162.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A392275

/-! ## A392275.P2875254418314012912

`ceil(val(A046523(1+n), 2)/3)`
-/

namespace A392275.P2875254418314012912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.valuation (A046523 (1 + n)).toNat 2 : ℚ) / 3⌉

end

end A392275.P2875254418314012912

namespace A392275

/-- `ceil(val(A046523(1+n), 2)/3)` -/
def P2875254418314012912.Spec : Prop :=
  ∀ n, P2875254418314012912.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P18014018199244243577

`ceil(val(A328400(n+1), 2)/3)`
-/

namespace A392275.P18014018199244243577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.valuation (A328400 (n + 1)).toNat 2 : ℚ) / 3⌉

end

end A392275.P18014018199244243577

namespace A392275

/-- `ceil(val(A328400(n+1), 2)/3)` -/
def P18014018199244243577.Spec : Prop :=
  ∀ n, P18014018199244243577.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P7266293281963332366

`A002264(A051903(n+1)+2)`
-/

namespace A392275.P7266293281963332366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A051903 (n + 1) + 2).toNat

end

end A392275.P7266293281963332366

namespace A392275

/-- `A002264(A051903(n+1)+2)` -/
def P7266293281963332366.Spec : Prop :=
  ∀ n, P7266293281963332366.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P14747937860889276258

`A375359((n+1)/A053150(n+1))`
-/

namespace A392275.P14747937860889276258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375359 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A053150 (n + 1) : ℚ))).toNat

end

end A392275.P14747937860889276258

namespace A392275

/-- `A375359((n+1)/A053150(n+1))` -/
def P14747937860889276258.Spec : Prop :=
  ∀ n, P14747937860889276258.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P11405621274521831591

`A369165(A223491((n+1)²))`
-/

namespace A392275.P11405621274521831591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369165 (A223491 ((n + 1) ^ 2)).toNat

end

end A392275.P11405621274521831591

namespace A392275

/-- `A369165(A223491((n+1)²))` -/
def P11405621274521831591.Spec : Prop :=
  ∀ n, P11405621274521831591.a n = A392275 (n + 1)

end A392275

/-! ## A392275.P2173009173664462943

`A401505(A223491(n+1)²)`
-/

namespace A392275.P2173009173664462943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401505 (A223491 (n + 1) ^ 2).toNat

end

end A392275.P2173009173664462943

namespace A392275

/-- `A401505(A223491(n+1)²)` -/
def P2173009173664462943.Spec : Prop :=
  ∀ n, P2173009173664462943.a n = A392275 (n + 1)

end A392275

/-!
# A392276: The maximum exponent in the prime factorization of the square root of the largest square dividing n.

The programs for A392276, the canonical program `A392276.P5223539805736873685` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392276 has offset 1).

The definition of A392276 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392276.P5223539805736873685

`floor(A051903(n+1)/2)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392276

/-- `floor(A051903(n+1)/2)` -/
def P5223539805736873685.Spec : Prop :=
  ∀ n, P5223539805736873685.a n = A392276 (n + 1)

theorem P5223539805736873685.correct : P5223539805736873685.Spec := by
  intro n
  simp only [A392276, Nat.add_sub_cancel]

end A392276

/-! ## A392276.P16753283500768106537

`A051903(A000188(n+1))`
-/

namespace A392276.P16753283500768106537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A000188 (n + 1)).toNat

end

end A392276.P16753283500768106537

namespace A392276

/-- `A051903(A000188(n+1))` -/
def P16753283500768106537.Spec : Prop :=
  ∀ n, P16753283500768106537.a n = A392276 (n + 1)

end A392276

/-! ## A392276.P14280053380641311018

`A051903(A008833(n+1))/2`
-/

namespace A392276.P14280053380641311018
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051903 (A008833 (n + 1)).toNat : ℚ) / 2

end

end A392276.P14280053380641311018

namespace A392276

/-- `A051903(A008833(n+1))/2` -/
def P14280053380641311018.Spec : Prop :=
  ∀ n, P14280053380641311018.a n = (A392276 (n + 1) : ℚ)

end A392276

/-! ## A392276.P14305464390495861878

`A372602(n+1)/2`
-/

namespace A392276.P14305464390495861878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372602 (n + 1) : ℚ) / 2

end

end A392276.P14305464390495861878

namespace A392276

/-- `A372602(n+1)/2` -/
def P14305464390495861878.Spec : Prop :=
  ∀ n, P14305464390495861878.a n = (A392276 (n + 1) : ℚ)

end A392276

/-! ## A392276.P4233564809241091256

`val(A046523(n+1), 4)`
-/

namespace A392276.P4233564809241091256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (n + 1)).toNat 4

end

end A392276.P4233564809241091256

namespace A392276

/-- `val(A046523(n+1), 4)` -/
def P4233564809241091256.Spec : Prop :=
  ∀ n, (P4233564809241091256.a n : ℤ) = A392276 (n + 1)

end A392276

/-! ## A392276.P9541133425983454842

`val(A212173(n+1), 4)`
-/

namespace A392276.P9541133425983454842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A212173 (n + 1)).toNat 4

end

end A392276.P9541133425983454842

namespace A392276

/-- `val(A212173(n+1), 4)` -/
def P9541133425983454842.Spec : Prop :=
  ∀ n, (P9541133425983454842.a n : ℤ) = A392276 (n + 1)

end A392276

/-! ## A392276.P3608751722791311129

`val(A328400(n+1), 4)`
-/

namespace A392276.P3608751722791311129
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A328400 (n + 1)).toNat 4

end

end A392276.P3608751722791311129

namespace A392276

/-- `val(A328400(n+1), 4)` -/
def P3608751722791311129.Spec : Prop :=
  ∀ n, (P3608751722791311129.a n : ℤ) = A392276 (n + 1)

end A392276

/-! ## A392276.P5583685198084265700

`val(A359600(n+1), 9)`
-/

namespace A392276.P5583685198084265700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A359600 (n + 1)).toNat 9

end

end A392276.P5583685198084265700

namespace A392276

/-- `val(A359600(n+1), 9)` -/
def P5583685198084265700.Spec : Prop :=
  ∀ n, (P5583685198084265700.a n : ℤ) = A392276 (n + 1)

end A392276

/-! ## A392276.P10350400253744253486

`A004526(A051903(n+1))`
-/

namespace A392276.P10350400253744253486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A051903 (n + 1)).toNat

end

end A392276.P10350400253744253486

namespace A392276

/-- `A004526(A051903(n+1))` -/
def P10350400253744253486.Spec : Prop :=
  ∀ n, P10350400253744253486.a n = A392276 (n + 1)

end A392276

/-! ## A392276.P1980208245061029065

`A375359(A008833(n+1))`
-/

namespace A392276.P1980208245061029065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375359 (A008833 (n + 1)).toNat

end

end A392276.P1980208245061029065

namespace A392276

/-- `A375359(A008833(n+1))` -/
def P1980208245061029065.Spec : Prop :=
  ∀ n, P1980208245061029065.a n = A392276 (n + 1)

end A392276

/-! ## A392276.P5531418688026704656

`A110654(A372602(n+1))`
-/

namespace A392276.P5531418688026704656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A372602 (n + 1)).toNat

end

end A392276.P5531418688026704656

namespace A392276

/-- `A110654(A372602(n+1))` -/
def P5531418688026704656.Spec : Prop :=
  ∀ n, P5531418688026704656.a n = A392276 (n + 1)

end A392276

/-! ## A392276.P15497678600831473595

`A051903(n+1)-A375359(n+1)`
-/

namespace A392276.P15497678600831473595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1) - A375359 (n + 1)

end

end A392276.P15497678600831473595

namespace A392276

/-- `A051903(n+1)-A375359(n+1)` -/
def P15497678600831473595.Spec : Prop :=
  ∀ n, P15497678600831473595.a n = A392276 (n + 1)

end A392276

/-! ## A392276.P4538495773758363330

`val(A073039(n+1), 4)`
-/

namespace A392276.P4538495773758363330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A073039 (n + 1)).toNat 4

end

end A392276.P4538495773758363330

namespace A392276

/-- `val(A073039(n+1), 4)` -/
def P4538495773758363330.Spec : Prop :=
  ∀ n, (P4538495773758363330.a n : ℤ) = A392276 (n + 1)

end A392276

/-! ## A392276.P10608039399749134580

`A375359((n+1)²)-A375359(n+1)`
-/

namespace A392276.P10608039399749134580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375359 ((n + 1) ^ 2) - A375359 (n + 1)

end

end A392276.P10608039399749134580

namespace A392276

/-- `A375359((n+1)²)-A375359(n+1)` -/
def P10608039399749134580.Spec : Prop :=
  ∀ n, P10608039399749134580.a n = A392276 (n + 1)

end A392276

/-!
# A392277: The maximum exponent in the prime factorization of the cube root of the largest cube dividing n.

The programs for A392277, the canonical program `A392277.P7607711306588657949` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392277 has offset 1).

The definition of A392277 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392277.P7607711306588657949

`floor(A051903(n+1)/3)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392277

/-- `floor(A051903(n+1)/3)` -/
def P7607711306588657949.Spec : Prop :=
  ∀ n, P7607711306588657949.a n = A392277 (n + 1)

theorem P7607711306588657949.correct : P7607711306588657949.Spec := by
  intro n
  simp only [A392277, Nat.add_sub_cancel]

end A392277

/-! ## A392277.P7631200085309531290

`A051903(A053150(n+1))`
-/

namespace A392277.P7631200085309531290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A053150 (n + 1)).toNat

end

end A392277.P7631200085309531290

namespace A392277

/-- `A051903(A053150(n+1))` -/
def P7631200085309531290.Spec : Prop :=
  ∀ n, P7631200085309531290.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P1194395534602126606

`A051903(A008834(n+1))/3`
-/

namespace A392277.P1194395534602126606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051903 (A008834 (n + 1)).toNat : ℚ) / 3

end

end A392277.P1194395534602126606

namespace A392277

/-- `A051903(A008834(n+1))/3` -/
def P1194395534602126606.Spec : Prop :=
  ∀ n, P1194395534602126606.a n = (A392277 (n + 1) : ℚ)

end A392277

/-! ## A392277.P8227381735902598428

`val(A046523(n+1), 8)`
-/

namespace A392277.P8227381735902598428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A046523 (n + 1)).toNat 8

end

end A392277.P8227381735902598428

namespace A392277

/-- `val(A046523(n+1), 8)` -/
def P8227381735902598428.Spec : Prop :=
  ∀ n, (P8227381735902598428.a n : ℤ) = A392277 (n + 1)

end A392277

/-! ## A392277.P8431850505308954913

`A002264(A051903(n+1))`
-/

namespace A392277.P8431850505308954913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A051903 (n + 1)).toNat

end

end A392277.P8431850505308954913

namespace A392277

/-- `A002264(A051903(n+1))` -/
def P8431850505308954913.Spec : Prop :=
  ∀ n, P8431850505308954913.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P15288047650461591183

`A051900(n)%A061704(n+1)`
-/

namespace A392277.P15288047650461591183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051900 n) (A061704 (n + 1))

end

end A392277.P15288047650461591183

namespace A392277

/-- `A051900(n)%A061704(n+1)` -/
def P15288047650461591183.Spec : Prop :=
  ∀ n, P15288047650461591183.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P3448458348198940382

`A098808(n)%A061704(n+1)`
-/

namespace A392277.P3448458348198940382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098808 n) (A061704 (n + 1))

end

end A392277.P3448458348198940382

namespace A392277

/-- `A098808(n)%A061704(n+1)` -/
def P3448458348198940382.Spec : Prop :=
  ∀ n, P3448458348198940382.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P10539724182667207017

`A048694(n)%A061704(n+1)`
-/

namespace A392277.P10539724182667207017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048694 n) (A061704 (n + 1))

end

end A392277.P10539724182667207017

namespace A392277

/-- `A048694(n)%A061704(n+1)` -/
def P10539724182667207017.Spec : Prop :=
  ∀ n, P10539724182667207017.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P12511559225797754864

`A077242(n)%A061704(n+1)`
-/

namespace A392277.P12511559225797754864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077242 n) (A061704 (n + 1))

end

end A392277.P12511559225797754864

namespace A392277

/-- `A077242(n)%A061704(n+1)` -/
def P12511559225797754864.Spec : Prop :=
  ∀ n, P12511559225797754864.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P7263389738714483051

`val(A073039(n+1), 8)`
-/

namespace A392277.P7263389738714483051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A073039 (n + 1)).toNat 8

end

end A392277.P7263389738714483051

namespace A392277

/-- `val(A073039(n+1), 8)` -/
def P7263389738714483051.Spec : Prop :=
  ∀ n, (P7263389738714483051.a n : ℤ) = A392277 (n + 1)

end A392277

/-! ## A392277.P9198493811342851582

`A062737(A367620(n+1))%A061704(n+1)`
-/

namespace A392277.P9198493811342851582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062737 (A367620 (n + 1)).toNat) (A061704 (n + 1))

end

end A392277.P9198493811342851582

namespace A392277

/-- `A062737(A367620(n+1))%A061704(n+1)` -/
def P9198493811342851582.Spec : Prop :=
  ∀ n, P9198493811342851582.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P5269893719807266007

`A022184(n)%A061704(n+1)`
-/

namespace A392277.P5269893719807266007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022184 n) (A061704 (n + 1))

end

end A392277.P5269893719807266007

namespace A392277

/-- `A022184(n)%A061704(n+1)` -/
def P5269893719807266007.Spec : Prop :=
  ∀ n, P5269893719807266007.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P13570247669663360473

`A025235(n)%A061704(n+1)`
-/

namespace A392277.P13570247669663360473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025235 n) (A061704 (n + 1))

end

end A392277.P13570247669663360473

namespace A392277

/-- `A025235(n)%A061704(n+1)` -/
def P13570247669663360473.Spec : Prop :=
  ∀ n, P13570247669663360473.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P1904248399787682152

`∑{d}[n+1, A080953(#-1)*A366123((n+1)/#)]`
-/

namespace A392277.P1904248399787682152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A080953 (d - 1) * A366123 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392277.P1904248399787682152

namespace A392277

/-- `∑{d}[n+1, A080953(#-1)*A366123((n+1)/#)]` -/
def P1904248399787682152.Spec : Prop :=
  ∀ n, P1904248399787682152.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P8402012939456765516

`A033566(A194399(n+1))%A061704(n+1)`
-/

namespace A392277.P8402012939456765516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033566 (A194399 (n + 1)).toNat) (A061704 (n + 1))

end

end A392277.P8402012939456765516

namespace A392277

/-- `A033566(A194399(n+1))%A061704(n+1)` -/
def P8402012939456765516.Spec : Prop :=
  ∀ n, P8402012939456765516.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P7351060883809347121

`A000040(A194399(n+3))%A061704(n+1)`
-/

namespace A392277.P7351060883809347121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A194399 (n + 3)).toNat) (A061704 (n + 1))

end

end A392277.P7351060883809347121

namespace A392277

/-- `A000040(A194399(n+3))%A061704(n+1)` -/
def P7351060883809347121.Spec : Prop :=
  ∀ n, P7351060883809347121.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P13193629771957425672

`∑{d}[n+1, A076710(#-1)*A366123((n+1)/#)]`
-/

namespace A392277.P13193629771957425672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A076710 (d - 1) * A366123 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392277.P13193629771957425672

namespace A392277

/-- `∑{d}[n+1, A076710(#-1)*A366123((n+1)/#)]` -/
def P13193629771957425672.Spec : Prop :=
  ∀ n, P13193629771957425672.a n = A392277 (n + 1)

end A392277

/-! ## A392277.P13938914313474965994

`A338974(n)%A061704(n+1)`
-/

namespace A392277.P13938914313474965994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A338974 n) (A061704 (n + 1))

end

end A392277.P13938914313474965994

namespace A392277

/-- `A338974(n)%A061704(n+1)` -/
def P13938914313474965994.Spec : Prop :=
  ∀ n, P13938914313474965994.a n = A392277 (n + 1)

end A392277

/-!
# A392278: The maximum exponent in the prime factorization of the smallest multiple of n that is an exponentially squarefree number.

The programs for A392278, there is no canonical definition to state claims against.
-/

/-! ## A392278.P5625323097585873196

`A051903(A365684(n+1))`
-/

namespace A392278.P5625323097585873196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A365684 (n + 1)).toNat

end

end A392278.P5625323097585873196

/-! ## A392278.P10124854367203813149

`A386468(A365684(1+n))`
-/

namespace A392278.P10124854367203813149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386468 (A365684 (1 + n)).toNat

end

end A392278.P10124854367203813149

/-! ## A392278.P3332776610065377918

`∑{e}[A304180(n+1), A067535(#)]`
-/

namespace A392278.P3332776610065377918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304180 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A067535 (Nat.factorization (f1 n).natAbs p)

end

end A392278.P3332776610065377918

/-! ## A392278.P7313422123782616448

`A051903(n+1)+A010054(A121035(n+2))`
-/

namespace A392278.P7313422123782616448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1) + A010054 (A121035 (n + 2)).toNat

end

end A392278.P7313422123782616448

/-! ## A392278.P1994733395841448379

`A243113(A186116(n+1))`
-/

namespace A392278.P1994733395841448379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243113 (A186116 (n + 1)).toNat

end

end A392278.P1994733395841448379

/-!
# A392280: The maximum exponent in the prime factorization of the smallest multiple of n whose prime factorization exponents are all powers of 2.

The programs for A392280, the canonical program `A392280.P9803896424176821439` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392280 has offset 1).

The definition of A392280 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392280.P6297109615180636612

`A051903(A356194(n+1))`
-/

namespace A392280.P6297109615180636612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A356194 (n + 1)).toNat

end

end A392280.P6297109615180636612

namespace A392280

/-- `A051903(A356194(n+1))` -/
def P6297109615180636612.Spec : Prop :=
  ∀ n, P6297109615180636612.a n = A392280 (n + 1)

end A392280

/-! ## A392280.P9803896424176821439

`A053644(A372604(n+1)+A372603(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A392280

/-- `A053644(A372604(n+1)+A372603(n+1))` -/
def P9803896424176821439.Spec : Prop :=
  ∀ n, P9803896424176821439.a n = A392280 (n + 1)

theorem P9803896424176821439.correct : P9803896424176821439.Spec := by
  intro n
  simp only [A392280, Nat.add_sub_cancel]

end A392280

/-! ## A392280.P7153252143551887636

`A368781(A356194(1+n))`
-/

namespace A392280.P7153252143551887636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368781 (A356194 (1 + n)).toNat

end

end A392280.P7153252143551887636

namespace A392280

/-- `A368781(A356194(1+n))` -/
def P7153252143551887636.Spec : Prop :=
  ∀ n, P7153252143551887636.a n = A392280 (n + 1)

end A392280

/-! ## A392280.P15623644036450585101

`A368781(A102631(n+1))`
-/

namespace A392280.P15623644036450585101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368781 (A102631 (n + 1)).toNat

end

end A392280.P15623644036450585101

namespace A392280

/-- `A368781(A102631(n+1))` -/
def P15623644036450585101.Spec : Prop :=
  ∀ n, P15623644036450585101.a n = A392280 (n + 1)

end A392280

/-! ## A392280.P2535540238498080411

`A053644(A372601((n+1)²))`
-/

namespace A392280.P2535540238498080411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A372601 ((n + 1) ^ 2)).toNat

end

end A392280.P2535540238498080411

namespace A392280

/-- `A053644(A372601((n+1)²))` -/
def P2535540238498080411.Spec : Prop :=
  ∀ n, P2535540238498080411.a n = A392280 (n + 1)

end A392280

/-!
# A392281: a(n) = log_2(A392280(n)).

The programs for A392281, the canonical program `A392281.P15155535942076632488` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392281 has offset 2).

The definition of A392281 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051903, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A392281.P15155535942076632488

`A029837(A051903(n+2))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A392281

/-- `A029837(A051903(n+2))` -/
def P15155535942076632488.Spec : Prop :=
  ∀ n, P15155535942076632488.a n = A392281 (n + 2)

theorem P15155535942076632488.correct : P15155535942076632488.Spec := by
  intro n
  simp only [A392281, Nat.add_sub_cancel]

end A392281

/-! ## A392281.P6805196790114589237

`log2(A392280(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392281.P6805196790114589237
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A392280 (n + 2) : ℝ)

end

end A392281.P6805196790114589237

namespace A392281

/-- `log2(A392280(n+2))` -/
def P6805196790114589237.Spec : Prop :=
  ∀ n, P6805196790114589237.a n = (A392281 (n + 2) : ℝ)

end A392281

/-! ## A392281.P9536040921800571239

`A007814(A051903(A356194(n+2)))`
-/

namespace A392281.P9536040921800571239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A051903 (A356194 (n + 2)).toNat).toNat

end

end A392281.P9536040921800571239

namespace A392281

/-- `A007814(A051903(A356194(n+2)))` -/
def P9536040921800571239.Spec : Prop :=
  ∀ n, P9536040921800571239.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P12649905324081918389

`ceil(log2(A051903(n+2)))`
-/

namespace A392281.P12649905324081918389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A051903 (n + 2) : ℝ)⌉

end

end A392281.P12649905324081918389

namespace A392281

/-- `ceil(log2(A051903(n+2)))` -/
def P12649905324081918389.Spec : Prop :=
  ∀ n, P12649905324081918389.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P13487075056190066876

`ceil(log2(Δ[A129132(n+1)]))`
-/

namespace A392281.P13487075056190066876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (f1 (n + 1) - f1 n : ℝ)⌉

end

end A392281.P13487075056190066876

namespace A392281

/-- `ceil(log2(Δ[A129132(n+1)]))` -/
def P13487075056190066876.Spec : Prop :=
  ∀ n, P13487075056190066876.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P6541935604498842317

`A066301(2*A392280(n+2))`
-/

namespace A392281.P6541935604498842317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066301 (2 * A392280 (n + 2)).toNat

end

end A392281.P6541935604498842317

namespace A392281

/-- `A066301(2*A392280(n+2))` -/
def P6541935604498842317.Spec : Prop :=
  ∀ n, P6541935604498842317.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P15063137260564177492

`A383104(A356194(n+2))`
-/

namespace A392281.P15063137260564177492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383104 (A356194 (n + 2)).toNat

end

end A392281.P15063137260564177492

namespace A392281

/-- `A383104(A356194(n+2))` -/
def P15063137260564177492.Spec : Prop :=
  ∀ n, P15063137260564177492.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P1304490764294943580

`A049087(A124859(n+2))`
-/

namespace A392281.P1304490764294943580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049087 (A124859 (n + 2)).toNat

end

end A392281.P1304490764294943580

namespace A392281

/-- `A049087(A124859(n+2))` -/
def P1304490764294943580.Spec : Prop :=
  ∀ n, P1304490764294943580.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P1859620492002828409

`A066301(A392280((n+2)²))`
-/

namespace A392281.P1859620492002828409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066301 (A392280 ((n + 2) ^ 2)).toNat

end

end A392281.P1859620492002828409

namespace A392281

/-- `A066301(A392280((n+2)²))` -/
def P1859620492002828409.Spec : Prop :=
  ∀ n, P1859620492002828409.a n = A392281 (n + 2)

end A392281

/-! ## A392281.P6067329180074125931

`A058062(A037291(n+2))`
-/

namespace A392281.P6067329180074125931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058062 (A037291 (n + 2)).toNat

end

end A392281.P6067329180074125931

namespace A392281

/-- `A058062(A037291(n+2))` -/
def P6067329180074125931.Spec : Prop :=
  ∀ n, P6067329180074125931.a n = A392281 (n + 2)

end A392281

/-!
# A392283: Numbers k such that phi(k) divides k + 3.

The programs for A392283, there is no canonical definition to state claims against.
-/

/-! ## A392283.P14981103917115282467

`∑[A279408(A000055(n)*A000055(n+4))]`
-/

namespace A392283.P14981103917115282467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279408 (A000055 n * A000055 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392283.P14981103917115282467

/-!
# A392285: a(n) = omega(n) * (-1)^(bigomega(n) + 1).

The programs for A392285, the canonical program `A392285.P14336393094200423612` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392285 has offset 1).

The definition of A392285 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A392285.anchor (n : ℕ) : (A392285 (n + 1) : ℚ) = (A001221 (n + 1) : ℚ) * (-1 : ℚ) ^ (A001222 (n + 1) + 1 : ℤ)` in `Proof.A392.A392285`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392285.P2958692523418785165

`A001221(n+1)*(-1)^A073093(n+1)`
-/

namespace A392285.P2958692523418785165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001221 (n + 1) : ℚ) * (-1 : ℚ) ^ (A073093 (n + 1) : ℤ)

end

end A392285.P2958692523418785165

namespace A392285

/-- `A001221(n+1)*(-1)^A073093(n+1)` -/
def P2958692523418785165.Spec : Prop :=
  ∀ n, P2958692523418785165.a n = (A392285 (n + 1) : ℚ)

end A392285

/-! ## A392285.P13443461034525433967

`∑{d}[n+1, A010052(#)*A143519((n+1)/#)]`
-/

namespace A392285.P13443461034525433967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A143519 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P13443461034525433967

namespace A392285

/-- `∑{d}[n+1, A010052(#)*A143519((n+1)/#)]` -/
def P13443461034525433967.Spec : Prop :=
  ∀ n, P13443461034525433967.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P2559892284711711093

`∑{d}[n+1, A001221(#)*A158522((n+1)/#)]`
-/

namespace A392285.P2559892284711711093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001221 d * A158522 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P2559892284711711093

namespace A392285

/-- `∑{d}[n+1, A001221(#)*A158522((n+1)/#)]` -/
def P2559892284711711093.Spec : Prop :=
  ∀ n, P2559892284711711093.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P13964212243372927824

`∑{d}[n+1, A007427(#)*A345345((n+1)/#)]`
-/

namespace A392285.P13964212243372927824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A345345 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P13964212243372927824

namespace A392285

/-- `∑{d}[n+1, A007427(#)*A345345((n+1)/#)]` -/
def P13964212243372927824.Spec : Prop :=
  ∀ n, P13964212243372927824.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P10014883997756637285

`∑{d}[n+1, A008683(#)*A358769((n+1)/#)]`
-/

namespace A392285.P10014883997756637285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A358769 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P10014883997756637285

namespace A392285

/-- `∑{d}[n+1, A008683(#)*A358769((n+1)/#)]` -/
def P10014883997756637285.Spec : Prop :=
  ∀ n, P10014883997756637285.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P12138639955722455685

`∑{d}[n+1, A062799(#)*A326415((n+1)/#)]`
-/

namespace A392285.P12138639955722455685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062799 d * A326415 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P12138639955722455685

namespace A392285

/-- `∑{d}[n+1, A062799(#)*A326415((n+1)/#)]` -/
def P12138639955722455685.Spec : Prop :=
  ∀ n, P12138639955722455685.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P14336393094200423612

`A001221(n+1)*(-1)^(A001222(n+1)+1)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A392285

/-- `A001221(n+1)*(-1)^(A001222(n+1)+1)` -/
def P14336393094200423612.Spec : Prop :=
  ∀ n, P14336393094200423612.a n = (A392285 (n + 1) : ℚ)

end A392285

/-! ## A392285.P18432983926789937022

`∑{d}[n+1, A008836(#)*A010051((n+1)/#)]`
-/

namespace A392285.P18432983926789937022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A010051 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P18432983926789937022

namespace A392285

/-- `∑{d}[n+1, A008836(#)*A010051((n+1)/#)]` -/
def P18432983926789937022.Spec : Prop :=
  ∀ n, P18432983926789937022.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P5032190879387221058

`∑{d}[n+1, A069359(#)*A323363((n+1)/#)]`
-/

namespace A392285.P5032190879387221058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069359 d * A323363 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P5032190879387221058

namespace A392285

/-- `∑{d}[n+1, A069359(#)*A323363((n+1)/#)]` -/
def P5032190879387221058.Spec : Prop :=
  ∀ n, P5032190879387221058.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P789398555783739764

`∑{d}[n+1, A166698(#)*A304438((n+1)/#)]`
-/

namespace A392285.P789398555783739764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A166698 d * A304438 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P789398555783739764

namespace A392285

/-- `∑{d}[n+1, A166698(#)*A304438((n+1)/#)]` -/
def P789398555783739764.Spec : Prop :=
  ∀ n, P789398555783739764.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P6643601205306204827

`∑{d}[n+1, A238950(#)*A378453((n+1)/#)]`
-/

namespace A392285.P6643601205306204827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A238950 d * A378453 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P6643601205306204827

namespace A392285

/-- `∑{d}[n+1, A238950(#)*A378453((n+1)/#)]` -/
def P6643601205306204827.Spec : Prop :=
  ∀ n, P6643601205306204827.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P12110695021965457478

`∑{d}[n+1, A322078(#)*A328639((n+1)/#)]`
-/

namespace A392285.P12110695021965457478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A322078 d * A328639 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P12110695021965457478

namespace A392285

/-- `∑{d}[n+1, A322078(#)*A328639((n+1)/#)]` -/
def P12110695021965457478.Spec : Prop :=
  ∀ n, P12110695021965457478.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P7977587592311060108

`∑{d}[n+1, A328640(#)*A351242((n+1)/#)]`
-/

namespace A392285.P7977587592311060108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328640 d * A351242 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P7977587592311060108

namespace A392285

/-- `∑{d}[n+1, A328640(#)*A351242((n+1)/#)]` -/
def P7977587592311060108.Spec : Prop :=
  ∀ n, P7977587592311060108.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P1699942053773662506

`∑{d}[n+1, A347092(#)*A347134((n+1)/#)]`
-/

namespace A392285.P1699942053773662506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A347092 d * A347134 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A392285.P1699942053773662506

namespace A392285

/-- `∑{d}[n+1, A347092(#)*A347134((n+1)/#)]` -/
def P1699942053773662506.Spec : Prop :=
  ∀ n, P1699942053773662506.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P1597276647248791613

`(A002819(n)-A002819(n+1))*A001221(n+1)`
-/

namespace A392285.P1597276647248791613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002819 n - A002819 (n + 1)) * A001221 (n + 1)

end

end A392285.P1597276647248791613

namespace A392285

/-- `(A002819(n)-A002819(n+1))*A001221(n+1)` -/
def P1597276647248791613.Spec : Prop :=
  ∀ n, P1597276647248791613.a n = A392285 (n + 1)

end A392285

/-! ## A392285.P14195356037707750417

`A001221(n+1)*A008836(2*(n+1))`
-/

namespace A392285.P14195356037707750417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) * A008836 (2 * (n + 1))

end

end A392285.P14195356037707750417

namespace A392285

/-- `A001221(n+1)*A008836(2*(n+1))` -/
def P14195356037707750417.Spec : Prop :=
  ∀ n, P14195356037707750417.a n = A392285 (n + 1)

end A392285

/-!
# A392286: a(n) = Sum_{k=1..n} binomial(n+1, k+1)*A000272(k).

The programs for A392286, the canonical program `A392286.P8184568580585956198` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392286 has offset 0).

The definition of A392286 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392286.P8184568580585956198

`2*a(n-1)-a(n-2)+A088957(n-1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A392286

/-- `2*a(n-1)-a(n-2)+A088957(n-1)` -/
def P8184568580585956198.Spec : Prop :=
  ∀ n, P8184568580585956198.a n = A392286 n

theorem P8184568580585956198.correct : P8184568580585956198.Spec := by
  intro n
  simp only [A392286]

end A392286

/-! ## A392286.P8860089853977649588

`∑{#}[n-1, C(n+1, #+1+1)*A000272(#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392286.P8860089853977649588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose (n + 1) (k + 1 + 1) : ℤ) * A000272 (k + 1)

end

end A392286.P8860089853977649588

namespace A392286

/-- `∑{#}[n-1, C(n+1, #+1+1)*A000272(#+1)]` -/
def P8860089853977649588.Spec : Prop :=
  ∀ n, P8860089853977649588.a n = A392286 n

end A392286

/-! ## A392286.P17095035029706112654

`∑[A270593(n)]`
-/

namespace A392286.P17095035029706112654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270593 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392286.P17095035029706112654

namespace A392286

/-- `∑[A270593(n)]` -/
def P17095035029706112654.Spec : Prop :=
  ∀ n, P17095035029706112654.a n = A392286 n

end A392286

/-! ## A392286.P11246391798411744704

`∑[∑[A088957(abs(1-n))]-2]`
-/

namespace A392286.P11246391798411744704
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088957 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392286.P11246391798411744704

namespace A392286

/-- `∑[∑[A088957(abs(1-n))]-2]` -/
def P11246391798411744704.Spec : Prop :=
  ∀ n, P11246391798411744704.a n = A392286 n

end A392286

/-! ## A392286.P7506399488835195510

`∑[∑[A277473(n)/A028310(n)]]`
-/

namespace A392286.P7506399488835195510
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277473 n : ℚ) / (A028310 n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392286.P7506399488835195510

namespace A392286

/-- `∑[∑[A277473(n)/A028310(n)]]` -/
def P7506399488835195510.Spec : Prop :=
  ∀ n, P7506399488835195510.a n = (A392286 n : ℚ)

end A392286

/-!
# A392287: Number of distinct descendants of [1] in the n-th degree, where a list L has two children: L with a 1 appended; L + (L reversed).

The programs for A392287, there is no canonical definition to state claims against.
-/

/-! ## A392287.P4516086926213517021

`A195120(A267210(n+1))`
-/

namespace A392287.P4516086926213517021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (A267210 (n + 1)).toNat

end

end A392287.P4516086926213517021

/-! ## A392287.P14866273504629237414

`A000079(n)-A124767(A165877(n))`
-/

namespace A392287.P14866273504629237414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A124767 (A165877 n).toNat

end

end A392287.P14866273504629237414

/-! ## A392287.P9542437197201128904

`A251760(A045918(n))`
-/

namespace A392287.P9542437197201128904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251760 (A045918 n).toNat

end

end A392287.P9542437197201128904

/-! ## A392287.P9744884135004253463

`A008676(A263119(n+1))`
-/

namespace A392287.P9744884135004253463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A263119 (n + 1)).toNat

end

end A392287.P9744884135004253463

/-!
# A392288: Nonsquarefree numbers whose canonical prime factorization has at least two prime power factors with equal exponents.

The programs for A392288, the canonical program `A392288.P4097606183012622653` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392288 has offset 1).

The definition of A392288 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3208 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392288.P1679417533047866106

`filter[A130092(n+1), A087049(#)]`
-/

namespace A392288.P1679417533047866106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A392288.P1679417533047866106

namespace A392288

/-- `filter[A130092(n+1), A087049(#)]` -/
def P1679417533047866106.Spec : Prop :=
  ∀ n, P1679417533047866106.a n = A392288 (n + 1)

end A392288

/-! ## A392288.P10669957372046280492

`filter[A130092(1+n), A355447(#)]`
-/

namespace A392288.P10669957372046280492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A392288.P10669957372046280492

namespace A392288

/-- `filter[A130092(1+n), A355447(#)]` -/
def P10669957372046280492.Spec : Prop :=
  ∀ n, P10669957372046280492.a n = A392288 (n + 1)

end A392288

/-! ## A392288.P5074698631985943330

`filter[A130092(n+1), A401791(#)]`
-/

namespace A392288.P5074698631985943330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401791 (f1 j).toNat = 1) n)

end

end A392288.P5074698631985943330

namespace A392288

/-- `filter[A130092(n+1), A401791(#)]` -/
def P5074698631985943330.Spec : Prop :=
  ∀ n, P5074698631985943330.a n = A392288 (n + 1)

end A392288

/-! ## A392288.P4097606183012622653

`∩[A013929(n+1), A130092(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A392288

/-- `∩[A013929(n+1), A130092(n+1)]` -/
def P4097606183012622653.Spec : Prop :=
  ∀ n, (P4097606183012622653.a n : ℤ) = A392288 (n + 1)

theorem P4097606183012622653.correct : P4097606183012622653.Spec := by
  intro n
  simp only [A392288, Nat.add_sub_cancel]

end A392288

/-! ## A392288.P13652243630552635466

`∩[A049199(n+1), A130092(n+1)]`
-/

namespace A392288.P13652243630552635466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049199 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P13652243630552635466

namespace A392288

/-- `∩[A049199(n+1), A130092(n+1)]` -/
def P13652243630552635466.Spec : Prop :=
  ∀ n, (P13652243630552635466.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P16882601396195267608

`∩[A062171(n+1), A130092(n+1)]`
-/

namespace A392288.P16882601396195267608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P16882601396195267608

namespace A392288

/-- `∩[A062171(n+1), A130092(n+1)]` -/
def P16882601396195267608.Spec : Prop :=
  ∀ n, (P16882601396195267608.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P17955252137840708014

`∩[A080756(n+1), A130092(n+1)]`
-/

namespace A392288.P17955252137840708014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P17955252137840708014

namespace A392288

/-- `∩[A080756(n+1), A130092(n+1)]` -/
def P17955252137840708014.Spec : Prop :=
  ∀ n, (P17955252137840708014.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P7809910940273138298

`∩[A126706(n+1), A130092(n+1)]`
-/

namespace A392288.P7809910940273138298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P7809910940273138298

namespace A392288

/-- `∩[A126706(n+1), A130092(n+1)]` -/
def P7809910940273138298.Spec : Prop :=
  ∀ n, (P7809910940273138298.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P16828845603460464382

`∩[A130092(n+1), A162966(n+1)]`
-/

namespace A392288.P16828845603460464382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P16828845603460464382

namespace A392288

/-- `∩[A130092(n+1), A162966(n+1)]` -/
def P16828845603460464382.Spec : Prop :=
  ∀ n, (P16828845603460464382.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P10976061282220232418

`∩[A130092(n+1), A363597(n+1)]`
-/

namespace A392288.P10976061282220232418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363597 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P10976061282220232418

namespace A392288

/-- `∩[A130092(n+1), A363597(n+1)]` -/
def P10976061282220232418.Spec : Prop :=
  ∀ n, (P10976061282220232418.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P13580704143647905444

`∩[A130092(n+1), A376271(n+1)]`
-/

namespace A392288.P13580704143647905444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376271 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P13580704143647905444

namespace A392288

/-- `∩[A130092(n+1), A376271(n+1)]` -/
def P13580704143647905444.Spec : Prop :=
  ∀ n, (P13580704143647905444.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P14017181563223174218

`∩[A130092(n+1), A383263(n+1)]`
-/

namespace A392288.P14017181563223174218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383263 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392288.P14017181563223174218

namespace A392288

/-- `∩[A130092(n+1), A383263(n+1)]` -/
def P14017181563223174218.Spec : Prop :=
  ∀ n, (P14017181563223174218.a n : ℤ) = A392288 (n + 1)

end A392288

/-! ## A392288.P1798502902509008025

`filter[A130092(n+1), A107078(#)]`
-/

namespace A392288.P1798502902509008025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A392288.P1798502902509008025

namespace A392288

/-- `filter[A130092(n+1), A107078(#)]` -/
def P1798502902509008025.Spec : Prop :=
  ∀ n, P1798502902509008025.a n = A392288 (n + 1)

end A392288

/-!
# A392291: List of all possible composition numbers of graphs.

The programs for A392291, there is no canonical definition to state claims against.
-/

/-! ## A392291.P10624718201813573874

`lt[1, A393337(n+1)+1]+1`
-/

namespace A392291.P10624718201813573874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393337 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A392291.P10624718201813573874

/-! ## A392291.P3688795045973190679

`lt[1, A000070(A393337(n+1))]+1`
-/

namespace A392291.P3688795045973190679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 (A393337 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A392291.P3688795045973190679

/-! ## A392291.P13650715065079433781

`∑[A101211(A103371(3*n))]`
-/

namespace A392291.P13650715065079433781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101211 (A103371 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392291.P13650715065079433781

/-!
# A392292: Composition numbers of biconnected graphs.

The programs for A392292, there is no canonical definition to state claims against.
-/

/-! ## A392292.P2417484080867026236

`A392293(A043315(n+1))`
-/

namespace A392292.P2417484080867026236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392293 (A043315 (n + 1)).toNat

end

end A392292.P2417484080867026236

/-! ## A392292.P18224690675905000125

`A392293(A381225(n))`
-/

namespace A392292.P18224690675905000125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392293 (A381225 n).toNat

end

end A392292.P18224690675905000125

/-!
# A392293: Primitive terms of A392291.

The programs for A392293, there is no canonical definition to state claims against.
-/

/-! ## A392293.P498304090372340798

`∩[A028785(n+1), A392292(n+1)]`
-/

namespace A392293.P498304090372340798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392293.P498304090372340798

/-!
# A392299: Primes p such that Pi_{5,2}(p) + Pi_{5,3}(p) - Pi_{5,1}(p) - Pi_{5,4}(p) = 3, where Pi_{m,n}(p) denotes the number of primes q <= p with q == n (mod m).

The programs for A392299, there is no canonical definition to state claims against.
-/

/-! ## A392299.P2970471432214769047

`filter[A038613(2*n+1), A137161(#)]`
-/

namespace A392299.P2970471432214769047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038613 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137161 (f1 j).toNat = 1) n)

end

end A392299.P2970471432214769047

/-! ## A392299.P269636649425565981

`filter[A386323(2*n+1), A137161(#)]`
-/

namespace A392299.P269636649425565981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386323 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137161 (f1 j).toNat = 1) n)

end

end A392299.P269636649425565981

/-! ## A392299.P58578324299182009

`eq[A140187(n), A321857(n+1)]`
-/

namespace A392299.P58578324299182009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140187 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321857 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A392299.P58578324299182009

