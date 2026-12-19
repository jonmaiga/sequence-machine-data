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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A145004: Values of n at which the number of roots of the function x+n*cos(x) increases.

The programs for A145004, there is no canonical definition to state claims against.
-/

/-! ## A145004.P949500448771562058

`ceil(π*n-char[1])`
-/

namespace A145004.P949500448771562058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.pi * (n : ℝ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A145004.P949500448771562058

/-! ## A145004.P17581528026312583773

`fp[∑[sin(n+1)^6]]`
-/

namespace A145004.P17581528026312583773
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (n + 1 : ℝ) ^ 6

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A145004.P17581528026312583773

/-! ## A145004.P14974245215355029682

`floor(π*n)+floor(atan(n))`
-/

namespace A145004.P14974245215355029682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.pi * (n : ℝ)⌋ + ⌊Real.arctan (n : ℝ)⌋

end

end A145004.P14974245215355029682

/-! ## A145004.P16889141721532929701

`round(ceil(π*n)*tanh(n))`
-/

namespace A145004.P16889141721532929701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((⌈Real.pi * (n : ℝ)⌉ : ℝ) * Real.tanh (n : ℝ))

end

end A145004.P16889141721532929701

/-! ## A145004.P16078868502598702165

`ceil((n-1)*exp(cot(7)))+3`
-/

namespace A145004.P16078868502598702165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - 1 : ℝ) * Real.exp (Real.cot (7 : ℝ))⌉ + 3

end

end A145004.P16078868502598702165

/-!
# A145005: Values of k at which the number of roots of the function x + k*sin(x) increases.

The programs for A145005, there is no canonical definition to state claims against.
-/

/-! ## A145005.P13114378674313719747

`Δ[floor((8*n²+1)/7)+4*∑[n]]`
-/

namespace A145005.P13114378674313719747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 * n ^ 2 + 1 : ℚ) / 7⌋ + ((4 * (∑ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145005.P13114378674313719747

/-! ## A145005.P17076480889940819654

`8*(n+1)-(A060107(n+1)+3)`
-/

namespace A145005.P17076480889940819654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) : ℤ) - (A060107 (n + 1) + 3)

end

end A145005.P17076480889940819654

/-! ## A145005.P10090828629617188646

`A057358(A017485(n))+1`
-/

namespace A145005.P10090828629617188646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057358 (A017485 n).toNat + 1

end

end A145005.P10090828629617188646

/-! ## A145005.P13598754760790154959

`A257984(A122080(n+1))`
-/

namespace A145005.P13598754760790154959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257984 (A122080 (n + 1)).toNat

end

end A145005.P13598754760790154959

/-! ## A145005.P542650006556187569

`A277136(A047573(n+2))`
-/

namespace A145005.P542650006556187569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277136 (A047573 (n + 2)).toNat

end

end A145005.P542650006556187569

/-! ## A145005.P16623955749531499168

`A004770(n+1)-A060107(n+1)`
-/

namespace A145005.P16623955749531499168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004770 (n + 1) - A060107 (n + 1)

end

end A145005.P16623955749531499168

/-!
# A145006: Triangle read by rows, generator for the partition numbers, A000041.

The programs for A145006, there is no canonical definition to state claims against.
-/

/-! ## A145006.P17733046347419948428

`A257628(C(comp[∑[n]]-n, 2)-(n+1))^n^(char[n²]/2)`
-/

namespace A145006.P17733046347419948428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A257628 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) : ℝ) ^ ((n : ℝ) ^ (((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℚ) / 2 : ℝ))

end

end A145006.P17733046347419948428

/-! ## A145006.P2505337796260621280

`A145007(n)/A140207(n)`
-/

namespace A145006.P2505337796260621280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145007 n : ℚ) / (A140207 n : ℚ)

end

end A145006.P2505337796260621280

/-! ## A145006.P422987594885445834

`A257628(gcd(C(3, n), A025581(n)))`
-/

namespace A145006.P422987594885445834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257628 (Int.gcd (Nat.choose 3 n : ℤ) (A025581 n))

end

end A145006.P422987594885445834

/-! ## A145006.P5921511514848351246

`A014104(A107884(n+1))`
-/

namespace A145006.P5921511514848351246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014104 (A107884 (n + 1)).toNat

end

end A145006.P5921511514848351246

/-! ## A145006.P16683679406130664408

`A016348(A258709(n+1))`
-/

namespace A145006.P16683679406130664408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A258709 (n + 1)).toNat

end

end A145006.P16683679406130664408

/-!
# A145007: Eigentriangle of the partition numbers.

The programs for A145007, there is no canonical definition to state claims against.
-/

/-! ## A145007.P14167122574996397688

`A140207(n)*A145006(n)`
-/

namespace A145007.P14167122574996397688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140207 n * A145006 n

end

end A145007.P14167122574996397688

/-! ## A145007.P12521726513267440787

`A014149(A007678(n+1)*A190164(n))*A140207(n)`
-/

namespace A145007.P12521726513267440787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014149 (A007678 (n + 1) * A190164 n).toNat * A140207 n

end

end A145007.P12521726513267440787

/-! ## A145007.P7590280222674883261

`A010815(A005900(n)*A180760(n+3))*A140207(n)`
-/

namespace A145007.P7590280222674883261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A005900 n * A180760 (n + 3)).toNat * A140207 n

end

end A145007.P7590280222674883261

/-! ## A145007.P11073298479986712685

`A306209(n)*A390614(A008955(n+2))`
-/

namespace A145007.P11073298479986712685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306209 n * A390614 (A008955 (n + 2)).toNat

end

end A145007.P11073298479986712685

/-! ## A145007.P4132182139998003113

`C(A144328(n+1), A219206(n+2)!)`
-/

namespace A145007.P4132182139998003113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A144328 (n + 1)).toNat (Nat.factorial (A219206 (n + 2)).toNat)

end

end A145007.P4132182139998003113

/-!
# A145008: Reduced numerators of the convergents to 2 = sqrt(4) using the recursion x -> (4/x + x)/2.

The programs for A145008, there is no canonical definition to state claims against.
-/

/-! ## A145008.P6184754985399597087

`ceil(9^2^n/2)`
-/

namespace A145008.P6184754985399597087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(9 ^ 2 ^ n : ℚ) / 2⌉

end

end A145008.P6184754985399597087

/-! ## A145008.P4399345673728003377

`4*C(a(n-1), 2)+1` with `a(0)=5`
-/

namespace A145008.P4399345673728003377
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  4 * Nat.choose (a (n - 1)) 2 + 1

end

end A145008.P4399345673728003377

/-! ## A145008.P211069650624478181

`(9^∏{digits}[n, 2^#]+1)/2`
-/

namespace A145008.P211069650624478181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod + 1 : ℚ) / 2

end

end A145008.P211069650624478181

/-!
# A145009: Array read by antidiagonals: array of odd integers found in |A144912| with axes b = {4, 6, 8, ...} and n = {b^2, b^4, b^6, ...}.

The programs for A145009, there is no canonical definition to state claims against.
-/

/-! ## A145009.P13167223046559827884

`2*A159919(1+n)-1`
-/

namespace A145009.P13167223046559827884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A159919 (1 + n) - 1

end

end A145009.P13167223046559827884

/-! ## A145009.P9574633012535721760

`2*A309557(comp[∑[n-1]])-3`
-/

namespace A145009.P9574633012535721760
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A309557 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) - 3

end

end A145009.P9574633012535721760

/-! ## A145009.P3914585735139815046

`A204250(Δ[n²]+(n-comp[∑[n]])²)+1`
-/

namespace A145009.P3914585735139815046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204250 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)) ^ 2).toNat + 1

end

end A145009.P3914585735139815046

/-! ## A145009.P10975104289169565026

`A004273(A159919(n+1))`
-/

namespace A145009.P10975104289169565026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A159919 (n + 1)).toNat

end

end A145009.P10975104289169565026

/-! ## A145009.P10850439649885035453

`A116528(A084468(n+1))`
-/

namespace A145009.P10850439649885035453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116528 (A084468 (n + 1)).toNat

end

end A145009.P10850439649885035453

/-! ## A145009.P15326320779001399477

`A001650(A159919(n+1)²)`
-/

namespace A145009.P15326320779001399477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A159919 (n + 1) ^ 2).toNat

end

end A145009.P15326320779001399477

/-! ## A145009.P6748143950720622318

`A055086(A159919(n+1)²)`
-/

namespace A145009.P6748143950720622318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A159919 (n + 1) ^ 2).toNat

end

end A145009.P6748143950720622318

/-! ## A145009.P12381799512492698306

`A060018(A159919(n+1)²)`
-/

namespace A145009.P12381799512492698306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060018 (A159919 (n + 1) ^ 2).toNat

end

end A145009.P12381799512492698306

/-! ## A145009.P16354133453836862349

`A004274(A159919(n+1)+1)`
-/

namespace A145009.P16354133453836862349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A159919 (n + 1) + 1).toNat

end

end A145009.P16354133453836862349

/-! ## A145009.P9331335219927527523

`A004280(A159919(n+1)+1)`
-/

namespace A145009.P9331335219927527523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (A159919 (n + 1) + 1).toNat

end

end A145009.P9331335219927527523

/-!
# A145010: a(n) = area of Pythagorean triangle with hypotenuse p, where p = A002144(n) = n-th prime == 1 (mod 4).

The programs for A145010, there is no canonical definition to state claims against.
-/

/-! ## A145010.P2779096742688290234

`A002365(n+1)*A002366(n+1)/2`
-/

namespace A145010.P2779096742688290234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002365 (n + 1) * A002366 (n + 1) : ℚ) / 2

end

end A145010.P2779096742688290234

/-! ## A145010.P5643331537419546056

`A070079(1+n)*A145019(n+1)`
-/

namespace A145010.P5643331537419546056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070079 (1 + n) * A145019 (n + 1)

end

end A145010.P5643331537419546056

/-! ## A145010.P4714613076147771893

`A070079(n+1)/2*A145046(n)`
-/

namespace A145010.P4714613076147771893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070079 (n + 1) : ℚ) / 2 * (A145046 n : ℚ)

end

end A145010.P4714613076147771893

/-! ## A145010.P16225005365443085921

`2*A070079(n+1)*A070151(n+1)`
-/

namespace A145010.P16225005365443085921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A070079 (n + 1) * A070151 (n + 1))

end

end A145010.P16225005365443085921

/-! ## A145010.P10651128987623505088

`lcm(A070079(n+1), A145019(A000027(n+1)))`
-/

namespace A145010.P10651128987623505088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A070079 (n + 1)) (A145019 (A000027 (n + 1)).toNat)

end

end A145010.P10651128987623505088

/-! ## A145010.P14975162016543202609

`A002330(n+2)*A070079(n+1)*A002331(n+2)`
-/

namespace A145010.P14975162016543202609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002330 (n + 2) * A070079 (n + 1) * A002331 (n + 2)

end

end A145010.P14975162016543202609

/-! ## A145010.P5471422775371721741

`A005843(A070151(n+1))*A070079(n+1)`
-/

namespace A145010.P5471422775371721741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A070151 (n + 1)).toNat * A070079 (n + 1)

end

end A145010.P5471422775371721741

/-! ## A145010.P17829782611120020575

`A054435(A002144(n+1))`
-/

namespace A145010.P17829782611120020575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054435 (A002144 (n + 1)).toNat

end

end A145010.P17829782611120020575

/-!
# A145011: First differences of A007775.

The programs for A145011, the canonical program `A145011.P6302429526601484681` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145011 has offset 1).

The definition of A145011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145011.P6302429526601484681

`2*(abs(abs(n%8-3)-1)%3+1)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145011

/-- `2*(abs(abs(n%8-3)-1)%3+1)` -/
def P6302429526601484681.Spec : Prop :=
  ∀ n, P6302429526601484681.a n = A145011 (n + 1)

theorem P6302429526601484681.correct : P6302429526601484681.Spec := by
  intro n
  simp only [A145011, Nat.add_sub_cancel]

end A145011

/-!
# A145012: Half the number of n X n nonnegative integer arrays with every 2 X 2 subblock summing to 2.

The programs for A145012, there is no canonical definition to state claims against.
-/

/-! ## A145012.P5702273409560981866

`A235281(n+1)/4`
-/

namespace A145012.P5702273409560981866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235281 (n + 1) : ℚ) / 4

end

end A145012.P5702273409560981866

/-! ## A145012.P6234022133510827214

`A235289(∑[4*n]+1)/4`
-/

namespace A145012.P6234022133510827214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235289 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 4

end

end A145012.P6234022133510827214

/-! ## A145012.P10554987812902679926

`lcm(2, A235289(A001844(n)))/4`
-/

namespace A145012.P10554987812902679926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A235289 (A001844 n).toNat) : ℚ) / 4

end

end A145012.P10554987812902679926

/-! ## A145012.P10873197905824813539

`record[A235289(A003602((n+1)²))/4]`
-/

namespace A145012.P10873197905824813539
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235289 (A003602 ((n + 1) ^ 2)).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145012.P10873197905824813539

/-! ## A145012.P8786409489617456283

`record[gcd(A049581(n), A235289(n+1))]/4`
-/

namespace A145012.P8786409489617456283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A235289 (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 4

end

end A145012.P8786409489617456283

/-!
# A145013: One quarter of the number of n X n nonnegative integer arrays with every 2 X 2 subblock summing to 3.

The programs for A145013, there is no canonical definition to state claims against.
-/

/-! ## A145013.P9590984940781156910

`A235270(n+1)/8`
-/

namespace A145013.P9590984940781156910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235270 (n + 1) : ℚ) / 8

end

end A145013.P9590984940781156910

/-! ## A145013.P11036275034849531704

`A235280(∑[4*n]+1)/8`
-/

namespace A145013.P11036275034849531704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235280 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 8

end

end A145013.P11036275034849531704

/-! ## A145013.P12503190434403576540

`lcm(2, A235280(A001844(n)))/8`
-/

namespace A145013.P12503190434403576540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A235280 (A001844 n).toNat) : ℚ) / 8

end

end A145013.P12503190434403576540

/-! ## A145013.P15552568617863168999

`lcm(4, A235280(∑[A008574(n)]))/8`
-/

namespace A145013.P15552568617863168999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 4 (A235280 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) : ℚ) / 8

end

end A145013.P15552568617863168999

/-! ## A145013.P17684014152315102515

`record[A235280(A001844(∑{digits}[n, #]))]/8`
-/

namespace A145013.P17684014152315102515
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235280 (A001844 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 8

end

end A145013.P17684014152315102515

/-!
# A145014: Number of n X n nonnegative integer arrays with every 2 X 2 subblock summing to 4.

The programs for A145014, there is no canonical definition to state claims against.
-/

/-! ## A145014.P6906594480328050495

`A235302(n+1)/2`
-/

namespace A145014.P6906594480328050495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235302 (n + 1) : ℚ) / 2

end

end A145014.P6906594480328050495

/-! ## A145014.P4917490384723401298

`A235310(∑[4*n]+1)/2`
-/

namespace A145014.P4917490384723401298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235310 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 2

end

end A145014.P4917490384723401298

/-! ## A145014.P765566386611863130

`record[A235302(A141256(n))/2]`
-/

namespace A145014.P765566386611863130
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235302 (A141256 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145014.P765566386611863130

/-! ## A145014.P12876235267259442492

`record[A235302(A193592(n))/2]`
-/

namespace A145014.P12876235267259442492
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235302 (A193592 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145014.P12876235267259442492

/-! ## A145014.P18064245129648338060

`lcm(2, A235310(A001844(n)))/2`
-/

namespace A145014.P18064245129648338060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A235310 (A001844 n).toNat) : ℚ) / 2

end

end A145014.P18064245129648338060

/-!
# A145015: Run lengths in A037861 having the same sign.

The programs for A145015, there is no canonical definition to state claims against.
-/

/-! ## A145015.P13224361816411278524

`A325765(A063755(n+1)+A010018(n))`
-/

namespace A145015.P13224361816411278524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325765 (A063755 (n + 1) + A010018 n).toNat

end

end A145015.P13224361816411278524

/-! ## A145015.P14558204972176825511

`A004611(n+1)%A145339(A003627(n+1))`
-/

namespace A145015.P14558204972176825511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004611 (n + 1)) (A145339 (A003627 (n + 1)).toNat)

end

end A145015.P14558204972176825511

/-! ## A145015.P17005852526985822786

`A005808(A069776(n+1))%8`
-/

namespace A145015.P17005852526985822786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005808 (A069776 (n + 1)).toNat) 8

end

end A145015.P17005852526985822786

/-! ## A145015.P8582176986837875491

`A147242(A099049(n+1))%8`
-/

namespace A145015.P8582176986837875491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A147242 (A099049 (n + 1)).toNat) 8

end

end A145015.P8582176986837875491

/-! ## A145015.P4383556674532047456

`or(1, A344088(A056493(n+1)))`
-/

namespace A145015.P4383556674532047456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A344088 (A056493 (n + 1)).toNat)

end

end A145015.P4383556674532047456

/-!
# A145016: Primes p of the form 4k+1 for which p - floor(sqrt(p))^2 is a square.

The programs for A145016, the canonical program `A145016.P7226238084777437609` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145016 has offset 1).

The definition of A145016 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145016.P7226238084777437609

`p?[A263651(n+2)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A145016

/-- `p?[A263651(n+2)]` -/
def P7226238084777437609.Spec : Prop :=
  ∀ n, P7226238084777437609.a n = A145016 (n + 1)

theorem P7226238084777437609.correct : P7226238084777437609.Spec := by
  intro n
  simp only [A145016, Nat.add_sub_cancel]

end A145016

/-! ## A145016.P7817793975930391466

`∩[A002144(n+1), A263651(n+1)]`
-/

namespace A145016.P7817793975930391466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P7817793975930391466

namespace A145016

/-- `∩[A002144(n+1), A263651(n+1)]` -/
def P7817793975930391466.Spec : Prop :=
  ∀ n, (P7817793975930391466.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P971747375496379848

`∩[A263651(n+1), A280084(n+1)]`
-/

namespace A145016.P971747375496379848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P971747375496379848

namespace A145016

/-- `∩[A263651(n+1), A280084(n+1)]` -/
def P971747375496379848.Spec : Prop :=
  ∀ n, (P971747375496379848.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P1030913814085725243

`∩[A049092(n+1), A263651(n+1)]`
-/

namespace A145016.P1030913814085725243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P1030913814085725243

namespace A145016

/-- `∩[A049092(n+1), A263651(n+1)]` -/
def P1030913814085725243.Spec : Prop :=
  ∀ n, (P1030913814085725243.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P6642117290220488555

`∩[A045403(n+1), A263651(n+1)]`
-/

namespace A145016.P6642117290220488555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P6642117290220488555

namespace A145016

/-- `∩[A045403(n+1), A263651(n+1)]` -/
def P6642117290220488555.Spec : Prop :=
  ∀ n, (P6642117290220488555.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P13330670312883234822

`∩[A045442(n+1), A263651(n+1)]`
-/

namespace A145016.P13330670312883234822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P13330670312883234822

namespace A145016

/-- `∩[A045442(n+1), A263651(n+1)]` -/
def P13330670312883234822.Spec : Prop :=
  ∀ n, (P13330670312883234822.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P109905484006136150

`∩[A006005(n+1), A263651(n+1)]`
-/

namespace A145016.P109905484006136150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P109905484006136150

namespace A145016

/-- `∩[A006005(n+1), A263651(n+1)]` -/
def P109905484006136150.Spec : Prop :=
  ∀ n, (P109905484006136150.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P6178929008697822907

`∩[A065091(n+1), A263651(n+1)]`
-/

namespace A145016.P6178929008697822907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P6178929008697822907

namespace A145016

/-- `∩[A065091(n+1), A263651(n+1)]` -/
def P6178929008697822907.Spec : Prop :=
  ∀ n, (P6178929008697822907.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P13494089000704745354

`∩[A065396(n+1), A263651(n+1)]`
-/

namespace A145016.P13494089000704745354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P13494089000704745354

namespace A145016

/-- `∩[A065396(n+1), A263651(n+1)]` -/
def P13494089000704745354.Spec : Prop :=
  ∀ n, (P13494089000704745354.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P8293237160893131038

`∩[A083249(n+1), A263651(n+1)]`
-/

namespace A145016.P8293237160893131038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P8293237160893131038

namespace A145016

/-- `∩[A083249(n+1), A263651(n+1)]` -/
def P8293237160893131038.Spec : Prop :=
  ∀ n, (P8293237160893131038.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P601626688086948160

`∩[A140475(n+1), A263651(n+1)]`
-/

namespace A145016.P601626688086948160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P601626688086948160

namespace A145016

/-- `∩[A140475(n+1), A263651(n+1)]` -/
def P601626688086948160.Spec : Prop :=
  ∀ n, (P601626688086948160.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P15206371369223936797

`∩[A171577(n+1), A263651(n+1)]`
-/

namespace A145016.P15206371369223936797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P15206371369223936797

namespace A145016

/-- `∩[A171577(n+1), A263651(n+1)]` -/
def P15206371369223936797.Spec : Prop :=
  ∀ n, (P15206371369223936797.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P9501317039891608880

`A000040(eq[0, A053186(A056892(n+2))]+2)`
-/

namespace A145016.P9501317039891608880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A056892 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A145016.P9501317039891608880

namespace A145016

/-- `A000040(eq[0, A053186(A056892(n+2))]+2)` -/
def P9501317039891608880.Spec : Prop :=
  ∀ n, P9501317039891608880.a n = A145016 (n + 1)

end A145016

/-! ## A145016.P4491208448217286921

`∩[A161346(n+1), A263651(n+1)]`
-/

namespace A145016.P4491208448217286921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P4491208448217286921

namespace A145016

/-- `∩[A161346(n+1), A263651(n+1)]` -/
def P4491208448217286921.Spec : Prop :=
  ∀ n, (P4491208448217286921.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P11410514671948189131

`∩[A193339(n+1), A263651(n+1)]`
-/

namespace A145016.P11410514671948189131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P11410514671948189131

namespace A145016

/-- `∩[A193339(n+1), A263651(n+1)]` -/
def P11410514671948189131.Spec : Prop :=
  ∀ n, (P11410514671948189131.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P572453026443833521

`∩[A210494(n+1), A263651(n+1)]`
-/

namespace A145016.P572453026443833521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P572453026443833521

namespace A145016

/-- `∩[A210494(n+1), A263651(n+1)]` -/
def P572453026443833521.Spec : Prop :=
  ∀ n, (P572453026443833521.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P15945531962893657013

`∩[A227231(n+1), A263651(n+1)]`
-/

namespace A145016.P15945531962893657013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P15945531962893657013

namespace A145016

/-- `∩[A227231(n+1), A263651(n+1)]` -/
def P15945531962893657013.Spec : Prop :=
  ∀ n, (P15945531962893657013.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P14728094705884743004

`∩[A050150(n+1), A263651(n+1)]`
-/

namespace A145016.P14728094705884743004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P14728094705884743004

namespace A145016

/-- `∩[A050150(n+1), A263651(n+1)]` -/
def P14728094705884743004.Spec : Prop :=
  ∀ n, (P14728094705884743004.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P3684198255468939433

`∩[A062090(n+1), A263651(n+1)]`
-/

namespace A145016.P3684198255468939433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P3684198255468939433

namespace A145016

/-- `∩[A062090(n+1), A263651(n+1)]` -/
def P3684198255468939433.Spec : Prop :=
  ∀ n, (P3684198255468939433.a n : ℤ) = A145016 (n + 1)

end A145016

/-! ## A145016.P10107608807090612532

`∩[A081735(n+1), A263651(n+1)]`
-/

namespace A145016.P10107608807090612532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263651 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145016.P10107608807090612532

namespace A145016

/-- `∩[A081735(n+1), A263651(n+1)]` -/
def P10107608807090612532.Spec : Prop :=
  ∀ n, (P10107608807090612532.a n : ℤ) = A145016 (n + 1)

end A145016

/-!
# A145017: Squarefree positive integers k for which k-(floor(sqrt(k)))^2 is a perfect square.

The programs for A145017, the canonical program `A145017.P13290880054075597946` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145017 has offset 1).

The definition of A145017 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 523 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145017.P16153672035770900655

`∩[A020893(n+1), A401548(n+1)]`
-/

namespace A145017.P16153672035770900655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401548 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145017.P16153672035770900655

namespace A145017

/-- `∩[A020893(n+1), A401548(n+1)]` -/
def P16153672035770900655.Spec : Prop :=
  ∀ n, (P16153672035770900655.a n : ℤ) = A145017 (n + 1)

end A145017

/-! ## A145017.P11031091905438428276

`record[A007913(n+1)/A245474(n+1)]`
-/

namespace A145017.P11031091905438428276
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007913 (n + 1) : ℚ) / (A245474 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P11031091905438428276

namespace A145017

/-- `record[A007913(n+1)/A245474(n+1)]` -/
def P11031091905438428276.Spec : Prop :=
  ∀ n, P11031091905438428276.a n = (A145017 (n + 1) : ℚ)

end A145017

/-! ## A145017.P2662447713284491152

`record[root(A007947(n+1), A245474(n+1))]`
-/

namespace A145017.P2662447713284491152
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℝ) ^ (1 / (A245474 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P2662447713284491152

namespace A145017

/-- `record[root(A007947(n+1), A245474(n+1))]` -/
def P2662447713284491152.Spec : Prop :=
  ∀ n, P2662447713284491152.a n = (A145017 (n + 1) : ℝ)

end A145017

/-! ## A145017.P11411036959506476041

`record[root(A056554(n+1), A245474(n+1))]`
-/

namespace A145017.P11411036959506476041
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A056554 (n + 1) : ℝ) ^ (1 / (A245474 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P11411036959506476041

namespace A145017

/-- `record[root(A056554(n+1), A245474(n+1))]` -/
def P11411036959506476041.Spec : Prop :=
  ∀ n, P11411036959506476041.a n = (A145017 (n + 1) : ℝ)

end A145017

/-! ## A145017.P13916521206502718389

`record[root(A071975(n+1), A245474(n+1))]`
-/

namespace A145017.P13916521206502718389
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A071975 (n + 1) : ℝ) ^ (1 / (A245474 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P13916521206502718389

namespace A145017

/-- `record[root(A071975(n+1), A245474(n+1))]` -/
def P13916521206502718389.Spec : Prop :=
  ∀ n, P13916521206502718389.a n = (A145017 (n + 1) : ℝ)

end A145017

/-! ## A145017.P7374807132295856326

`eq[A245474(n), A323239(A026741(n))]`
-/

namespace A145017.P7374807132295856326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245474 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323239 (A026741 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145017.P7374807132295856326

namespace A145017

/-- `eq[A245474(n), A323239(A026741(n))]` -/
def P7374807132295856326.Spec : Prop :=
  ∀ n, (P7374807132295856326.a n : ℤ) = A145017 (n + 1)

end A145017

/-! ## A145017.P13290880054075597946

`record[A007913(n+1)/A007913(A071797(n+1))]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A145017

/-- `record[A007913(n+1)/A007913(A071797(n+1))]` -/
def P13290880054075597946.Spec : Prop :=
  ∀ n, P13290880054075597946.a n = (A145017 (n + 1) : ℚ)

end A145017

/-! ## A145017.P8826146482182775221

`record[A007947(n+1)/A071975(A071797(n+1))]`
-/

namespace A145017.P8826146482182775221
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007947 (n + 1) : ℚ) / (A071975 (A071797 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P8826146482182775221

namespace A145017

/-- `record[A007947(n+1)/A071975(A071797(n+1))]` -/
def P8826146482182775221.Spec : Prop :=
  ∀ n, P8826146482182775221.a n = (A145017 (n + 1) : ℚ)

end A145017

/-! ## A145017.P4046070311281940396

`record[A071975(n+1)/A071975(A071797(n+1))]`
-/

namespace A145017.P4046070311281940396
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071975 (n + 1) : ℚ) / (A071975 (A071797 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145017.P4046070311281940396

namespace A145017

/-- `record[A071975(n+1)/A071975(A071797(n+1))]` -/
def P4046070311281940396.Spec : Prop :=
  ∀ n, P4046070311281940396.a n = (A145017 (n + 1) : ℚ)

end A145017

/-!
# A145018: a(n) = (n^2 - n + 8)/2.

The programs for A145018, the canonical program `A145018.P7943709918651486940` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145018 has offset 1).

The definition of A145018 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)²-(n+1)+8)/2` (program `A145018.P11092348663546029172`, by `A145018.P11092348663546029172.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145018.P10850230809932510048

`4+C(n+1, 2)`
-/

namespace A145018.P10850230809932510048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + Nat.choose (n + 1) 2

end

end A145018.P10850230809932510048

namespace A145018

/-- `4+C(n+1, 2)` -/
def P10850230809932510048.Spec : Prop :=
  ∀ n, (P10850230809932510048.a n : ℤ) = A145018 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10850230809932510048.correct : P10850230809932510048.Spec := by
  sequence_tactic Tactics.keepers_merged [A145018] [A145018.P10850230809932510048.a, A145018.P7943709918651486940.a] []

end A145018

/-! ## A145018.P7943709918651486940

`a(n-1)+n` with `a(0)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145018

/-- `a(n-1)+n` -/
def P7943709918651486940.Spec : Prop :=
  ∀ n, (P7943709918651486940.a n : ℤ) = A145018 (n + 1)

theorem P7943709918651486940.correct : P7943709918651486940.Spec := by
  intro n
  simp only [A145018, Nat.add_sub_cancel]

end A145018

/-! ## A145018.P1008229525620850937

`ogf((4-7x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A145018.P1008229525620850937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7, 4] [1, -3, 3, -1] n

end

end A145018.P1008229525620850937

namespace A145018

/-- `ogf((4-7x+4x^2)/(1-3x+3x^2-x^3))` -/
def P1008229525620850937.Spec : Prop :=
  ∀ n, P1008229525620850937.a n = A145018 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1008229525620850937.correct : P1008229525620850937.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145018, Nat.add_sub_cancel, A145018.P1008229525620850937.a, A145018.P7943709918651486940.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145018

/-! ## A145018.P11092348663546029172

`((n+1)²-(n+1)+8)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A145018.P11092348663546029172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 8 : ℚ) / 2

end

end A145018.P11092348663546029172

namespace A145018

/-- `((n+1)²-(n+1)+8)/2` -/
def P11092348663546029172.Spec : Prop :=
  ∀ n, P11092348663546029172.a n = (A145018 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11092348663546029172.correct : P11092348663546029172.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145018, Nat.add_sub_cancel, A145018.P11092348663546029172.a, A145018.P7943709918651486940.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145018, Nat.add_sub_cancel, A145018.P11092348663546029172.a, A145018.P7943709918651486940.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145018

/-! ## A145018.P2018587747651223854

`4+A000217(n)`
-/

namespace A145018.P2018587747651223854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 + A000217 n

end

end A145018.P2018587747651223854

namespace A145018

/-- `4+A000217(n)` -/
def P2018587747651223854.Spec : Prop :=
  ∀ n, P2018587747651223854.a n = A145018 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2018587747651223854.correct : P2018587747651223854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145018] [A145018.P2018587747651223854.a, A145018.P7943709918651486940.a] [A000217, A000217.P10269402890581615239.a]

end A145018

/-! ## A145018.P5531439576551137073

`3-xor(-1, ∑[n])`
-/

namespace A145018.P5531439576551137073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.xor (-1) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A145018.P5531439576551137073

namespace A145018

/-- `3-xor(-1, ∑[n])` -/
def P5531439576551137073.Spec : Prop :=
  ∀ n, P5531439576551137073.a n = A145018 (n + 1)

end A145018

/-! ## A145018.P18313625373051676416

`∑[n]+acos(cos(2))²`
-/

namespace A145018.P18313625373051676416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + Real.arccos (Real.cos (2 : ℝ)) ^ 2

end

end A145018.P18313625373051676416

namespace A145018

/-- `∑[n]+acos(cos(2))²` -/
def P18313625373051676416.Spec : Prop :=
  ∀ n, P18313625373051676416.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P15100053119636950546

`-xor(∑[n]+3, -1)`
-/

namespace A145018.P15100053119636950546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℤ) (-1)

end

end A145018.P15100053119636950546

namespace A145018

/-- `-xor(∑[n]+3, -1)` -/
def P15100053119636950546.Spec : Prop :=
  ∀ n, P15100053119636950546.a n = A145018 (n + 1)

end A145018

/-! ## A145018.P14004651443379661834

`∑[n]+3/sinh(log(2))`
-/

namespace A145018.P14004651443379661834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + 3 / Real.sinh (Real.log (2 : ℝ))

end

end A145018.P14004651443379661834

namespace A145018

/-- `∑[n]+3/sinh(log(2))` -/
def P14004651443379661834.Spec : Prop :=
  ∀ n, P14004651443379661834.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P8656520194116975325

`∑[n]+3*sinh(log(3))`
-/

namespace A145018.P8656520194116975325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + 3 * Real.sinh (Real.log (3 : ℝ))

end

end A145018.P8656520194116975325

namespace A145018

/-- `∑[n]+3*sinh(log(3))` -/
def P8656520194116975325.Spec : Prop :=
  ∀ n, P8656520194116975325.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P6367189906210979829

`ceil(1/acot(∑[n]+3))`
-/

namespace A145018.P6367189906210979829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)⌉

end

end A145018.P6367189906210979829

namespace A145018

/-- `ceil(1/acot(∑[n]+3))` -/
def P6367189906210979829.Spec : Prop :=
  ∀ n, P6367189906210979829.a n = A145018 (n + 1)

end A145018

/-! ## A145018.P11625625633206917950

`∑[round(1/acot(n))]+3`
-/

namespace A145018.P11625625633206917950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A145018.P11625625633206917950

namespace A145018

/-- `∑[round(1/acot(n))]+3` -/
def P11625625633206917950.Spec : Prop :=
  ∀ n, P11625625633206917950.a n = A145018 (n + 1)

end A145018

/-! ## A145018.P17524199539028542416

`acos(cos(1))+∑[n]+3`
-/

namespace A145018.P17524199539028542416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P17524199539028542416

namespace A145018

/-- `acos(cos(1))+∑[n]+3` -/
def P17524199539028542416.Spec : Prop :=
  ∀ n, P17524199539028542416.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P1334694583143126610

`asin(sin(1))+∑[n]+3`
-/

namespace A145018.P1334694583143126610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arcsin (Real.sin (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P1334694583143126610

namespace A145018

/-- `asin(sin(1))+∑[n]+3` -/
def P1334694583143126610.Spec : Prop :=
  ∀ n, P1334694583143126610.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P16743271578358648720

`atan(tan(1))+∑[n]+3`
-/

namespace A145018.P16743271578358648720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (Real.tan (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P16743271578358648720

namespace A145018

/-- `atan(tan(1))+∑[n]+3` -/
def P16743271578358648720.Spec : Prop :=
  ∀ n, P16743271578358648720.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P14120140271189088060

`tan(acot(1))+∑[n]+3`
-/

namespace A145018.P14120140271189088060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (SequenceMachineLib.acot (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P14120140271189088060

namespace A145018

/-- `tan(acot(1))+∑[n]+3` -/
def P14120140271189088060.Spec : Prop :=
  ∀ n, P14120140271189088060.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P11709122304264844619

`cot(atan(1))+∑[n]+3`
-/

namespace A145018.P11709122304264844619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (Real.arctan (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P11709122304264844619

namespace A145018

/-- `cot(atan(1))+∑[n]+3` -/
def P11709122304264844619.Spec : Prop :=
  ∀ n, P11709122304264844619.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P157414983917745597

`acot(cot(1))+∑[n]+3`
-/

namespace A145018.P157414983917745597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (Real.cot (1 : ℝ)) + ((∑ j ∈ Finset.range (n + 1), f1 j + 3 : ℕ) : ℝ)

end

end A145018.P157414983917745597

namespace A145018

/-- `acot(cot(1))+∑[n]+3` -/
def P157414983917745597.Spec : Prop :=
  ∀ n, P157414983917745597.a n = (A145018 (n + 1) : ℝ)

end A145018

/-! ## A145018.P6677629176983632801

`∑[floor(acot(n)+n)]+3`
-/

namespace A145018.P6677629176983632801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A145018.P6677629176983632801

namespace A145018

/-- `∑[floor(acot(n)+n)]+3` -/
def P6677629176983632801.Spec : Prop :=
  ∀ n, P6677629176983632801.a n = A145018 (n + 1)

end A145018

/-! ## A145018.P8692967231818213904

`∑[n^floor(atan(n))]+3`
-/

namespace A145018.P8692967231818213904
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A145018.P8692967231818213904

namespace A145018

/-- `∑[n^floor(atan(n))]+3` -/
def P8692967231818213904.Spec : Prop :=
  ∀ n, P8692967231818213904.a n = (A145018 (n + 1) : ℚ)

end A145018

/-!
# A145019: A002330(n)*A002331(n).

The programs for A145019, there is no canonical definition to state claims against.
-/

/-! ## A145019.P7860582109449178789

`A002330(n+1)*A002331(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A145019.P7860582109449178789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002330 (n + 1) * A002331 (n + 1)

end

end A145019.P7860582109449178789

/-! ## A145019.P17020409434454298551

`lcm(A002330(1+n), A002331(n+1))`
-/

namespace A145019.P17020409434454298551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002330 (1 + n)) (A002331 (n + 1))

end

end A145019.P17020409434454298551

/-! ## A145019.P9893442838310456719

`ceil(A037214(p?[A004773(n)])/2)`
-/

namespace A145019.P9893442838310456719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2⌉

end

end A145019.P9893442838310456719

/-! ## A145019.P13322417186241193659

`ceil(A037214(p?[A001481(n+1)])/2)`
-/

namespace A145019.P13322417186241193659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2⌉

end

end A145019.P13322417186241193659

/-! ## A145019.P16021288469765725402

`ceil(A037214(p?[A008574(n)+1])/2)`
-/

namespace A145019.P16021288469765725402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2⌉

end

end A145019.P16021288469765725402

/-! ## A145019.P1770681581592764937

`round(A037214(p?[A004773(n+1)])/2)`
-/

namespace A145019.P1770681581592764937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ) / 2)

end

end A145019.P1770681581592764937

/-! ## A145019.P4134922571470614603

`A032742(A037214(p?[or(2, 3*n)-1]))`
-/

namespace A145019.P4134922571470614603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 (3 * n) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A145019.P4134922571470614603

/-! ## A145019.P7240345771299630170

`A026741(A037214(p?[n*gcd(2, n)+1]))`
-/

namespace A145019.P7240345771299630170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A037214 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))).toNat

end

end A145019.P7240345771299630170

/-!
# A145020: a(n) = ((7 + sqrt(7))^n - (7 - sqrt(7))^n)^2/28.

The programs for A145020, the canonical program `A145020.P2661957400265538073` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145020 has offset 1).

The definition of A145020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145020.P2661957400265538073

`((7+sqrt(7))^(n+1)-(7-sqrt(7))^(n+1))²/28`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145020

/-- `((7+sqrt(7))^(n+1)-(7-sqrt(7))^(n+1))²/28` -/
def P2661957400265538073.Spec : Prop :=
  ∀ n, P2661957400265538073.a n = (A145020 (n + 1) : ℝ)

end A145020

/-! ## A145020.P4146697157396313167

`A154248(1+n)²`
-/

namespace A145020.P4146697157396313167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154248 (1 + n) ^ 2

end

end A145020.P4146697157396313167

namespace A145020

/-- `A154248(1+n)²` -/
def P4146697157396313167.Spec : Prop :=
  ∀ n, P4146697157396313167.a n = A145020 (n + 1)

end A145020

/-! ## A145020.P15224352904464933284

`A154248(n+1)^2`
-/

namespace A145020.P15224352904464933284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154248 (n + 1) ^ 2

end

end A145020.P15224352904464933284

namespace A145020

/-- `A154248(n+1)^2` -/
def P15224352904464933284.Spec : Prop :=
  ∀ n, P15224352904464933284.a n = A145020 (n + 1)

end A145020

/-!
# A145022: Primes p of the form 4k+1 for which s=2 is the least positive integer such that sp-(floor(sqrt(sp)))^2 is a square.

The programs for A145022, there is no canonical definition to state claims against.
-/

/-! ## A145022.P5198421523807816939

`p?[eq[2, A245474(n)]]`
-/

namespace A145022.P5198421523807816939
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245474 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145022.P5198421523807816939

/-! ## A145022.P3620642279210737868

`p?[A055672(n)-A055672(A245474(n))]`
-/

namespace A145022.P3620642279210737868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055672 n - A055672 (A245474 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145022.P3620642279210737868

/-! ## A145022.P9831810867956310549

`p?[A001481(A245474(n))*A143574(n)]`
-/

namespace A145022.P9831810867956310549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (A245474 n).toNat * A143574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145022.P9831810867956310549

/-! ## A145022.P16984322428775610871

`A002144(eq[2, A245474(A002313(n+1))])`
-/

namespace A145022.P16984322428775610871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245474 (A002313 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A145022.P16984322428775610871

/-! ## A145022.P7435493994023494332

`filter[A000040(n+1), A001481(A245474(#))]`
-/

namespace A145022.P7435493994023494332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001481 (A245474 (f1 j).toNat).toNat = 1) n)

end

end A145022.P7435493994023494332

/-! ## A145022.P15732015654601000953

`eq[A053204(n), A245474(n)]`
-/

namespace A145022.P15732015654601000953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053204 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245474 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145022.P15732015654601000953

/-!
# A145023: Primes p of the form 4k+1 for which s=5 is the least positive integer such that s*p - floor(sqrt(s*p))^2 is a perfect square.

The programs for A145023, there is no canonical definition to state claims against.
-/

/-! ## A145023.P11581085682655752728

`A002144(eq[5, A245474(A002313(n+1))])`
-/

namespace A145023.P11581085682655752728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245474 (A002313 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A145023.P11581085682655752728

/-! ## A145023.P3792490178214877704

`A245440(∑[A081572(A300831(n+1))])`
-/

namespace A145023.P3792490178214877704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 (A300831 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245440 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A145023.P3792490178214877704

/-! ## A145023.P8889668488494510728

`p?[A219727(A072504(n+1))*A245440(n+1)]`
-/

namespace A145023.P8889668488494510728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219727 (A072504 (n + 1)).toNat * A245440 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145023.P8889668488494510728

/-! ## A145023.P8128641949870665236

`p?[A081572(A300831(n+1))*A245440(n+1)]`
-/

namespace A145023.P8128641949870665236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081572 (A300831 (n + 1)).toNat * A245440 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145023.P8128641949870665236

/-!
# A145024: Number of primes between successive balanced primes (A006562).

The programs for A145024, the canonical program `A145024.P9653194186752503351` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145024 has offset 1).

The definition of A145024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145024.P18270461566102368558

`A333216(ceil(acot(n))²+n)`
-/

namespace A145024.P18270461566102368558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333216 (⌈SequenceMachineLib.acot (n : ℝ)⌉ ^ 2 + (n : ℤ)).toNat

end

end A145024.P18270461566102368558

namespace A145024

/-- `A333216(ceil(acot(n))²+n)` -/
def P18270461566102368558.Spec : Prop :=
  ∀ n, P18270461566102368558.a n = A145024 (n + 1)

end A145024

/-! ## A145024.P16005000528193472311

`floor(A333216(n+1)+acot(n))`
-/

namespace A145024.P16005000528193472311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A333216 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A145024.P16005000528193472311

namespace A145024

/-- `floor(A333216(n+1)+acot(n))` -/
def P16005000528193472311.Spec : Prop :=
  ∀ n, P16005000528193472311.a n = A145024 (n + 1)

end A145024

/-! ## A145024.P9653194186752503351

`Δ[record[gcd(n+3, A036263(n+1))]]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A145024

/-- `Δ[record[gcd(n+3, A036263(n+1))]]` -/
def P9653194186752503351.Spec : Prop :=
  ∀ n, P9653194186752503351.a n = A145024 (n + 1)

theorem P9653194186752503351.correct : P9653194186752503351.Spec := by
  intro n
  simp only [A145024, Nat.add_sub_cancel]

end A145024

/-! ## A145024.P12797841196255337930

`A333216(n+1)+A000007(n)`
-/

namespace A145024.P12797841196255337930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333216 (n + 1) + A000007 n

end

end A145024.P12797841196255337930

namespace A145024

/-- `A333216(n+1)+A000007(n)` -/
def P12797841196255337930.Spec : Prop :=
  ∀ n, P12797841196255337930.a n = A145024 (n + 1)

end A145024

/-! ## A145024.P3945668798334159769

`runs[A037203(abs(1-n))]`
-/

namespace A145024.P3945668798334159769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037203 |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A145024.P3945668798334159769

namespace A145024

/-- `runs[A037203(abs(1-n))]` -/
def P3945668798334159769.Spec : Prop :=
  ∀ n, (P3945668798334159769.a n : ℤ) = A145024 (n + 1)

end A145024

/-! ## A145024.P315232131666475137

`A000007(n)+runs[A037203(n)]`
-/

namespace A145024.P315232131666475137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A145024.P315232131666475137

namespace A145024

/-- `A000007(n)+runs[A037203(n)]` -/
def P315232131666475137.Spec : Prop :=
  ∀ n, P315232131666475137.a n = A145024 (n + 1)

end A145024

/-!
# A145025: Numbers which are the average of two consecutive odd primes (A024675) together with primes which are the average of the previous prime and the following prime (A006562).

The programs for A145025, there is no canonical definition to state claims against.
-/

/-! ## A145025.P12666443754133492193

`∪[A006562(n+1), A024675(n+1)]`
-/

namespace A145025.P12666443754133492193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006562 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A145025.P12666443754133492193

/-! ## A145025.P5200649414760272528

`lt[1, A346399(n+1)]+1`
-/

namespace A145025.P5200649414760272528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A145025.P5200649414760272528

/-! ## A145025.P14400324256073395054

`eq[n, A051698(n)+A013632(n)]`
-/

namespace A145025.P14400324256073395054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n + A013632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A145025.P14400324256073395054

/-! ## A145025.P14385888032747968869

`record[gcd(A020705(n), A033597(n+4))]`
-/

namespace A145025.P14385888032747968869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A020705 n) (A033597 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145025.P14385888032747968869

/-! ## A145025.P8070616235890588380

`record[gcd(n, A151800(n)+A051698(n))]`
-/

namespace A145025.P8070616235890588380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A151800 n + A051698 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145025.P8070616235890588380

/-! ## A145025.P8464794030707286567

`eq[A151800(n)+A051698(n), A005843(n)]`
-/

namespace A145025.P8464794030707286567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n + A051698 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145025.P8464794030707286567

/-! ## A145025.P595117187040402170

`eq[n, A065033(A151800(n)+A051698(n))]`
-/

namespace A145025.P595117187040402170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A151800 n + A051698 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A145025.P595117187040402170

/-! ## A145025.P10098850345770080749

`lt[A051698(n)*A159477(n+1), n²]`
-/

namespace A145025.P10098850345770080749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n * A159477 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A145025.P10098850345770080749

/-! ## A145025.P2122333651003171620

`eq[A033558(A233583(n+1)), A051698(n)]`
-/

namespace A145025.P2122333651003171620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033558 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145025.P2122333651003171620

/-!
# A145026: Fibonacci numbers in A145025.

The programs for A145026, there is no canonical definition to state claims against.
-/

/-! ## A145026.P6961176591003182859

`A299966(A249350(n+1))`
-/

namespace A145026.P6961176591003182859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299966 (A249350 (n + 1)).toNat

end

end A145026.P6961176591003182859

/-! ## A145026.P1094295143592166602

`A086593(2^A055938(n+1))`
-/

namespace A145026.P1094295143592166602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086593 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A055938 (n + 1) : ℤ))).toNat

end

end A145026.P1094295143592166602

/-!
# A145027: a(n) = a(n-1) + a(n-2) + a(n-3) with a(1) = 2, a(2) = 3, a(3) = 4.

The programs for A145027, the canonical program `A145027.P14368156603503912894` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145027 has offset 1).

The definition of A145027 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)` (program `A145027.P14368156603503912894`, by `A145027.P14368156603503912894.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145027.P14368156603503912894

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=2, a(1)=3, a(2)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145027

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P14368156603503912894.Spec : Prop :=
  ∀ n, (P14368156603503912894.a n : ℤ) = A145027 (n + 1)

theorem P14368156603503912894.correct : P14368156603503912894.Spec := by
  intro n
  simp only [A145027, Nat.add_sub_cancel]

end A145027

/-! ## A145027.P3036547925689139002

`ogf((-2-x+x^2)/(-1+x+x^2+x^3))`
-/

namespace A145027.P3036547925689139002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -1] [1, -1, -1, -1] n

end

end A145027.P3036547925689139002

namespace A145027

/-- `ogf((-2-x+x^2)/(-1+x+x^2+x^3))` -/
def P3036547925689139002.Spec : Prop :=
  ∀ n, P3036547925689139002.a n = A145027 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3036547925689139002.correct : P3036547925689139002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145027, Nat.add_sub_cancel, A145027.P3036547925689139002.a, A145027.P14368156603503912894.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145027

/-! ## A145027.P17457614178875715204

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=2, a(1)=3, a(2)=4`
-/

namespace A145027.P17457614178875715204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 4] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 3))

end

end A145027.P17457614178875715204

namespace A145027

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P17457614178875715204.Spec : Prop :=
  ∀ n, (P17457614178875715204.a n : ℤ) = A145027 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17457614178875715204.correct : P17457614178875715204.Spec := by
  intro n
  simp only [A145027, Nat.add_sub_cancel, A145027.P17457614178875715204.a, A145027.P14368156603503912894.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A145027

/-! ## A145027.P7991881073312846898

`∑[2*a(n-1)-a(n-4)]-1` with `a(0)=3, a(1)=1, a(2)=1, a(3)=5`
-/

namespace A145027.P7991881073312846898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, 1, 5] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145027.P7991881073312846898

namespace A145027

/-- `∑[2*a(n-1)-a(n-4)]-1` -/
def P7991881073312846898.Spec : Prop :=
  ∀ n, P7991881073312846898.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7991881073312846898.correct : P7991881073312846898.Spec := by
  sequence_tactic Tactics.keepers_merged [A145027] [A145027.P7991881073312846898.f1, A145027.P7991881073312846898.a, A145027.P14368156603503912894.a] []

end A145027

/-! ## A145027.P574075758823545760

`record[2*abs(a(n-1))-a(n-4)]` with `a(0)=2, a(1)=0, a(2)=1, a(3)=2, a(4)=-1`
-/

namespace A145027.P574075758823545760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 1, 2, -1] fun n f1 =>
  2 * |f1 (n - 1)| - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145027.P574075758823545760

namespace A145027

/-- `record[2*abs(a(n-1))-a(n-4)]` -/
def P574075758823545760.Spec : Prop :=
  ∀ n, P574075758823545760.a n = A145027 (n + 1)

end A145027

/-! ## A145027.P15977109352689577419

`∑[A141523(n)]-1`
-/

namespace A145027.P15977109352689577419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145027.P15977109352689577419

namespace A145027

/-- `∑[A141523(n)]-1` -/
def P15977109352689577419.Spec : Prop :=
  ∀ n, P15977109352689577419.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15977109352689577419.correct : P15977109352689577419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P15977109352689577419.f1, A145027.P15977109352689577419.a, A145027.P14368156603503912894.a] [A141523, A141523.P4161493871090751566.a]

end A145027

/-! ## A145027.P612724374332066125

`2*A196787(n+1)+n`
-/

namespace A145027.P612724374332066125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A196787 (n + 1) + (n : ℤ)

end

end A145027.P612724374332066125

namespace A145027

/-- `2*A196787(n+1)+n` -/
def P612724374332066125.Spec : Prop :=
  ∀ n, P612724374332066125.a n = A145027 (n + 1)

end A145027

/-! ## A145027.P9517647155540731508

`A047081(n)+A000213(n)`
-/

namespace A145027.P9517647155540731508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047081 n + A000213 n

end

end A145027.P9517647155540731508

namespace A145027

/-- `A047081(n)+A000213(n)` -/
def P9517647155540731508.Spec : Prop :=
  ∀ n, P9517647155540731508.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9517647155540731508.correct : P9517647155540731508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P9517647155540731508.a, A145027.P14368156603503912894.a] [A000213, A000213.P15684087444544399495.a, A047081, A047081.P11265777002277718936.a]

end A145027

/-! ## A145027.P2291915943695249083

`A000213(n)+abs(A078042(n))`
-/

namespace A145027.P2291915943695249083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n + |A078042 n|

end

end A145027.P2291915943695249083

namespace A145027

/-- `A000213(n)+abs(A078042(n))` -/
def P2291915943695249083.Spec : Prop :=
  ∀ n, P2291915943695249083.a n = A145027 (n + 1)

end A145027

/-! ## A145027.P11982225031613126294

`∑[A214899(n)]-A000073(n)`
-/

namespace A145027.P11982225031613126294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214899 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000073 n

end

end A145027.P11982225031613126294

namespace A145027

/-- `∑[A214899(n)]-A000073(n)` -/
def P11982225031613126294.Spec : Prop :=
  ∀ n, P11982225031613126294.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11982225031613126294.correct : P11982225031613126294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P11982225031613126294.f1, A145027.P11982225031613126294.a, A145027.P14368156603503912894.a] [A000073, A000073.P7141908421961241923.a, A214899, A214899.P7873589326808880822.a]

end A145027

/-! ## A145027.P14393223501121229032

`A020992(n+1)+A020992(n)`
-/

namespace A145027.P14393223501121229032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020992 (n + 1) + A020992 n

end

end A145027.P14393223501121229032

namespace A145027

/-- `A020992(n+1)+A020992(n)` -/
def P14393223501121229032.Spec : Prop :=
  ∀ n, P14393223501121229032.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14393223501121229032.correct : P14393223501121229032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P14393223501121229032.a, A145027.P14368156603503912894.a] [A020992, A020992.P12214307085020414331.a]

end A145027

/-! ## A145027.P5971454204212579308

`A214825(n)+A001590(n+1)`
-/

namespace A145027.P5971454204212579308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 n + A001590 (n + 1)

end

end A145027.P5971454204212579308

namespace A145027

/-- `A214825(n)+A001590(n+1)` -/
def P5971454204212579308.Spec : Prop :=
  ∀ n, P5971454204212579308.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5971454204212579308.correct : P5971454204212579308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P5971454204212579308.a, A145027.P14368156603503912894.a] [A001590, A001590.P10373931554695472874.a, A214825, A214825.P16612928525741229313.a]

end A145027

/-! ## A145027.P15833682742682871875

`A275778(n)+A000213(n+1)`
-/

namespace A145027.P15833682742682871875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275778 n + A000213 (n + 1)

end

end A145027.P15833682742682871875

namespace A145027

/-- `A275778(n)+A000213(n+1)` -/
def P15833682742682871875.Spec : Prop :=
  ∀ n, P15833682742682871875.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15833682742682871875.correct : P15833682742682871875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P15833682742682871875.a, A145027.P14368156603503912894.a] [A000213, A000213.P15684087444544399495.a, A275778, A275778.P8831256019444750021.a]

end A145027

/-! ## A145027.P3104089700313293397

`A276658(n)+A141036(n+1)`
-/

namespace A145027.P3104089700313293397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276658 n + A141036 (n + 1)

end

end A145027.P3104089700313293397

namespace A145027

/-- `A276658(n)+A141036(n+1)` -/
def P3104089700313293397.Spec : Prop :=
  ∀ n, P3104089700313293397.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3104089700313293397.correct : P3104089700313293397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P3104089700313293397.a, A145027.P14368156603503912894.a] [A141036, A141036.P12016863932233638323.a, A276658, A276658.P15196334201113624955.a]

end A145027

/-! ## A145027.P13605818171721522817

`A214727(n)+A000073(n+2)`
-/

namespace A145027.P13605818171721522817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 n + A000073 (n + 2)

end

end A145027.P13605818171721522817

namespace A145027

/-- `A214727(n)+A000073(n+2)` -/
def P13605818171721522817.Spec : Prop :=
  ∀ n, P13605818171721522817.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13605818171721522817.correct : P13605818171721522817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P13605818171721522817.a, A145027.P14368156603503912894.a] [A000073, A000073.P7141908421961241923.a, A214727, A214727.P11946142167153470616.a]

end A145027

/-! ## A145027.P18209317166599570317

`A141036(n)+A081172(n+2)`
-/

namespace A145027.P18209317166599570317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141036 n + A081172 (n + 2)

end

end A145027.P18209317166599570317

namespace A145027

/-- `A141036(n)+A081172(n+2)` -/
def P18209317166599570317.Spec : Prop :=
  ∀ n, P18209317166599570317.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18209317166599570317.correct : P18209317166599570317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P18209317166599570317.a, A145027.P14368156603503912894.a] [A081172, A081172.P8597232712458185604.a, A141036, A141036.P12016863932233638323.a]

end A145027

/-! ## A145027.P2919913302872387720

`A001590(n+3)+A000213(n)`
-/

namespace A145027.P2919913302872387720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 (n + 3) + A000213 n

end

end A145027.P2919913302872387720

namespace A145027

/-- `A001590(n+3)+A000213(n)` -/
def P2919913302872387720.Spec : Prop :=
  ∀ n, P2919913302872387720.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2919913302872387720.correct : P2919913302872387720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P2919913302872387720.a, A145027.P14368156603503912894.a] [A000213, A000213.P15684087444544399495.a, A001590, A001590.P10373931554695472874.a]

end A145027

/-! ## A145027.P2006112654470961595

`A081172(n)+A000073(n+3)`
-/

namespace A145027.P2006112654470961595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 n + A000073 (n + 3)

end

end A145027.P2006112654470961595

namespace A145027

/-- `A081172(n)+A000073(n+3)` -/
def P2006112654470961595.Spec : Prop :=
  ∀ n, P2006112654470961595.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2006112654470961595.correct : P2006112654470961595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P2006112654470961595.a, A145027.P14368156603503912894.a] [A000073, A000073.P7141908421961241923.a, A081172, A081172.P8597232712458185604.a]

end A145027

/-! ## A145027.P5833814246306681471

`2*A214727(n)-A001590(n)`
-/

namespace A145027.P5833814246306681471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A214727 n - A001590 n

end

end A145027.P5833814246306681471

namespace A145027

/-- `2*A214727(n)-A001590(n)` -/
def P5833814246306681471.Spec : Prop :=
  ∀ n, P5833814246306681471.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5833814246306681471.correct : P5833814246306681471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P5833814246306681471.a, A145027.P14368156603503912894.a] [A001590, A001590.P10373931554695472874.a, A214727, A214727.P11946142167153470616.a]

end A145027

/-! ## A145027.P16477146809922651902

`A214727(n)+∑[A001590(n+1)]`
-/

namespace A145027.P16477146809922651902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145027.P16477146809922651902

namespace A145027

/-- `A214727(n)+∑[A001590(n+1)]` -/
def P16477146809922651902.Spec : Prop :=
  ∀ n, P16477146809922651902.a n = A145027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16477146809922651902.correct : P16477146809922651902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145027] [A145027.P16477146809922651902.f1, A145027.P16477146809922651902.a, A145027.P14368156603503912894.a] [A001590, A001590.P10373931554695472874.a, A214727, A214727.P11946142167153470616.a]

end A145027

/-!
# A145028: a(n) = a(n-1) + a(n-2) + a(n-3) + a(n-4).

The programs for A145028, the canonical program `A145028.P8288650275237202974` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145028 has offset 1).

The definition of A145028 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)+a(n-4)` (program `A145028.P8288650275237202974`, by `A145028.P8288650275237202974.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145028.P14107338403253791117

`ogf((1+x-2x^3)/(1-x-x^2-x^3-x^4))`
-/

namespace A145028.P14107338403253791117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, -2] [1, -1, -1, -1, -1] n

end

end A145028.P14107338403253791117

namespace A145028

/-- `ogf((1+x-2x^3)/(1-x-x^2-x^3-x^4))` -/
def P14107338403253791117.Spec : Prop :=
  ∀ n, P14107338403253791117.a n = A145028 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14107338403253791117.correct : P14107338403253791117.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145028, Nat.add_sub_cancel, A145028.P14107338403253791117.a, A145028.P8288650275237202974.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145028

/-! ## A145028.P8288650275237202974

`a(n-1)+a(n-2)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145028

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)` -/
def P8288650275237202974.Spec : Prop :=
  ∀ n, (P8288650275237202974.a n : ℤ) = A145028 (n + 1)

theorem P8288650275237202974.correct : P8288650275237202974.Spec := by
  intro n
  simp only [A145028, Nat.add_sub_cancel]

end A145028

/-! ## A145028.P4747169247588022520

`2*a(n-1)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=10`
-/

namespace A145028.P4747169247588022520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 10] fun n a =>
  2 * a (n - 1) - a (n - 5)

end

end A145028.P4747169247588022520

namespace A145028

/-- `2*a(n-1)-a(n-5)` -/
def P4747169247588022520.Spec : Prop :=
  ∀ n, P4747169247588022520.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4747169247588022520.correct : P4747169247588022520.Spec := by
  sequence_tactic Tactics.keepers_merged [A145028] [A145028.P4747169247588022520.a, A145028.P8288650275237202974.a] []

end A145028

/-! ## A145028.P16881522650465005363

`a(n-1)+a(n-1)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=10`
-/

namespace A145028.P16881522650465005363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4, 10] fun n a =>
  a (n - 1) + (a (n - 1) - a (n - 5))

end

end A145028.P16881522650465005363

namespace A145028

/-- `a(n-1)+a(n-1)-a(n-5)` -/
def P16881522650465005363.Spec : Prop :=
  ∀ n, P16881522650465005363.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16881522650465005363.correct : P16881522650465005363.Spec := by
  sequence_tactic Tactics.keepers_merged [A145028] [A145028.P16881522650465005363.a, A145028.P8288650275237202974.a] []

end A145028

/-! ## A145028.P13358379490215649714

`A000288(n)+∑[A251655(n)]`
-/

namespace A145028.P13358379490215649714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251655 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000288 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145028.P13358379490215649714

namespace A145028

/-- `A000288(n)+∑[A251655(n)]` -/
def P13358379490215649714.Spec : Prop :=
  ∀ n, P13358379490215649714.a n = A145028 (n + 1)

end A145028

/-! ## A145028.P7848684747347091717

`A251705(n)+record[A001631(n)]`
-/

namespace A145028.P7848684747347091717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001631 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251705 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145028.P7848684747347091717

namespace A145028

/-- `A251705(n)+record[A001631(n)]` -/
def P7848684747347091717.Spec : Prop :=
  ∀ n, P7848684747347091717.a n = A145028 (n + 1)

end A145028

/-! ## A145028.P12536106434009819918

`A001630(n+1)+A000288(n)`
-/

namespace A145028.P12536106434009819918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 (n + 1) + A000288 n

end

end A145028.P12536106434009819918

namespace A145028

/-- `A001630(n+1)+A000288(n)` -/
def P12536106434009819918.Spec : Prop :=
  ∀ n, P12536106434009819918.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12536106434009819918.correct : P12536106434009819918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P12536106434009819918.a, A145028.P8288650275237202974.a] [A000288, A000288.P7474522399124431346.a, A001630, A001630.P861898949444330519.a]

end A145028

/-! ## A145028.P18281013693672518413

`A251654(n)+A000078(n+3)`
-/

namespace A145028.P18281013693672518413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251654 n + A000078 (n + 3)

end

end A145028.P18281013693672518413

namespace A145028

/-- `A251654(n)+A000078(n+3)` -/
def P18281013693672518413.Spec : Prop :=
  ∀ n, P18281013693672518413.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18281013693672518413.correct : P18281013693672518413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P18281013693672518413.a, A145028.P8288650275237202974.a] [A000078, A000078.P12373634374590648917.a, A251654, A251654.P1495825928344748751.a]

end A145028

/-! ## A145028.P10884128042012443555

`A251705(n)+A001631(n+3)`
-/

namespace A145028.P10884128042012443555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251705 n + A001631 (n + 3)

end

end A145028.P10884128042012443555

namespace A145028

/-- `A251705(n)+A001631(n+3)` -/
def P10884128042012443555.Spec : Prop :=
  ∀ n, P10884128042012443555.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10884128042012443555.correct : P10884128042012443555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P10884128042012443555.a, A145028.P8288650275237202974.a] [A001631, A001631.P8118101284238173115.a, A251705, A251705.P9423670588151512269.a]

end A145028

/-! ## A145028.P11663370655263469290

`A001630(n+1)+A251705(n)+A000078(n)`
-/

namespace A145028.P11663370655263469290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 (n + 1) + (A251705 n + A000078 n)

end

end A145028.P11663370655263469290

namespace A145028

/-- `A001630(n+1)+A251705(n)+A000078(n)` -/
def P11663370655263469290.Spec : Prop :=
  ∀ n, P11663370655263469290.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11663370655263469290.correct : P11663370655263469290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P11663370655263469290.a, A145028.P8288650275237202974.a] [A000078, A000078.P12373634374590648917.a, A001630, A001630.P861898949444330519.a, A251705, A251705.P9423670588151512269.a]

end A145028

/-! ## A145028.P10617512653305037882

`A000288(n+1)+A251654(n)+A001631(n)`
-/

namespace A145028.P10617512653305037882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000288 (n + 1) + (A251654 n + A001631 n)

end

end A145028.P10617512653305037882

namespace A145028

/-- `A000288(n+1)+A251654(n)+A001631(n)` -/
def P10617512653305037882.Spec : Prop :=
  ∀ n, P10617512653305037882.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10617512653305037882.correct : P10617512653305037882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P10617512653305037882.a, A145028.P8288650275237202974.a] [A000288, A000288.P7474522399124431346.a, A001631, A001631.P8118101284238173115.a, A251654, A251654.P1495825928344748751.a]

end A145028

/-! ## A145028.P4433417543089516128

`A001630(n+1)+A251704(n)+A001631(n)`
-/

namespace A145028.P4433417543089516128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 (n + 1) + (A251704 n + A001631 n)

end

end A145028.P4433417543089516128

namespace A145028

/-- `A001630(n+1)+A251704(n)+A001631(n)` -/
def P4433417543089516128.Spec : Prop :=
  ∀ n, P4433417543089516128.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4433417543089516128.correct : P4433417543089516128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P4433417543089516128.a, A145028.P8288650275237202974.a] [A001630, A001630.P861898949444330519.a, A001631, A001631.P8118101284238173115.a, A251704, A251704.P7788607870769138494.a]

end A145028

/-! ## A145028.P9582416732848315675

`A251655(n+1)+A251655(n)+A001631(n)`
-/

namespace A145028.P9582416732848315675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251655 (n + 1) + (A251655 n + A001631 n)

end

end A145028.P9582416732848315675

namespace A145028

/-- `A251655(n+1)+A251655(n)+A001631(n)` -/
def P9582416732848315675.Spec : Prop :=
  ∀ n, P9582416732848315675.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9582416732848315675.correct : P9582416732848315675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P9582416732848315675.a, A145028.P8288650275237202974.a] [A001631, A001631.P8118101284238173115.a, A251655, A251655.P6827696213836453210.a, A000078, A000078.P12373634374590648917.a]

end A145028

/-! ## A145028.P14198210996118392491

`A251704(n+1)+A251655(n)+A251654(n)`
-/

namespace A145028.P14198210996118392491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251704 (n + 1) + (A251655 n + A251654 n)

end

end A145028.P14198210996118392491

namespace A145028

/-- `A251704(n+1)+A251655(n)+A251654(n)` -/
def P14198210996118392491.Spec : Prop :=
  ∀ n, P14198210996118392491.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14198210996118392491.correct : P14198210996118392491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P14198210996118392491.a, A145028.P8288650275237202974.a] [A251654, A251654.P1495825928344748751.a, A251655, A251655.P6827696213836453210.a, A251704, A251704.P7788607870769138494.a, A000078, A000078.P12373634374590648917.a]

end A145028

/-! ## A145028.P13046673897591549050

`A000078(n+1)+A251703(n)+A001630(n+1)`
-/

namespace A145028.P13046673897591549050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000078 (n + 1) + (A251703 n + A001630 (n + 1))

end

end A145028.P13046673897591549050

namespace A145028

/-- `A000078(n+1)+A251703(n)+A001630(n+1)` -/
def P13046673897591549050.Spec : Prop :=
  ∀ n, P13046673897591549050.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13046673897591549050.correct : P13046673897591549050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P13046673897591549050.a, A145028.P8288650275237202974.a] [A000078, A000078.P12373634374590648917.a, A001630, A001630.P861898949444330519.a, A251703, A251703.P11193644302280101743.a]

end A145028

/-! ## A145028.P1464498630104846011

`A001630(n+1)+A251656(n)+A001631(n+1)`
-/

namespace A145028.P1464498630104846011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 (n + 1) + (A251656 n + A001631 (n + 1))

end

end A145028.P1464498630104846011

namespace A145028

/-- `A001630(n+1)+A251656(n)+A001631(n+1)` -/
def P1464498630104846011.Spec : Prop :=
  ∀ n, P1464498630104846011.a n = A145028 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1464498630104846011.correct : P1464498630104846011.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A145028] [A145028.P1464498630104846011.a, A145028.P8288650275237202974.a] [A001630, A001630.P861898949444330519.a, A001631, A001631.P8118101284238173115.a, A251656, A251656.P5740695371282096240.a, A000078, A000078.P12373634374590648917.a]

end A145028

/-! ## A145028.P6538631150264162216

`Δ[A001630(n)+record[A001631(n)]]`
-/

namespace A145028.P6538631150264162216
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001631 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 n + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145028.P6538631150264162216

namespace A145028

/-- `Δ[A001630(n)+record[A001631(n)]]` -/
def P6538631150264162216.Spec : Prop :=
  ∀ n, P6538631150264162216.a n = A145028 (n + 1)

end A145028

/-! ## A145028.P1114350988087722095

`(A251655(n)+A100532(n+1))/2`
-/

namespace A145028.P1114350988087722095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251655 n + A100532 (n + 1) : ℚ) / 2

end

end A145028.P1114350988087722095

namespace A145028

/-- `(A251655(n)+A100532(n+1))/2` -/
def P1114350988087722095.Spec : Prop :=
  ∀ n, P1114350988087722095.a n = (A145028 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1114350988087722095.correct : P1114350988087722095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P1114350988087722095.a, A145028.P8288650275237202974.a] [A100532, A100532.P7492599170837734440.a, A251655, A251655.P6827696213836453210.a, A000078, A000078.P12373634374590648917.a]

end A145028

/-! ## A145028.P16335207951422773325

`A100532(n+1)-(A251704(n+1)+A251654(n))`
-/

namespace A145028.P16335207951422773325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100532 (n + 1) - (A251704 (n + 1) + A251654 n)

end

end A145028.P16335207951422773325

namespace A145028

/-- `A100532(n+1)-(A251704(n+1)+A251654(n))` -/
def P16335207951422773325.Spec : Prop :=
  ∀ n, P16335207951422773325.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16335207951422773325.correct : P16335207951422773325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P16335207951422773325.a, A145028.P8288650275237202974.a] [A100532, A100532.P7492599170837734440.a, A251654, A251654.P1495825928344748751.a, A251704, A251704.P7788607870769138494.a]

end A145028

/-! ## A145028.P10451522364506898302

`Δ[A089074(n)-(A000288(n)+A000078(n))]`
-/

namespace A145028.P10451522364506898302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089074 n - (A000288 n + A000078 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145028.P10451522364506898302

namespace A145028

/-- `Δ[A089074(n)-(A000288(n)+A000078(n))]` -/
def P10451522364506898302.Spec : Prop :=
  ∀ n, P10451522364506898302.a n = A145028 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10451522364506898302.correct : P10451522364506898302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145028] [A145028.P10451522364506898302.f1, A145028.P10451522364506898302.a, A145028.P8288650275237202974.a] [A000078, A000078.P12373634374590648917.a, A000288, A000288.P7474522399124431346.a, A089074, A089074.P15468089691723321055.a]

end A145028

/-!
# A145029: Pentanacci numbers: a(n)=a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5), {1,2,3,4,5...}.

The programs for A145029, the canonical program `A145029.P3959200243693724933` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145029 has offset 1).

The definition of A145029 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` (program `A145029.P3959200243693724933`, by `A145029.P3959200243693724933.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145029.P7814589023142059654

`ogf((1+x-2x^3-5x^4)/(1-x-x^2-x^3-x^4-x^5))`
-/

namespace A145029.P7814589023142059654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, -2, -5] [1, -1, -1, -1, -1, -1] n

end

end A145029.P7814589023142059654

namespace A145029

/-- `ogf((1+x-2x^3-5x^4)/(1-x-x^2-x^3-x^4-x^5))` -/
def P7814589023142059654.Spec : Prop :=
  ∀ n, P7814589023142059654.a n = A145029 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7814589023142059654.correct : P7814589023142059654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145029, Nat.add_sub_cancel, A145029.P7814589023142059654.a, A145029.P3959200243693724933.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145029

/-! ## A145029.P3959200243693724933

`a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145029

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` -/
def P3959200243693724933.Spec : Prop :=
  ∀ n, (P3959200243693724933.a n : ℤ) = A145029 (n + 1)

theorem P3959200243693724933.correct : P3959200243693724933.Spec := by
  intro n
  simp only [A145029, Nat.add_sub_cancel]

end A145029

/-! ## A145029.P11457670060549368821

`A135056(n)+A000322(n)`
-/

namespace A145029.P11457670060549368821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135056 n + A000322 n

end

end A145029.P11457670060549368821

namespace A145029

/-- `A135056(n)+A000322(n)` -/
def P11457670060549368821.Spec : Prop :=
  ∀ n, P11457670060549368821.a n = A145029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11457670060549368821.correct : P11457670060549368821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145029] [A145029.P11457670060549368821.a, A145029.P3959200243693724933.a] [A000322, A000322.P11799606258614685425.a, A135056, A135056.P186587444853908980.a]

end A145029

/-! ## A145029.P794467821253720540

`A135055(n)+3*A000322(n)`
-/

namespace A145029.P794467821253720540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135055 n + 3 * A000322 n

end

end A145029.P794467821253720540

namespace A145029

/-- `A135055(n)+3*A000322(n)` -/
def P794467821253720540.Spec : Prop :=
  ∀ n, P794467821253720540.a n = A145029 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P794467821253720540.correct : P794467821253720540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145029] [A145029.P794467821253720540.a, A145029.P3959200243693724933.a] [A000322, A000322.P11799606258614685425.a, A135055, A135055.P14920395580388249474.a]

end A145029

/-! ## A145029.P3489916637899270550

`A135055(n+6)-A023424(n)`
-/

namespace A145029.P3489916637899270550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135055 (n + 6) - A023424 n

end

end A145029.P3489916637899270550

namespace A145029

/-- `A135055(n+6)-A023424(n)` -/
def P3489916637899270550.Spec : Prop :=
  ∀ n, P3489916637899270550.a n = A145029 (n + 1)

end A145029

/-! ## A145029.P5489815557745103881

`A135493(n+1)+A135056(n)-A023424(n)`
-/

namespace A145029.P5489815557745103881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135493 (n + 1) + (A135056 n - A023424 n)

end

end A145029.P5489815557745103881

namespace A145029

/-- `A135493(n+1)+A135056(n)-A023424(n)` -/
def P5489815557745103881.Spec : Prop :=
  ∀ n, P5489815557745103881.a n = A145029 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5489815557745103881.correct : P5489815557745103881.Spec := by
  sequence_tactic Tactics.window7_closers_references [A145029] [A145029.P5489815557745103881.a, A145029.P3959200243693724933.a] [A023424, A023424.P3701380126245831961.a, A135056, A135056.P186587444853908980.a, A135493, A135493.P54940314983461200.a]

end A145029

/-!
# A145030: Hexanacci numbers: a(n)=a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)+a(n-6), {0,1,2,3,4,5...}.

The programs for A145030, the canonical program `A145030.P8528091955268604378` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145030 has offset 1).

The definition of A145030 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` (program `A145030.P8528091955268604378`, by `A145030.P8528091955268604378.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145030.P17000331672441804678

`ogf((x+x^2-2x^4-5x^5)/(1-x-x^2-x^3-x^4-x^5-x^6))`
-/

namespace A145030.P17000331672441804678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, -2, -5] [1, -1, -1, -1, -1, -1, -1] n

end

end A145030.P17000331672441804678

namespace A145030

/-- `ogf((x+x^2-2x^4-5x^5)/(1-x-x^2-x^3-x^4-x^5-x^6))` -/
def P17000331672441804678.Spec : Prop :=
  ∀ n, P17000331672441804678.a n = A145030 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17000331672441804678.correct : P17000331672441804678.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145030, Nat.add_sub_cancel, A145030.P17000331672441804678.a, A145030.P8528091955268604378.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145030

/-! ## A145030.P8528091955268604378

`a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145030

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` -/
def P8528091955268604378.Spec : Prop :=
  ∀ n, (P8528091955268604378.a n : ℤ) = A145030 (n + 1)

theorem P8528091955268604378.correct : P8528091955268604378.Spec := by
  intro n
  simp only [A145030, Nat.add_sub_cancel]

end A145030

/-! ## A145030.P14667918649811670614

`A316945(A028495(n))+n`
-/

namespace A145030.P14667918649811670614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316945 (A028495 n).toNat + (n : ℤ)

end

end A145030.P14667918649811670614

namespace A145030

/-- `A316945(A028495(n))+n` -/
def P14667918649811670614.Spec : Prop :=
  ∀ n, P14667918649811670614.a n = A145030 (n + 1)

end A145030

/-! ## A145030.P16937499354971167199

`lt[A334593(A334573(2*(n+1))), 9]`
-/

namespace A145030.P16937499354971167199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334593 (A334573 (2 * (n + 1))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A145030.P16937499354971167199

namespace A145030

/-- `lt[A334593(A334573(2*(n+1))), 9]` -/
def P16937499354971167199.Spec : Prop :=
  ∀ n, (P16937499354971167199.a n : ℤ) = A145030 (n + 1)

end A145030

/-! ## A145030.P814901866783113169

`lt[A032759((2-n)²+1), A239050(n+1)]`
-/

namespace A145030.P814901866783113169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032759 ((2 - (n : ℤ)) ^ 2 + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239050 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A145030.P814901866783113169

namespace A145030

/-- `lt[A032759((2-n)²+1), A239050(n+1)]` -/
def P814901866783113169.Spec : Prop :=
  ∀ n, (P814901866783113169.a n : ℤ) = A145030 (n + 1)

end A145030

/-!
# A145031: Smallest odd n-almost prime m such that m-2 and m+2 are both prime (cousin primes).

The programs for A145031, there is no canonical definition to state claims against.
-/

/-! ## A145031.P8181920552758123327

`∩[A087679(n+1), A133813(n+1)]`
-/

namespace A145031.P8181920552758123327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145031.P8181920552758123327

/-! ## A145031.P3826839897488089907

`A322865(A064989(n+1)*A128356(n+1))`
-/

namespace A145031.P3826839897488089907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322865 (A064989 (n + 1) * A128356 (n + 1)).toNat

end

end A145031.P3826839897488089907

/-!
# A145032: If t(n) is the maximal triangular number not exceeding n, then a(n) is the n-th prime for which a(n)-t(a(n)) is a triangular number.

The programs for A145032, there is no canonical definition to state claims against.
-/

/-! ## A145032.P310735992660958335

`p?[eq[3, A227727(n)]]`
-/

namespace A145032.P310735992660958335
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227727 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145032.P310735992660958335

/-! ## A145032.P9566186536358887930

`p?[lt[A057945(n), 3]]`
-/

namespace A145032.P9566186536358887930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057945 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145032.P9566186536358887930

/-! ## A145032.P776756187356276026

`p?[n*A220280(n+1)]`
-/

namespace A145032.P776756187356276026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A220280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145032.P776756187356276026

/-! ## A145032.P16474447571426868353

`eq[A227727(n), A323774(n)]`
-/

namespace A145032.P16474447571426868353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227727 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323774 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P16474447571426868353

/-! ## A145032.P9987703911631654110

`p?[lt[A002262(A002262(n)), 1]]`
-/

namespace A145032.P9987703911631654110
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A002262 n).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A145032.P9987703911631654110

/-! ## A145032.P16763728621966978549

`eq[A003415(n), A220280(n+1)]`
-/

namespace A145032.P16763728621966978549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P16763728621966978549

/-! ## A145032.P17288893145867891642

`eq[A018783(n), A220280(n+1)]`
-/

namespace A145032.P17288893145867891642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P17288893145867891642

/-! ## A145032.P16457842642094834518

`eq[A175126(n), A220280(n+1)]`
-/

namespace A145032.P16457842642094834518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P16457842642094834518

/-! ## A145032.P12933266746788343847

`eq[A220280(n+1), A302055(n)]`
-/

namespace A145032.P12933266746788343847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302055 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P12933266746788343847

/-! ## A145032.P7646999593644668290

`eq[A220280(n+1), A369971(n)]`
-/

namespace A145032.P7646999593644668290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369971 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A145032.P7646999593644668290

/-!
# A145033: T(n,k) is the number of amenable quasi-idempotent order-decreasing partial one-one transformations (of an n-chain) of height k (height(alpha) = |Im(alpha)|).

The programs for A145033, the canonical program `A145033.P6200297129729326715` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145033 has offset 0).

The definition of A145033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145033.P6200297129729326715

`C(row(n), col(n))*((row(n)-col(n))*(col(n)+1)+1)/(row(n)-col(n)+1)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145033

/-- `C(row(n), col(n))*((row(n)-col(n))*(col(n)+1)+1)/(row(n)-col(n)+1)` -/
def P6200297129729326715.Spec : Prop :=
  ∀ n, P6200297129729326715.a n = (A145033 n : ℚ)

end A145033

/-! ## A145033.P7759538337159624869

`floor(sqrt(A034261(1+n)²+1))`
-/

namespace A145033.P7759538337159624869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A034261 (1 + n) ^ 2 + 1)

end

end A145033.P7759538337159624869

namespace A145033

/-- `floor(sqrt(A034261(1+n)²+1))` -/
def P7759538337159624869.Spec : Prop :=
  ∀ n, P7759538337159624869.a n = A145033 n

end A145033

/-! ## A145033.P5649358918780747416

`A034261(char[∑[n-1]]+1+n)`
-/

namespace A145033.P5649358918780747416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034261 ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 + n)

end

end A145033.P5649358918780747416

namespace A145033

/-- `A034261(char[∑[n-1]]+1+n)` -/
def P5649358918780747416.Spec : Prop :=
  ∀ n, P5649358918780747416.a n = A145033 n

end A145033

/-! ## A145033.P3605636049853287398

`A028310(A034261(n+1))`
-/

namespace A145033.P3605636049853287398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A034261 (n + 1)).toNat

end

end A145033.P3605636049853287398

namespace A145033

/-- `A028310(A034261(n+1))` -/
def P3605636049853287398.Spec : Prop :=
  ∀ n, P3605636049853287398.a n = A145033 n

end A145033

/-! ## A145033.P11984535439857923247

`A128710(n)-A074909(n)`
-/

namespace A145033.P11984535439857923247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128710 n - A074909 n

end

end A145033.P11984535439857923247

namespace A145033

/-- `A128710(n)-A074909(n)` -/
def P11984535439857923247.Spec : Prop :=
  ∀ n, P11984535439857923247.a n = A145033 n

end A145033

/-! ## A145033.P2575689300891020601

`A065033(2*A034261(n+1))`
-/

namespace A145033.P2575689300891020601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * A034261 (n + 1)).toNat

end

end A145033.P2575689300891020601

namespace A145033

/-- `A065033(2*A034261(n+1))` -/
def P2575689300891020601.Spec : Prop :=
  ∀ n, P2575689300891020601.a n = A145033 n

end A145033

/-! ## A145033.P9929282906949681459

`A123108(2*A034261(n+1))`
-/

namespace A145033.P9929282906949681459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (2 * A034261 (n + 1)).toNat

end

end A145033.P9929282906949681459

namespace A145033

/-- `A123108(2*A034261(n+1))` -/
def P9929282906949681459.Spec : Prop :=
  ∀ n, P9929282906949681459.a n = A145033 n

end A145033

/-! ## A145033.P5575084094131325782

`A214292(n)+A128133(n+1)`
-/

namespace A145033.P5575084094131325782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214292 n + A128133 (n + 1)

end

end A145033.P5575084094131325782

namespace A145033

/-- `A214292(n)+A128133(n+1)` -/
def P5575084094131325782.Spec : Prop :=
  ∀ n, P5575084094131325782.a n = A145033 n

end A145033

/-! ## A145033.P533145613780144376

`A124727(n+1)-A051601(n)`
-/

namespace A145033.P533145613780144376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124727 (n + 1) - A051601 n

end

end A145033.P533145613780144376

namespace A145033

/-- `A124727(n+1)-A051601(n)` -/
def P533145613780144376.Spec : Prop :=
  ∀ n, P533145613780144376.a n = A145033 n

end A145033

/-! ## A145033.P6814027248533029576

`∏{d}[A034261(n+1), A014963(#)]`
-/

namespace A145033.P6814027248533029576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A014963 d

end

end A145033.P6814027248533029576

namespace A145033

/-- `∏{d}[A034261(n+1), A014963(#)]` -/
def P6814027248533029576.Spec : Prop :=
  ∀ n, P6814027248533029576.a n = A145033 n

end A145033

/-!
# A145034: T(n,k) is the number of order-decreasing and order-preserving partial transformations (of an n-chain) of width (width(alpha) = |Dom(alpha)|) and waist (waist(alpha) = max(Im(alpha))) both equal to k.

The programs for A145034, there is no canonical definition to state claims against.
-/

/-! ## A145034.P10304072503430012266

`A292630(n)-A060576(A156953(n)²)`
-/

namespace A145034.P10304072503430012266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292630 n - A060576 (A156953 n ^ 2).toNat

end

end A145034.P10304072503430012266

/-! ## A145034.P549098816503281538

`A292975(n)+A018843(A107616(n+1))`
-/

namespace A145034.P549098816503281538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292975 n + A018843 (A107616 (n + 1)).toNat

end

end A145034.P549098816503281538

/-! ## A145034.P14091406341487211261

`A335460(A030068(n+1))+A292975(n)`
-/

namespace A145034.P14091406341487211261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335460 (A030068 (n + 1)).toNat + A292975 n

end

end A145034.P14091406341487211261

/-! ## A145034.P16358411558560129152

`A073133(n+1)-A128174(A037124(2*n+5))`
-/

namespace A145034.P16358411558560129152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073133 (n + 1) - A128174 (A037124 (2 * n + 5)).toNat

end

end A145034.P16358411558560129152

/-! ## A145034.P13218958272342732074

`A286933(A077168(n)+A003056(n))`
-/

namespace A145034.P13218958272342732074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286933 (A077168 n + A003056 n).toNat

end

end A145034.P13218958272342732074

/-!
# A145036: T(n,k) is the number of idempotent order-decreasing and order-preserving partial transformations (of an n-chain) of waist k (waist(alpha) = max(Im(alpha))).

The programs for A145036, there is no canonical definition to state claims against.
-/

/-! ## A145036.P560748913832419821

`A057728(n+1)*A124302(A002262(n))`
-/

namespace A145036.P560748913832419821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 1) * A124302 (A002262 n).toNat

end

end A145036.P560748913832419821

/-! ## A145036.P16119025561640271841

`Δ[A023758(n+1)]*A124302(A002262(n))`
-/

namespace A145036.P16119025561640271841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A124302 (A002262 n).toNat

end

end A145036.P16119025561640271841

/-! ## A145036.P9756903632991234772

`A057728(n+1)*A124302(A144328(n+1))`
-/

namespace A145036.P9756903632991234772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 1) * A124302 (A144328 (n + 1)).toNat

end

end A145036.P9756903632991234772

/-! ## A145036.P8421595337824531755

`2^(A193592(n)-1)*A124302(A002262(n))`
-/

namespace A145036.P8421595337824531755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A193592 n - 1 : ℤ) * (A124302 (A002262 n).toNat : ℚ)

end

end A145036.P8421595337824531755

/-! ## A145036.P10104815859955830780

`Δ[A023758(n+1)]*A124302(A144328(n+1))`
-/

namespace A145036.P10104815859955830780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A124302 (A144328 (n + 1)).toNat

end

end A145036.P10104815859955830780

/-! ## A145036.P4389818875626161811

`A059268(A056943(n))*A124302(A002262(n))`
-/

namespace A145036.P4389818875626161811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A056943 n).toNat * A124302 (A002262 n).toNat

end

end A145036.P4389818875626161811

/-! ## A145036.P16612051970886056326

`A140472(gcd(A036561(n), A155118(n)))`
-/

namespace A145036.P16612051970886056326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140472 (Int.gcd (A036561 n) (A155118 n))

end

end A145036.P16612051970886056326

/-!
# A145037: Number of 1's minus number of 0's in the binary representation of n.

The programs for A145037, the canonical program `A145037.P925688750715602079` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145037 has offset 0).

The definition of A145037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145037.P925688750715602079

`a(floor(n/2))-(-1)^n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145037

/-- `a(floor(n/2))-(-1)^n` -/
def P925688750715602079.Spec : Prop :=
  ∀ n, P925688750715602079.a n = A145037 n

theorem P925688750715602079.correct : P925688750715602079.Spec := by
  intro n
  simp only [A145037]

end A145037

/-! ## A145037.P3366069002895243503

`a(floor(n/2))-xor(1, n)+n` with `a(0)=0`
-/

namespace A145037.P3366069002895243503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat - (Nat.xor 1 n : ℤ) + (n : ℤ)

end

end A145037.P3366069002895243503

namespace A145037

/-- `a(floor(n/2))-xor(1, n)+n` -/
def P3366069002895243503.Spec : Prop :=
  ∀ n, P3366069002895243503.a n = A145037 n

end A145037

/-! ## A145037.P6476980253523876603

`(-1)^(n+1)+a(floor(n/2))` with `a(0)=0`
-/

namespace A145037.P6476980253523876603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (-1) ^ (n + 1) + a ⌊(n : ℚ) / 2⌋.toNat

end

end A145037.P6476980253523876603

namespace A145037

/-- `(-1)^(n+1)+a(floor(n/2))` -/
def P6476980253523876603.Spec : Prop :=
  ∀ n, P6476980253523876603.a n = A145037 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6476980253523876603.correct : P6476980253523876603.Spec := by
  intro n
  simp only [A145037, Nat.add_sub_cancel, A145037.P6476980253523876603.a, A145037.P925688750715602079.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A145037

/-! ## A145037.P12652862422953728341

`∑[a(floor(n/2))-a(n-1)]` with `a(0)=0, a(1)=1, a(2)=-1`
-/

namespace A145037.P12652862422953728341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145037.P12652862422953728341

namespace A145037

/-- `∑[a(floor(n/2))-a(n-1)]` -/
def P12652862422953728341.Spec : Prop :=
  ∀ n, P12652862422953728341.a n = A145037 n

end A145037

/-! ## A145037.P17544623600048556169

`a(floor(n/2))+n%2-char[2*n]` with `a(0)=0`
-/

namespace A145037.P17544623600048556169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A145037.P17544623600048556169

namespace A145037

/-- `a(floor(n/2))+n%2-char[2*n]` -/
def P17544623600048556169.Spec : Prop :=
  ∀ n, P17544623600048556169.a n = A145037 n

end A145037

/-! ## A145037.P2453546284474123862

`∑[A269735(n)]`
-/

namespace A145037.P2453546284474123862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145037.P2453546284474123862

namespace A145037

/-- `∑[A269735(n)]` -/
def P2453546284474123862.Spec : Prop :=
  ∀ n, P2453546284474123862.a n = A145037 n

end A145037

/-! ## A145037.P7871180522318146654

`floor(acot(n)-A037861(n))`
-/

namespace A145037.P7871180522318146654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) - (A037861 n : ℝ)⌋

end

end A145037.P7871180522318146654

namespace A145037

/-- `floor(acot(n)-A037861(n))` -/
def P7871180522318146654.Spec : Prop :=
  ∀ n, P7871180522318146654.a n = A145037 n

end A145037

/-! ## A145037.P7556010740077430239

`A124754(xor(n, floor(n/2)))`
-/

namespace A145037.P7556010740077430239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat

end

end A145037.P7556010740077430239

namespace A145037

/-- `A124754(xor(n, floor(n/2)))` -/
def P7556010740077430239.Spec : Prop :=
  ∀ n, P7556010740077430239.a n = A145037 n

end A145037

/-! ## A145037.P6504459522351364694

`∑[1-val(abs(1-n)+1, 2)]-A080791(n)`
-/

namespace A145037.P6504459522351364694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.valuation (|1 - (n : ℤ)| + 1).toNat 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A080791 n

end

end A145037.P6504459522351364694

namespace A145037

/-- `∑[1-val(abs(1-n)+1, 2)]-A080791(n)` -/
def P6504459522351364694.Spec : Prop :=
  ∀ n, P6504459522351364694.a n = A145037 n

end A145037

/-! ## A145037.P14149627708809053382

`A343938(A333219(n+1))`
-/

namespace A145037.P14149627708809053382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343938 (A333219 (n + 1)).toNat

end

end A145037.P14149627708809053382

namespace A145037

/-- `A343938(A333219(n+1))` -/
def P14149627708809053382.Spec : Prop :=
  ∀ n, P14149627708809053382.a n = A145037 n

end A145037

/-! ## A145037.P2938038583210445365

`A000007(n)-A037861(n)`
-/

namespace A145037.P2938038583210445365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A037861 n

end

end A145037.P2938038583210445365

namespace A145037

/-- `A000007(n)-A037861(n)` -/
def P2938038583210445365.Spec : Prop :=
  ∀ n, P2938038583210445365.a n = A145037 n

end A145037

/-! ## A145037.P5748334222956162432

`A000120(n)-A080791(n)`
-/

namespace A145037.P5748334222956162432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A080791 n

end

end A145037.P5748334222956162432

namespace A145037

/-- `A000120(n)-A080791(n)` -/
def P5748334222956162432.Spec : Prop :=
  ∀ n, P5748334222956162432.a n = A145037 n

end A145037

/-! ## A145037.P13507623347924520750

`A037861(n)*A057428(n)`
-/

namespace A145037.P13507623347924520750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n * A057428 n

end

end A145037.P13507623347924520750

namespace A145037

/-- `A037861(n)*A057428(n)` -/
def P13507623347924520750.Spec : Prop :=
  ∀ n, P13507623347924520750.a n = A145037 n

end A145037

/-! ## A145037.P6721070625464133274

`A037861(n)*A080301(n)`
-/

namespace A145037.P6721070625464133274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037861 n * A080301 n

end

end A145037.P6721070625464133274

namespace A145037

/-- `A037861(n)*A080301(n)` -/
def P6721070625464133274.Spec : Prop :=
  ∀ n, P6721070625464133274.a n = A145037 n

end A145037

/-! ## A145037.P17156721960431901450

`A000120(n)-log2(A080100(n))`
-/

namespace A145037.P17156721960431901450
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000120 n : ℝ) - Real.logb 2 (A080100 n : ℝ)

end

end A145037.P17156721960431901450

namespace A145037

/-- `A000120(n)-log2(A080100(n))` -/
def P17156721960431901450.Spec : Prop :=
  ∀ n, P17156721960431901450.a n = (A145037 n : ℝ)

end A145037

/-! ## A145037.P8923286252128045137

`log2(A001316(n))-A080791(n)`
-/

namespace A145037.P8923286252128045137
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 n : ℝ) - (A080791 n : ℝ)

end

end A145037.P8923286252128045137

namespace A145037

/-- `log2(A001316(n))-A080791(n)` -/
def P8923286252128045137.Spec : Prop :=
  ∀ n, P8923286252128045137.a n = (A145037 n : ℝ)

end A145037

/-! ## A145037.P4022568367802278236

`A000120(n)-∑[A089263(n)]`
-/

namespace A145037.P4022568367802278236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145037.P4022568367802278236

namespace A145037

/-- `A000120(n)-∑[A089263(n)]` -/
def P4022568367802278236.Spec : Prop :=
  ∀ n, P4022568367802278236.a n = A145037 n

end A145037

/-! ## A145037.P14585334165313716502

`∑[A088705(n)-A089263(n)]`
-/

namespace A145037.P14585334165313716502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088705 n - A089263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145037.P14585334165313716502

namespace A145037

/-- `∑[A088705(n)-A089263(n)]` -/
def P14585334165313716502.Spec : Prop :=
  ∀ n, P14585334165313716502.a n = A145037 n

end A145037

/-! ## A145037.P1165370851604217986

`A054977(n)-(A037861(n)+1)`
-/

namespace A145037.P1165370851604217986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n - (A037861 n + 1)

end

end A145037.P1165370851604217986

namespace A145037

/-- `A054977(n)-(A037861(n)+1)` -/
def P1165370851604217986.Spec : Prop :=
  ∀ n, P1165370851604217986.a n = A145037 n

end A145037

/-! ## A145037.P6280129253172842285

`A230300(n+1)-A233272(n)`
-/

namespace A145037.P6280129253172842285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230300 (n + 1) - A233272 n

end

end A145037.P6280129253172842285

namespace A145037

/-- `A230300(n+1)-A233272(n)` -/
def P6280129253172842285.Spec : Prop :=
  ∀ n, P6280129253172842285.a n = A145037 n

end A145037

/-!
# A145038: Numbers to which Mersenne primes 2^p-1 can be congruent mod k! (for k > 1).

The programs for A145038, there is no canonical definition to state claims against.
-/

/-! ## A145038.P13920900719815219340

`A241686(A239592(n))`
-/

namespace A145038.P13920900719815219340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241686 (A239592 n).toNat

end

end A145038.P13920900719815219340

/-! ## A145038.P4376988139580641711

`or(A137926(A150750(n)), A278818(n))`
-/

namespace A145038.P4376988139580641711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A137926 (A150750 n).toNat) (A278818 n)

end

end A145038.P4376988139580641711

/-!
# A145040: Primes p such that 2^p-1 is prime and congruent to 31 mod 5!.

The programs for A145040, there is no canonical definition to state claims against.
-/

/-! ## A145040.P1865472614109924722

`A112634(n+2)`
-/

namespace A145040.P1865472614109924722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112634 (n + 2)

end

end A145040.P1865472614109924722

/-! ## A145040.P17222133240695809065

`filter[A000043(n+1), #%4]`
-/

namespace A145040.P17222133240695809065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 4 = 1) n)

end

end A145040.P17222133240695809065

/-! ## A145040.P13406673363592294420

`record[A112634(∑[2-and(3, n)])]`
-/

namespace A145040.P13406673363592294420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112634 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145040.P13406673363592294420

/-! ## A145040.P4675333684435483382

`record[A112634(∑[1-a(n-1)])]` with `a(0)=2`
-/

namespace A145040.P4675333684435483382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112634 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145040.P4675333684435483382

/-! ## A145040.P8188977100399646020

`A000043(A112649(n+2))`
-/

namespace A145040.P8188977100399646020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (A112649 (n + 2)).toNat

end

end A145040.P8188977100399646020

/-!
# A145041: Primes p (A000043) such that 2^p-1 is prime (A000668) and congruent to 31 mod 6!.

The programs for A145041, there is no canonical definition to state claims against.
-/

/-! ## A145041.P6537334527406177685

`A000043(lt[A126044(n+1), A126043(n+1)]+1)`
-/

namespace A145041.P6537334527406177685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A145041.P6537334527406177685

/-! ## A145041.P9269103376727729614

`p?[xor(2, A216519(n+1)+2)]`
-/

namespace A145041.P9269103376727729614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A216519 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A145041.P9269103376727729614

/-! ## A145041.P646166784681195175

`A216519(lt[A046358(n+1), A127302(3*n)])`
-/

namespace A145041.P646166784681195175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127302 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216519 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A145041.P646166784681195175

/-! ## A145041.P8291647210437058715

`filter[A017581(n), A332219(#)]`
-/

namespace A145041.P8291647210437058715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A332219 (f1 j).toNat = 1) n)

end

end A145041.P8291647210437058715

/-! ## A145041.P6862580845976262733

`filter[A040117(n+1), A332219(#)]`
-/

namespace A145041.P6862580845976262733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040117 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A332219 (f1 j).toNat = 1) n)

end

end A145041.P6862580845976262733

/-!
# A145042: Primes p (A000043) such that 2^p-1 is prime (A000668) and congruent to 127 mod 6!.

The programs for A145042, there is no canonical definition to state claims against.
-/

/-! ## A145042.P709460615751257633

`A174265(eq[7, A126052(n+1)])`
-/

namespace A145042.P709460615751257633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126052 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174265 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A145042.P709460615751257633

/-! ## A145042.P2472227728712191821

`A112633(lt[A329344(n+1), A329362(n)])`
-/

namespace A145042.P2472227728712191821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329362 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112633 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A145042.P2472227728712191821

/-! ## A145042.P12308387945689355636

`∩[A112633(n+1), A216518(A161508(n+1))]`
-/

namespace A145042.P12308387945689355636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112633 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216518 (A161508 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145042.P12308387945689355636

/-! ## A145042.P17786284754199847921

`∩[A000043(n+1), A068229(n+1)]`
-/

namespace A145042.P17786284754199847921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068229 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145042.P17786284754199847921

/-! ## A145042.P3517733733245638054

`∩[A068229(n+1), A174265(n+1)]`
-/

namespace A145042.P3517733733245638054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174265 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145042.P3517733733245638054

/-!
# A145043: Primes p for which s=2 is the least positive integer such that sp-t(sp) is a triangular number, where t(n) is the maximal triangular number not exceeding n.

The programs for A145043, there is no canonical definition to state claims against.
-/

/-! ## A145043.P1827601675166596614

`A000040(A351886(n+1)+A135382(3*(n+1)))`
-/

namespace A145043.P1827601675166596614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A351886 (n + 1) + A135382 (3 * (n + 1))).toNat

end

end A145043.P1827601675166596614

/-!
# A145044: Primes p (A000043) such that 2^p-1 is prime (A000668) and congruent to 271 mod 6!.

The programs for A145044, there is no canonical definition to state claims against.
-/

/-! ## A145044.P10407139143553425715

`A174265(eq[1, A126052(n+1)])`
-/

namespace A145044.P10407139143553425715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126052 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174265 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A145044.P10407139143553425715

/-! ## A145044.P3496516104387588554

`∩[A216518(n+1), A112634(n+2)]`
-/

namespace A145044.P3496516104387588554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112634 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A145044.P3496516104387588554

/-!
# A145045: Primes p (A000043) such that 2^p-1 is prime (A000668) and congruent to 607 mod 6!

The programs for A145045, there is no canonical definition to state claims against.
-/

/-! ## A145045.P6578171671971779737

`A112633(∑[A008846(n+1)%7])`
-/

namespace A145045.P6578171671971779737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008846 (n + 1)) 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112633 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A145045.P6578171671971779737

/-!
# A145046: a(n) = 2*A002330(n+1) * A002331(n+1).

The programs for A145046, there is no canonical definition to state claims against.
-/

/-! ## A145046.P16610129160844784078

`2*A002330(n+2)*A002331(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A145046.P16610129160844784078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002330 (n + 2) * A002331 (n + 2)

end

end A145046.P16610129160844784078

/-! ## A145046.P16301869452011820901

`4*A070151(1+n)`
-/

namespace A145046.P16301869452011820901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A070151 (1 + n)

end

end A145046.P16301869452011820901

/-! ## A145046.P14457943412419633167

`A079886(n+1)²-A002144(n+1)`
-/

namespace A145046.P14457943412419633167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079886 (n + 1) ^ 2 - A002144 (n + 1)

end

end A145046.P14457943412419633167

/-! ## A145046.P12850985187356901449

`A002144(n+1)-A079887(n+1)²`
-/

namespace A145046.P12850985187356901449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1) - A079887 (n + 1) ^ 2

end

end A145046.P12850985187356901449

/-! ## A145046.P5098641976971982202

`A002365(n+1)+A002366(n+1)-A070079(n+1)`
-/

namespace A145046.P5098641976971982202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002365 (n + 1) + (A002366 (n + 1) - A070079 (n + 1))

end

end A145046.P5098641976971982202

/-! ## A145046.P7973838445217200152

`2*A145019(1+n)`
-/

namespace A145046.P7973838445217200152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145019 (1 + n)

end

end A145046.P7973838445217200152

/-! ## A145046.P4231780519504823974

`A145019(n+1)+A145019(n+1)`
-/

namespace A145046.P4231780519504823974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145019 (n + 1) + A145019 (n + 1)

end

end A145046.P4231780519504823974

/-! ## A145046.P10687132118874707048

`(A079887(n+1)+A079886(n+1))*A002331(n+2)`
-/

namespace A145046.P10687132118874707048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079887 (n + 1) + A079886 (n + 1)) * A002331 (n + 2)

end

end A145046.P10687132118874707048

/-! ## A145046.P8129430003347477875

`A079886(n+1)*A079886(n+1)-A002313(n+2)`
-/

namespace A145046.P8129430003347477875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079886 (n + 1) * A079886 (n + 1) - A002313 (n + 2)

end

end A145046.P8129430003347477875

/-! ## A145046.P14668914842588778050

`A002313(n+2)-A079887(n+1)*A079887(n+1)`
-/

namespace A145046.P14668914842588778050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2) - A079887 (n + 1) * A079887 (n + 1)

end

end A145046.P14668914842588778050

/-! ## A145046.P2374161530001990506

`(A079886(n+1)-A079887(n+1))*A002330(n+2)`
-/

namespace A145046.P2374161530001990506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079886 (n + 1) - A079887 (n + 1)) * A002330 (n + 2)

end

end A145046.P2374161530001990506

/-! ## A145046.P16164250835813022351

`2/A070079(n+1)*A145010(n+1)`
-/

namespace A145046.P16164250835813022351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A070079 (n + 1) : ℚ) * (A145010 (n + 1) : ℚ)

end

end A145046.P16164250835813022351

/-! ## A145046.P9121101737236568197

`A008574(A070151(n+1))`
-/

namespace A145046.P9121101737236568197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A070151 (n + 1)).toNat

end

end A145046.P9121101737236568197

/-! ## A145046.P3981439819312312360

`A008586(A070151(1+n))`
-/

namespace A145046.P3981439819312312360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A070151 (1 + n)).toNat

end

end A145046.P3981439819312312360

/-! ## A145046.P12426675826818607987

`A004277(A145019(n+1))`
-/

namespace A145046.P12426675826818607987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A145019 (n + 1)).toNat

end

end A145046.P12426675826818607987

/-! ## A145046.P15770046149870349282

`filter[A139794(n+1), A011765(#)]`
-/

namespace A145046.P15770046149870349282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011765 (f1 j).toNat = 1) n)

end

end A145046.P15770046149870349282

/-! ## A145046.P18267826783338326856

`filter[A139794(n+1), A059841(#)]`
-/

namespace A145046.P18267826783338326856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A145046.P18267826783338326856

/-! ## A145046.P13021546535481292164

`filter[A139794(n+1), A108357(#)]`
-/

namespace A145046.P13021546535481292164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A108357 (f1 j).toNat = 1) n)

end

end A145046.P13021546535481292164

/-! ## A145046.P11804534019783488414

`filter[A139794(n+1), A121262(#)]`
-/

namespace A145046.P11804534019783488414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A145046.P11804534019783488414

/-! ## A145046.P15851889668928132063

`filter[A139794(n+1), A135528(#)]`
-/

namespace A145046.P15851889668928132063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A145046.P15851889668928132063

/-!
# A145051: Numerator of the first convergent to sqrt(n) using the recursion x = (n/x + x)/2.

The programs for A145051, the canonical program `A145051.P9897658964892846846` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145051 has offset 1).

The definition of A145051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145051.P9897658964892846846

`ogf((1+3x-x^3)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145051

/-- `ogf((1+3x-x^3)/(1-2x^2+x^4))` -/
def P9897658964892846846.Spec : Prop :=
  ∀ n, P9897658964892846846.a n = A145051 (n + 1)

theorem P9897658964892846846.correct : P9897658964892846846.Spec := by
  intro n
  simp only [A145051, Nat.add_sub_cancel]

end A145051

/-! ## A145051.P11525397846358766616

`(n+2)*(3-(-1)^n)/4`
-/

namespace A145051.P11525397846358766616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * (3 - (-1) ^ n) : ℚ) / 4

end

end A145051.P11525397846358766616

namespace A145051

/-- `(n+2)*(3-(-1)^n)/4` -/
def P11525397846358766616.Spec : Prop :=
  ∀ n, P11525397846358766616.a n = (A145051 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11525397846358766616.correct : P11525397846358766616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145051, Nat.add_sub_cancel, A145051.P11525397846358766616.a, A145051.P9897658964892846846.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145051

/-! ## A145051.P10522846002992760291

`lcm(2, 2+n)/2`
-/

namespace A145051.P10522846002992760291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (2 + n) : ℚ) / 2

end

end A145051.P10522846002992760291

namespace A145051

/-- `lcm(2, 2+n)/2` -/
def P10522846002992760291.Spec : Prop :=
  ∀ n, P10522846002992760291.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P4267451051887107151

`(2+n)/gcd(2, n)`
-/

namespace A145051.P4267451051887107151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A145051.P4267451051887107151

namespace A145051

/-- `(2+n)/gcd(2, n)` -/
def P4267451051887107151.Spec : Prop :=
  ∀ n, P4267451051887107151.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P3304239322409766695

`gcd(∑[1+n], n+2)`
-/

namespace A145051.P3304239322409766695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (n + 2)

end

end A145051.P3304239322409766695

namespace A145051

/-- `gcd(∑[1+n], n+2)` -/
def P3304239322409766695.Spec : Prop :=
  ∀ n, (P3304239322409766695.a n : ℤ) = A145051 (n + 1)

end A145051

/-! ## A145051.P16633288988455918723

`(2+n)/(2-n%2)`
-/

namespace A145051.P16633288988455918723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + n : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ)

end

end A145051.P16633288988455918723

namespace A145051

/-- `(2+n)/(2-n%2)` -/
def P16633288988455918723.Spec : Prop :=
  ∀ n, P16633288988455918723.a n = (A145051 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16633288988455918723.correct : P16633288988455918723.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145051] [A145051.P16633288988455918723.a, A145051.P9897658964892846846.a] []

end A145051

/-! ## A145051.P11106325112147605044

`(n+2)/(2-and(1, n))`
-/

namespace A145051.P11106325112147605044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)

end

end A145051.P11106325112147605044

namespace A145051

/-- `(n+2)/(2-and(1, n))` -/
def P11106325112147605044.Spec : Prop :=
  ∀ n, P11106325112147605044.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P8606590206165837023

`abs((n+2)/or(n, -2))`
-/

namespace A145051.P8606590206165837023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(n + 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ)|

end

end A145051.P8606590206165837023

namespace A145051

/-- `abs((n+2)/or(n, -2))` -/
def P8606590206165837023.Spec : Prop :=
  ∀ n, P8606590206165837023.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P102110944158756414

`-((n+2)/or(n, -2))`
-/

namespace A145051.P102110944158756414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n + 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))

end

end A145051.P102110944158756414

namespace A145051

/-- `-((n+2)/or(n, -2))` -/
def P102110944158756414.Spec : Prop :=
  ∀ n, P102110944158756414.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P17170361573076922347

`∑[n+2]%(n+2)+1`
-/

namespace A145051.P17170361573076922347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2) + 1

end

end A145051.P17170361573076922347

namespace A145051

/-- `∑[n+2]%(n+2)+1` -/
def P17170361573076922347.Spec : Prop :=
  ∀ n, (P17170361573076922347.a n : ℤ) = A145051 (n + 1)

end A145051

/-! ## A145051.P5964795151844371834

`∑[n+1]/a(n-1)` with `a(0)=1`
-/

namespace A145051.P5964795151844371834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / a (n - 1)

end

end A145051.P5964795151844371834

namespace A145051

/-- `∑[n+1]/a(n-1)` -/
def P5964795151844371834.Spec : Prop :=
  ∀ n, P5964795151844371834.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P7212874844535038563

`(n+2)/((n+1)%2+1)`
-/

namespace A145051.P7212874844535038563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (((n + 1) % 2 + 1 : ℕ) : ℚ)

end

end A145051.P7212874844535038563

namespace A145051

/-- `(n+2)/((n+1)%2+1)` -/
def P7212874844535038563.Spec : Prop :=
  ∀ n, P7212874844535038563.a n = (A145051 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7212874844535038563.correct : P7212874844535038563.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145051] [A145051.P7212874844535038563.a, A145051.P9897658964892846846.a] []

end A145051

/-! ## A145051.P5823000576753844735

`(n+2)/(and(1, n+1)+1)`
-/

namespace A145051.P5823000576753844735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Nat.land 1 (n + 1) + 1 : ℚ)

end

end A145051.P5823000576753844735

namespace A145051

/-- `(n+2)/(and(1, n+1)+1)` -/
def P5823000576753844735.Spec : Prop :=
  ∀ n, P5823000576753844735.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P15030202675688289456

`(n+2)/(or(1, n)-(n-1))`
-/

namespace A145051.P15030202675688289456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1) : ℚ)

end

end A145051.P15030202675688289456

namespace A145051

/-- `(n+2)/(or(1, n)-(n-1))` -/
def P15030202675688289456.Spec : Prop :=
  ∀ n, P15030202675688289456.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P10872082190818620083

`(n+2)²%record[or(2, n+1)]`
-/

namespace A145051.P10872082190818620083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 % f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145051.P10872082190818620083

namespace A145051

/-- `(n+2)²%record[or(2, n+1)]` -/
def P10872082190818620083.Spec : Prop :=
  ∀ n, (P10872082190818620083.a n : ℤ) = A145051 (n + 1)

end A145051

/-! ## A145051.P7636863354434051532

`(2/n+1)*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A145051.P7636863354434051532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (2 / (n : ℚ) + 1) * a (n - 2)

end

end A145051.P7636863354434051532

namespace A145051

/-- `(2/n+1)*a(n-2)` -/
def P7636863354434051532.Spec : Prop :=
  ∀ n, P7636863354434051532.a n = (A145051 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7636863354434051532.correct : P7636863354434051532.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145051, Nat.add_sub_cancel, A145051.P7636863354434051532.a, A145051.P9897658964892846846.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145051

/-! ## A145051.P18322560398536588671

`floor(∑[n]/a(n-3))` with `a(0)=1, a(1)=3, a(2)=2, a(3)=5`
-/

namespace A145051.P18322560398536588671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 2, 5] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 3) : ℚ)⌋

end

end A145051.P18322560398536588671

namespace A145051

/-- `floor(∑[n]/a(n-3))` -/
def P18322560398536588671.Spec : Prop :=
  ∀ n, P18322560398536588671.a n = A145051 (n + 1)

end A145051

/-! ## A145051.P3741210039011155083

`(n+2)*2^-and(1, n+1)`
-/

namespace A145051.P3741210039011155083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * (2 : ℚ) ^ (-(Nat.land 1 (n + 1) : ℤ) : ℤ)

end

end A145051.P3741210039011155083

namespace A145051

/-- `(n+2)*2^-and(1, n+1)` -/
def P3741210039011155083.Spec : Prop :=
  ∀ n, P3741210039011155083.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P1635821273465067426

`(n+2)/∏[1/a(n-1)]` with `a(0)=2`
-/

namespace A145051.P1635821273465067426
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f1 =>
  1 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A145051.P1635821273465067426

namespace A145051

/-- `(n+2)/∏[1/a(n-1)]` -/
def P1635821273465067426.Spec : Prop :=
  ∀ n, P1635821273465067426.a n = (A145051 (n + 1) : ℚ)

end A145051

/-! ## A145051.P7239377382268798093

`a(n-2)-(3-n²)%4` with `a(0)=1, a(1)=3`
-/

namespace A145051.P7239377382268798093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) - Int.tmod (3 - (n ^ 2 : ℤ)) 4

end

end A145051.P7239377382268798093

namespace A145051

/-- `a(n-2)-(3-n²)%4` -/
def P7239377382268798093.Spec : Prop :=
  ∀ n, P7239377382268798093.a n = A145051 (n + 1)

end A145051

/-!
# A145052: One-third of the number of n X n nonnegative integer arrays with every 3 X 3 subblock summing to 1.

The programs for A145052, the canonical program `A145052.P7508577205988973082` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145052 has offset 3).

The definition of A145052 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 624 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145052.P4569970969275094683

`ogf((3+4x+4x^2-5x^3)/(1-x-3x^3+3x^4))`
-/

namespace A145052.P4569970969275094683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, 4, -5] [1, -1, 0, -3, 3] n

end

end A145052.P4569970969275094683

namespace A145052

/-- `ogf((3+4x+4x^2-5x^3)/(1-x-3x^3+3x^4))` -/
def P4569970969275094683.Spec : Prop :=
  ∀ n, P4569970969275094683.a n = A145052 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P4569970969275094683.correct : P4569970969275094683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145052, Nat.add_sub_cancel, A145052.P4569970969275094683.a, A145052.P7508577205988973082.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145052

/-! ## A145052.P17595316106893488991

`6*(3^floor((n+3)/3)/3-1)+3+4*(n+3)%3*3^floor((n+3)/3)/3`
-/

namespace A145052.P17595316106893488991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 * ((3 : ℚ) ^ (⌊(n + 3 : ℚ) / 3⌋ : ℤ) / 3 - 1) + 3 + ((4 * ((n + 3) % 3) : ℕ) : ℚ) * (3 : ℚ) ^ (⌊(n + 3 : ℚ) / 3⌋ : ℤ) / 3

end

end A145052.P17595316106893488991

namespace A145052

/-- `6*(3^floor((n+3)/3)/3-1)+3+4*(n+3)%3*3^floor((n+3)/3)/3` -/
def P17595316106893488991.Spec : Prop :=
  ∀ n, P17595316106893488991.a n = (A145052 (n + 3) : ℚ)

end A145052

/-! ## A145052.P7508577205988973082

`3*(a(n-3)+2)` with `a(0)=3, a(1)=7, a(2)=11`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145052

/-- `3*(a(n-3)+2)` -/
def P7508577205988973082.Spec : Prop :=
  ∀ n, (P7508577205988973082.a n : ℤ) = A145052 (n + 3)

theorem P7508577205988973082.correct : P7508577205988973082.Spec := by
  intro n
  simp only [A145052, Nat.add_sub_cancel]

end A145052

/-! ## A145052.P12398248886560779759

`∑[3*a(n-3)]` with `a(0)=3, a(1)=4, a(2)=4, a(3)=4`
-/

namespace A145052.P12398248886560779759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 4, 4, 4] fun n f1 =>
  3 * f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145052.P12398248886560779759

namespace A145052

/-- `∑[3*a(n-3)]` -/
def P12398248886560779759.Spec : Prop :=
  ∀ n, (P12398248886560779759.a n : ℤ) = A145052 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P12398248886560779759.correct : P12398248886560779759.Spec := by
  sequence_tactic Tactics.keepers_merged [A145052] [A145052.P12398248886560779759.f1, A145052.P12398248886560779759.a, A145052.P7508577205988973082.a] []

end A145052

/-! ## A145052.P16165880451085293219

`4*∑[3^floor(n*γ²)]-1`
-/

namespace A145052.P16165880451085293219
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (⌊(n : ℝ) * Real.eulerMascheroniConstant ^ 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A145052.P16165880451085293219

namespace A145052

/-- `4*∑[3^floor(n*γ²)]-1` -/
def P16165880451085293219.Spec : Prop :=
  ∀ n, P16165880451085293219.a n = (A145052 (n + 3) : ℚ)

end A145052

/-!
# A145057: First differences of A031443.

The programs for A145057, there is no canonical definition to state claims against.
-/

/-! ## A145057.P7356660930226073171

`∑[A145058(1+n)]`
-/

namespace A145057.P7356660930226073171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145058 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145057.P7356660930226073171

/-! ## A145057.P11468017638089212447

`A145058(n+1)+a(n-1)` with `a(0)=2`
-/

namespace A145057.P11468017638089212447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A145058 (n + 1) + a (n - 1)

end

end A145057.P11468017638089212447

/-! ## A145057.P9863345076126523229

`A031443(n+2)-(A145058(n+2)+A031443(n+1))`
-/

namespace A145057.P9863345076126523229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031443 (n + 2) - (A145058 (n + 2) + A031443 (n + 1))

end

end A145057.P9863345076126523229

/-! ## A145057.P11368741204993572344

`A031443(n+1)-comp[A044951(n+1)]`
-/

namespace A145057.P11368741204993572344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044951 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031443 (n + 1) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A145057.P11368741204993572344

/-! ## A145057.P12808188551595032126

`Δ[eq[A000120(n), A080791(n)]]`
-/

namespace A145057.P12808188551595032126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145057.P12808188551595032126

/-! ## A145057.P3274424687463461606

`Δ[eq[n, A080791(n)+A011371(n)]]`
-/

namespace A145057.P3274424687463461606
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 n + A011371 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145057.P3274424687463461606

/-! ## A145057.P13307390120407910324

`Δ[eq[A000120(n)+1, A008687(n+1)]]`
-/

namespace A145057.P13307390120407910324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145057.P13307390120407910324

/-! ## A145057.P7117208515912277976

`Δ[eq[A119476(n+1), A119477(n+1)]]`
-/

namespace A145057.P7117208515912277976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119476 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119477 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145057.P7117208515912277976

/-! ## A145057.P14715824707627888921

`Δ[record[A078898(A031448(n+1)+1)]]`
-/

namespace A145057.P14715824707627888921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A031448 (n + 1) + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145057.P14715824707627888921

/-! ## A145057.P9011859698493797389

`Δ[eq[A000120(n), A023416(2*n+1)]]`
-/

namespace A145057.P9011859698493797389
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A145057.P9011859698493797389

/-!
# A145058: Second differences of A031443.

The programs for A145058, there is no canonical definition to state claims against.
-/

/-! ## A145058.P7473111112748960117

`Δ[A145057(A028310(n))%(n+1)²]`
-/

namespace A145058.P7473111112748960117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A145057 (A028310 n).toNat) ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145058.P7473111112748960117

/-! ## A145058.P9164715005825609164

`A000038(n)+Δ[A145057(A028310(n))]`
-/

namespace A145058.P9164715005825609164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145057 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (f1 (n + 1) - f1 n)

end

end A145058.P9164715005825609164

/-! ## A145058.P13946389451520615355

`A145057(n+1)+A000038(n)-A145057(A028310(n))`
-/

namespace A145058.P13946389451520615355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145057 (n + 1) + (A000038 n - A145057 (A028310 n).toNat)

end

end A145058.P13946389451520615355

/-! ## A145058.P2542013989240874122

`A145057(n+1)-A057427(n)*A145057(A028310(n))`
-/

namespace A145058.P2542013989240874122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145057 (n + 1) - A057427 n * A145057 (A028310 n).toNat

end

end A145058.P2542013989240874122

/-! ## A145058.P10583079336386163298

`Δ[A158388(n)+A145057(A028310(n))]`
-/

namespace A145058.P10583079336386163298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n + A145057 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145058.P10583079336386163298

/-! ## A145058.P5746719823024427960

`Δ[A057427(n)*A145057(A028310(n))]`
-/

namespace A145058.P5746719823024427960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A145057 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145058.P5746719823024427960

/-! ## A145058.P7476888354433963531

`Δ[A145057(A233583(n+1))%A001844(n)]`
-/

namespace A145058.P7476888354433963531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A145057 (A233583 (n + 1)).toNat) (A001844 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145058.P7476888354433963531

/-!
# A145059: Sum of successive values in A031443.

The programs for A145059, there is no canonical definition to state claims against.
-/

/-! ## A145059.P1587495704764870499

`abs(Δ[(-1)^n*A031443(n+1)])`
-/

namespace A145059.P1587495704764870499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A031443 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A145059.P1587495704764870499

/-! ## A145059.P59787661702783353

`A031443(n+1)+A031443(2+n)`
-/

namespace A145059.P59787661702783353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031443 (n + 1) + A031443 (2 + n)

end

end A145059.P59787661702783353

/-! ## A145059.P12534100395516261355

`∑[A145057(n+2)+A145057(n+1)]+2`
-/

namespace A145059.P12534100395516261355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145057 (n + 2) + A145057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A145059.P12534100395516261355

/-! ## A145059.P12985660171072184300

`A066879(2*n+1)+Δ[A337238(n+1)/4]`
-/

namespace A145059.P12985660171072184300
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337238 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066879 (2 * n + 1) : ℚ) + (f1 (n + 1) - f1 n)

end

end A145059.P12985660171072184300

/-! ## A145059.P2923709827444330588

`A066879(2*n+1)+Δ[A066879(Δ[n²])/2]`
-/

namespace A145059.P2923709827444330588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066879 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066879 (2 * n + 1) : ℚ) + (f1 (n + 1) - f1 n)

end

end A145059.P2923709827444330588

/-!
# A145060: Cumulative sums of A031443.

The programs for A145060, the canonical program `A145060.P12938100916782725597` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145060 has offset 1).

The definition of A145060 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145060.P12938100916782725597

`2+∑[A031443(n+2)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A145060

/-- `2+∑[A031443(n+2)]` -/
def P12938100916782725597.Spec : Prop :=
  ∀ n, P12938100916782725597.a n = A145060 (n + 1)

theorem P12938100916782725597.correct : P12938100916782725597.Spec := by
  intro n
  simp only [A145060, Nat.add_sub_cancel]

end A145060

/-! ## A145060.P320892461830994367

`∑[∑[A145057(n+2)]+2]+2`
-/

namespace A145060.P320892461830994367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145057 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A145060.P320892461830994367

namespace A145060

/-- `∑[∑[A145057(n+2)]+2]+2` -/
def P320892461830994367.Spec : Prop :=
  ∀ n, P320892461830994367.a n = A145060 (n + 1)

end A145060

/-! ## A145060.P6960049612813696938

`∑[A378000(∑[A182230(n)])]`
-/

namespace A145060.P6960049612813696938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182230 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378000 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145060.P6960049612813696938

namespace A145060

/-- `∑[A378000(∑[A182230(n)])]` -/
def P6960049612813696938.Spec : Prop :=
  ∀ n, P6960049612813696938.a n = A145060 (n + 1)

end A145060

/-! ## A145060.P11246397684698762677

`∑[A378000(∑[A307294(n+2)])]`
-/

namespace A145060.P11246397684698762677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307294 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378000 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145060.P11246397684698762677

namespace A145060

/-- `∑[A378000(∑[A307294(n+2)])]` -/
def P11246397684698762677.Spec : Prop :=
  ∀ n, P11246397684698762677.a n = A145060 (n + 1)

end A145060

/-!
# A145061: Number of pairs of odd numbers that separate two consecutive twin prime pairs.

The programs for A145061, the canonical program `A145061.P9301229147611085` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145061 has offset 1).

The definition of A145061 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001359, A006512, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145061.P9301229147611085

`(A001359(n+2)-A006512(n+1))/2`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A145061

/-- `(A001359(n+2)-A006512(n+1))/2` -/
def P9301229147611085.Spec : Prop :=
  ∀ n, P9301229147611085.a n = (A145061 (n + 1) : ℚ)

end A145061

/-! ## A145061.P5868413387620412881

`(A001359(n+2)-(A001359(n+1)+2))/2`
-/

namespace A145061.P5868413387620412881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001359 (n + 2) - (A001359 (n + 1) + 2) : ℚ) / 2

end

end A145061.P5868413387620412881

namespace A145061

/-- `(A001359(n+2)-(A001359(n+1)+2))/2` -/
def P5868413387620412881.Spec : Prop :=
  ∀ n, P5868413387620412881.a n = (A145061 (n + 1) : ℚ)

end A145061

/-! ## A145061.P8106337920521718927

`A167132(1+n)/2`
-/

namespace A145061.P8106337920521718927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167132 (1 + n) : ℚ) / 2

end

end A145061.P8106337920521718927

namespace A145061

/-- `A167132(1+n)/2` -/
def P8106337920521718927.Spec : Prop :=
  ∀ n, P8106337920521718927.a n = (A145061 (n + 1) : ℚ)

end A145061

/-! ## A145061.P5775176470825560270

`ceil(A204099(n+1)/2)`
-/

namespace A145061.P5775176470825560270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A204099 (n + 1) : ℚ) / 2⌉

end

end A145061.P5775176470825560270

namespace A145061

/-- `ceil(A204099(n+1)/2)` -/
def P5775176470825560270.Spec : Prop :=
  ∀ n, P5775176470825560270.a n = A145061 (n + 1)

end A145061

/-! ## A145061.P3665914800738933214

`Δ[A040040(n+1)]-1`
-/

namespace A145061.P3665914800738933214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A145061.P3665914800738933214

namespace A145061

/-- `Δ[A040040(n+1)]-1` -/
def P3665914800738933214.Spec : Prop :=
  ∀ n, P3665914800738933214.a n = A145061 (n + 1)

end A145061

/-! ## A145061.P11734853463985035659

`Δ[A243811(n+1)]-1`
-/

namespace A145061.P11734853463985035659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A145061.P11734853463985035659

namespace A145061

/-- `Δ[A243811(n+1)]-1` -/
def P11734853463985035659.Spec : Prop :=
  ∀ n, P11734853463985035659.a n = A145061 (n + 1)

end A145061

/-! ## A145061.P3234641110449789531

`Δ[A168497(n+2)]-1`
-/

namespace A145061.P3234641110449789531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168497 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A145061.P3234641110449789531

namespace A145061

/-- `Δ[A168497(n+2)]-1` -/
def P3234641110449789531.Spec : Prop :=
  ∀ n, P3234641110449789531.a n = A145061 (n + 1)

end A145061

/-! ## A145061.P10529587852413527983

`Δ[A163059(n+1)]-3`
-/

namespace A145061.P10529587852413527983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 3

end

end A145061.P10529587852413527983

namespace A145061

/-- `Δ[A163059(n+1)]-3` -/
def P10529587852413527983.Spec : Prop :=
  ∀ n, P10529587852413527983.a n = A145061 (n + 1)

end A145061

/-! ## A145061.P2821155306077526987

`A053319(n+1)/2-1`
-/

namespace A145061.P2821155306077526987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053319 (n + 1) : ℚ) / 2 - 1

end

end A145061.P2821155306077526987

namespace A145061

/-- `A053319(n+1)/2-1` -/
def P2821155306077526987.Spec : Prop :=
  ∀ n, P2821155306077526987.a n = (A145061 (n + 1) : ℚ)

end A145061

/-! ## A145061.P1797877416370684989

`Δ[record[A049563(n+2)]]-1`
-/

namespace A145061.P1797877416370684989
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049563 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A145061.P1797877416370684989

namespace A145061

/-- `Δ[record[A049563(n+2)]]-1` -/
def P1797877416370684989.Spec : Prop :=
  ∀ n, P1797877416370684989.a n = A145061 (n + 1)

end A145061

/-!
# A145062: Generalized Bessel numbers.

The programs for A145062, there is no canonical definition to state claims against.
-/

/-! ## A145062.P2652950990293454100

`∑[A003056(A020010(n))]`
-/

namespace A145062.P2652950990293454100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A020010 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145062.P2652950990293454100

/-! ## A145062.P11364254851354029274

`ceil(A193098(n+1)/A014623(n))`
-/

namespace A145062.P11364254851354029274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A193098 (n + 1) : ℚ) / (A014623 n : ℚ)⌉

end

end A145062.P11364254851354029274

/-! ## A145062.P8387799748317019870

`A001462(A322197(n)-A000045(n))`
-/

namespace A145062.P8387799748317019870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A322197 n - A000045 n).toNat

end

end A145062.P8387799748317019870

/-! ## A145062.P5563318812588926555

`A300323(n)-A151755(A203847(n+1))`
-/

namespace A145062.P5563318812588926555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300323 n - A151755 (A203847 (n + 1)).toNat

end

end A145062.P5563318812588926555

/-! ## A145062.P2757089417784054029

`A243283(A115276(n)+n)-A049759(A270814(2*(n+1)))`
-/

namespace A145062.P2757089417784054029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A115276 n + (n : ℤ)).toNat - A049759 (A270814 (2 * (n + 1))).toNat

end

end A145062.P2757089417784054029

/-!
# A145063: Hankel transform of A145062.

The programs for A145063, the canonical program `A145063.P2185707954417638050` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145063 has offset 0).

The definition of A145063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145063.P2185707954417638050

`ogf((1-x-2x^3-x^5)/(1+3x^2+3x^4+x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145063

/-- `ogf((1-x-2x^3-x^5)/(1+3x^2+3x^4+x^6))` -/
def P2185707954417638050.Spec : Prop :=
  ∀ n, P2185707954417638050.a n = A145063 n

theorem P2185707954417638050.correct : P2185707954417638050.Spec := by
  intro n
  simp only [A145063]

end A145063

/-! ## A145063.P13844805031056104850

`∑[(-1)^a(n-1)-a(n-2)]-a(n-2)` with `a(0)=1, a(1)=-1`
-/

namespace A145063.P13844805031056104850
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  (-1 : ℝ) ^ (f1 (n - 1)) - f1 (n - 2)

def a : ℕ → ℝ := SequenceMachineLib.rec [1, -1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 2)

end

end A145063.P13844805031056104850

namespace A145063

/-- `∑[(-1)^a(n-1)-a(n-2)]-a(n-2)` -/
def P13844805031056104850.Spec : Prop :=
  ∀ n, P13844805031056104850.a n = (A145063 n : ℝ)

end A145063

/-! ## A145063.P2706580869484655526

`A000217(A158416(n))*A087960(n)`
-/

namespace A145063.P2706580869484655526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A158416 n).toNat * A087960 n

end

end A145063.P2706580869484655526

namespace A145063

/-- `A000217(A158416(n))*A087960(n)` -/
def P2706580869484655526.Spec : Prop :=
  ∀ n, P2706580869484655526.a n = A145063 n

end A145063

/-! ## A145063.P12247543923868809551

`Δ[A133872(n)-A083392(A110654(n))]`
-/

namespace A145063.P12247543923868809551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n - A083392 (A110654 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145063.P12247543923868809551

namespace A145063

/-- `Δ[A133872(n)-A083392(A110654(n))]` -/
def P12247543923868809551.Spec : Prop :=
  ∀ n, P12247543923868809551.a n = A145063 n

end A145063

/-! ## A145063.P4561116458729946767

`A056594(n+1)+A001972(n)*A056594(n)`
-/

namespace A145063.P4561116458729946767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n + 1) + A001972 n * A056594 n

end

end A145063.P4561116458729946767

namespace A145063

/-- `A056594(n+1)+A001972(n)*A056594(n)` -/
def P4561116458729946767.Spec : Prop :=
  ∀ n, P4561116458729946767.a n = A145063 n

end A145063

/-! ## A145063.P15288672957677861912

`A204155(A101881(n))`
-/

namespace A145063.P15288672957677861912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204155 (A101881 n).toNat

end

end A145063.P15288672957677861912

namespace A145063

/-- `A204155(A101881(n))` -/
def P15288672957677861912.Spec : Prop :=
  ∀ n, P15288672957677861912.a n = A145063 n

end A145063

/-! ## A145063.P5997294271977353143

`A129818(Δ[A208971(n+1)])`
-/

namespace A145063.P5997294271977353143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129818 (f1 (n + 1) - f1 n).toNat

end

end A145063.P5997294271977353143

namespace A145063

/-- `A129818(Δ[A208971(n+1)])` -/
def P5997294271977353143.Spec : Prop :=
  ∀ n, P5997294271977353143.a n = A145063 n

end A145063

/-! ## A145063.P7611221654249540380

`A115139(A008619(n)²+2+n)`
-/

namespace A145063.P7611221654249540380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115139 (A008619 n ^ 2 + 2 + (n : ℤ)).toNat

end

end A145063.P7611221654249540380

namespace A145063

/-- `A115139(A008619(n)²+2+n)` -/
def P7611221654249540380.Spec : Prop :=
  ∀ n, P7611221654249540380.a n = A145063 n

end A145063

/-! ## A145063.P2511990360891736473

`A080417(A117142(n+2))`
-/

namespace A145063.P2511990360891736473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080417 (A117142 (n + 2)).toNat

end

end A145063.P2511990360891736473

namespace A145063

/-- `A080417(A117142(n+2))` -/
def P2511990360891736473.Spec : Prop :=
  ∀ n, P2511990360891736473.a n = A145063 n

end A145063

/-! ## A145063.P18054690499697557552

`A108299(A106833(n+1)+A000217(n))`
-/

namespace A145063.P18054690499697557552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108299 (A106833 (n + 1) + A000217 n).toNat

end

end A145063.P18054690499697557552

namespace A145063

/-- `A108299(A106833(n+1)+A000217(n))` -/
def P18054690499697557552.Spec : Prop :=
  ∀ n, P18054690499697557552.a n = A145063 n

end A145063

/-! ## A145063.P2007684694832356019

`A053119(A211377(∑[n+2]))`
-/

namespace A145063.P2007684694832356019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053119 (A211377 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A145063.P2007684694832356019

namespace A145063

/-- `A053119(A211377(∑[n+2]))` -/
def P2007684694832356019.Spec : Prop :=
  ∀ n, P2007684694832356019.a n = A145063 n

end A145063

/-!
# A145064: Reduced numerators of the first convergent to the cube root of n using the recursion x = (2*x+n/x^2)/3.

The programs for A145064, the canonical program `A145064.P11699698611124088871` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145064 has offset 0).

The definition of A145064 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145064.P5877880160215734177

`ogf((2+x+4x^2+x^3-x^5)/(1-2x^3+x^6))`
-/

namespace A145064.P5877880160215734177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 4, 1, 0, -1] [1, 0, 0, -2, 0, 0, 1] n

end

end A145064.P5877880160215734177

namespace A145064

/-- `ogf((2+x+4x^2+x^3-x^5)/(1-2x^3+x^6))` -/
def P5877880160215734177.Spec : Prop :=
  ∀ n, P5877880160215734177.a n = A145064 n

/-- Found by the tactic `generating_function`. -/
theorem P5877880160215734177.correct : P5877880160215734177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145064, Nat.add_sub_cancel, A145064.P5877880160215734177.a, A145064.P11699698611124088871.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145064

/-! ## A145064.P11699698611124088871

`2*a(n-3)-a(n-6)` with `a(0)=2, a(1)=1, a(2)=4, a(3)=5, a(4)=2, a(5)=7`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145064

/-- `2*a(n-3)-a(n-6)` -/
def P11699698611124088871.Spec : Prop :=
  ∀ n, P11699698611124088871.a n = A145064 n

theorem P11699698611124088871.correct : P11699698611124088871.Spec := by
  intro n
  simp only [A145064]

end A145064

/-! ## A145064.P18258592906329814865

`lcm(3, 2+n)/3`
-/

namespace A145064.P18258592906329814865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 (2 + n) : ℚ) / 3

end

end A145064.P18258592906329814865

namespace A145064

/-- `lcm(3, 2+n)/3` -/
def P18258592906329814865.Spec : Prop :=
  ∀ n, P18258592906329814865.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P5470328914033257469

`gcd(2+n, ∑[∑[n]])`
-/

namespace A145064.P5470328914033257469
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 + n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145064.P5470328914033257469

namespace A145064

/-- `gcd(2+n, ∑[∑[n]])` -/
def P5470328914033257469.Spec : Prop :=
  ∀ n, (P5470328914033257469.a n : ℤ) = A145064 n

end A145064

/-! ## A145064.P7614853484219297329

`(2+n)/gcd(n+2, 3)`
-/

namespace A145064.P7614853484219297329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + n : ℚ) / (Nat.gcd (n + 2) 3 : ℚ)

end

end A145064.P7614853484219297329

namespace A145064

/-- `(2+n)/gcd(n+2, 3)` -/
def P7614853484219297329.Spec : Prop :=
  ∀ n, P7614853484219297329.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P16343058490736993219

`(n+2)/3^(∑[n]%3)`
-/

namespace A145064.P16343058490736993219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (3 ^ ((∑ j ∈ Finset.range (n + 1), f1 j) % 3) : ℚ)

end

end A145064.P16343058490736993219

namespace A145064

/-- `(n+2)/3^(∑[n]%3)` -/
def P16343058490736993219.Spec : Prop :=
  ∀ n, P16343058490736993219.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P13939136957454166684

`(n+2)/or(1, (n+1)%3)`
-/

namespace A145064.P13939136957454166684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Nat.lor 1 ((n + 1) % 3) : ℚ)

end

end A145064.P13939136957454166684

namespace A145064

/-- `(n+2)/or(1, (n+1)%3)` -/
def P13939136957454166684.Spec : Prop :=
  ∀ n, P13939136957454166684.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P9808994235548304654

`(n+2)/sqrt(dr((n+2)^6))`
-/

namespace A145064.P9808994235548304654
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℝ) / Real.sqrt (SequenceMachineLib.digitalRoot ((n + 2) ^ 6 : ℤ) : ℝ)

end

end A145064.P9808994235548304654

namespace A145064

/-- `(n+2)/sqrt(dr((n+2)^6))` -/
def P9808994235548304654.Spec : Prop :=
  ∀ n, P9808994235548304654.a n = (A145064 n : ℝ)

end A145064

/-! ## A145064.P9414031989679556961

`∑[∑[n]+1]%(n+2)+1`
-/

namespace A145064.P9414031989679556961
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2) + 1

end

end A145064.P9414031989679556961

namespace A145064

/-- `∑[∑[n]+1]%(n+2)+1` -/
def P9414031989679556961.Spec : Prop :=
  ∀ n, (P9414031989679556961.a n : ℤ) = A145064 n

end A145064

/-! ## A145064.P1686413073586737038

`(n+2)/floor(cosh((2*n)%3))`
-/

namespace A145064.P1686413073586737038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (⌊Real.cosh ((2 * n % 3 : ℕ) : ℝ)⌋ : ℚ)

end

end A145064.P1686413073586737038

namespace A145064

/-- `(n+2)/floor(cosh((2*n)%3))` -/
def P1686413073586737038.Spec : Prop :=
  ∀ n, P1686413073586737038.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P2556044918439147045

`(n+2)/(2*n+1)²%6`
-/

namespace A145064.P2556044918439147045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (((2 * n + 1) ^ 2 % 6 : ℕ) : ℚ)

end

end A145064.P2556044918439147045

namespace A145064

/-- `(n+2)/(2*n+1)²%6` -/
def P2556044918439147045.Spec : Prop :=
  ∀ n, P2556044918439147045.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P16445443366377871879

`(n+2)/and(3, (2*n+1)%6)`
-/

namespace A145064.P16445443366377871879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Nat.land 3 ((2 * n + 1) % 6) : ℚ)

end

end A145064.P16445443366377871879

namespace A145064

/-- `(n+2)/and(3, (2*n+1)%6)` -/
def P16445443366377871879.Spec : Prop :=
  ∀ n, P16445443366377871879.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P11214618486626359481

`(n+2)/(n-1)*a(n-3)` with `a(0)=2, a(1)=1, a(2)=4`
-/

namespace A145064.P11214618486626359481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 4] fun n a =>
  (n + 2 : ℚ) / ((n : ℤ) - 1 : ℚ) * a (n - 3)

end

end A145064.P11214618486626359481

namespace A145064

/-- `(n+2)/(n-1)*a(n-3)` -/
def P11214618486626359481.Spec : Prop :=
  ∀ n, P11214618486626359481.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P5784856204883769153

`A194767(n)/(n+1)`
-/

namespace A145064.P5784856204883769153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A194767 n : ℚ) / (n + 1 : ℚ)

end

end A145064.P5784856204883769153

namespace A145064

/-- `A194767(n)/(n+1)` -/
def P5784856204883769153.Spec : Prop :=
  ∀ n, P5784856204883769153.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P11176460025542277307

`(n+2)/and(3, A020639(10*n+5))`
-/

namespace A145064.P11176460025542277307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Int.land 3 (A020639 (10 * n + 5)) : ℚ)

end

end A145064.P11176460025542277307

namespace A145064

/-- `(n+2)/and(3, A020639(10*n+5))` -/
def P11176460025542277307.Spec : Prop :=
  ∀ n, P11176460025542277307.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P6189043251700007503

`(n+2)/3^val(A020639(2*n+1), 3)`
-/

namespace A145064.P6189043251700007503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (3 ^ SequenceMachineLib.valuation (A020639 (2 * n + 1)).toNat 3 : ℚ)

end

end A145064.P6189043251700007503

namespace A145064

/-- `(n+2)/3^val(A020639(2*n+1), 3)` -/
def P6189043251700007503.Spec : Prop :=
  ∀ n, P6189043251700007503.a n = (A145064 n : ℚ)

end A145064

/-! ## A145064.P82734398591473826

`A068217(n+2)/2`
-/

namespace A145064.P82734398591473826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068217 (n + 2) : ℚ) / 2

end

end A145064.P82734398591473826

namespace A145064

/-- `A068217(n+2)/2` -/
def P82734398591473826.Spec : Prop :=
  ∀ n, P82734398591473826.a n = (A145064 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P82734398591473826.correct : P82734398591473826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145064] [A145064.P82734398591473826.a, A145064.P11699698611124088871.a] [A068217, A068217.P1284071991272962723.a]

end A145064

/-! ## A145064.P6081697632725439638

`(n+2)%A006369(n+2)`
-/

namespace A145064.P6081697632725439638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (A006369 (n + 2))

end

end A145064.P6081697632725439638

namespace A145064

/-- `(n+2)%A006369(n+2)` -/
def P6081697632725439638.Spec : Prop :=
  ∀ n, P6081697632725439638.a n = A145064 n

end A145064

/-! ## A145064.P18416637509020279902

`A387655(n+2)%(n+3)`
-/

namespace A145064.P18416637509020279902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387655 (n + 2)) (n + 3 : ℤ)

end

end A145064.P18416637509020279902

namespace A145064

/-- `A387655(n+2)%(n+3)` -/
def P18416637509020279902.Spec : Prop :=
  ∀ n, P18416637509020279902.a n = A145064 n

end A145064

/-! ## A145064.P8489486840043775731

`A117909(n+1)+A002264(n+2)`
-/

namespace A145064.P8489486840043775731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117909 (n + 1) + A002264 (n + 2)

end

end A145064.P8489486840043775731

namespace A145064

/-- `A117909(n+1)+A002264(n+2)` -/
def P8489486840043775731.Spec : Prop :=
  ∀ n, P8489486840043775731.a n = A145064 n

end A145064

/-!
# A145065: 

The programs for A145065, there is no canonical definition to state claims against.
-/

/-! ## A145065.P17986235724084934954

`A179660(A008592(n+1))`
-/

namespace A145065.P17986235724084934954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179660 (A008592 (n + 1)).toNat

end

end A145065.P17986235724084934954

/-!
# A145066: Partial sums of A002522, starting at n=1.

The programs for A145066, the canonical program `A145066.P8211312693320076270` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145066 has offset 1).

The definition of A145066 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145066.P17498773005929206519

`ogf((2-x+x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A145066.P17498773005929206519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 1] [1, -4, 6, -4, 1] n

end

end A145066.P17498773005929206519

namespace A145066

/-- `ogf((2-x+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P17498773005929206519.Spec : Prop :=
  ∀ n, P17498773005929206519.a n = A145066 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17498773005929206519.correct : P17498773005929206519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145066, Nat.add_sub_cancel, A145066.P17498773005929206519.a, A145066.P8211312693320076270.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145066

/-! ## A145066.P8211312693320076270

`a(n-1)+(n+1)²+1` with `a(0)=2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145066

/-- `a(n-1)+(n+1)²+1` -/
def P8211312693320076270.Spec : Prop :=
  ∀ n, (P8211312693320076270.a n : ℤ) = A145066 (n + 1)

theorem P8211312693320076270.correct : P8211312693320076270.Spec := by
  intro n
  simp only [A145066, Nat.add_sub_cancel]

end A145066

/-! ## A145066.P17671482122667284833

`(n+1)*(n+2)*(2*(n+1)+1)/6+n+1`
-/

namespace A145066.P17671482122667284833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (2 * (n + 1) + 1) : ℚ) / 6 + (n + 1 : ℚ)

end

end A145066.P17671482122667284833

namespace A145066

/-- `(n+1)*(n+2)*(2*(n+1)+1)/6+n+1` -/
def P17671482122667284833.Spec : Prop :=
  ∀ n, P17671482122667284833.a n = (A145066 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17671482122667284833.correct : P17671482122667284833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145066, Nat.add_sub_cancel, A145066.P17671482122667284833.a, A145066.P8211312693320076270.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145066, Nat.add_sub_cancel, A145066.P17671482122667284833.a, A145066.P8211312693320076270.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145066

/-! ## A145066.P10275758658134192441

`∑[1+xor(n, -1)²]`
-/

namespace A145066.P10275758658134192441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.xor (n : ℤ) (-1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P10275758658134192441

namespace A145066

/-- `∑[1+xor(n, -1)²]` -/
def P10275758658134192441.Spec : Prop :=
  ∀ n, P10275758658134192441.a n = A145066 (n + 1)

end A145066

/-! ## A145066.P6352118114428547438

`∑[1+record[(1-n)²]]`
-/

namespace A145066.P6352118114428547438
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P6352118114428547438

namespace A145066

/-- `∑[1+record[(1-n)²]]` -/
def P6352118114428547438.Spec : Prop :=
  ∀ n, P6352118114428547438.a n = A145066 (n + 1)

end A145066

/-! ## A145066.P3708347692102525190

`∑[1+C(n+1, n)²]`
-/

namespace A145066.P3708347692102525190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose (n + 1) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P3708347692102525190

namespace A145066

/-- `∑[1+C(n+1, n)²]` -/
def P3708347692102525190.Spec : Prop :=
  ∀ n, (P3708347692102525190.a n : ℤ) = A145066 (n + 1)

end A145066

/-! ## A145066.P5403955290186454153

`∑[∑[a(n-1)+2]]` with `a(0)=2, a(1)=3`
-/

namespace A145066.P5403955290186454153
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P5403955290186454153

namespace A145066

/-- `∑[∑[a(n-1)+2]]` -/
def P5403955290186454153.Spec : Prop :=
  ∀ n, (P5403955290186454153.a n : ℤ) = A145066 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5403955290186454153.correct : P5403955290186454153.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145066] [A145066.P5403955290186454153.f2, A145066.P5403955290186454153.f1, A145066.P5403955290186454153.a, A145066.P8211312693320076270.a] []

end A145066

/-! ## A145066.P15614521423247641551

`2*C(n+3, 3)-∑[n]`
-/

namespace A145066.P15614521423247641551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (n + 3) 3 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A145066.P15614521423247641551

namespace A145066

/-- `2*C(n+3, 3)-∑[n]` -/
def P15614521423247641551.Spec : Prop :=
  ∀ n, P15614521423247641551.a n = A145066 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15614521423247641551.correct : P15614521423247641551.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145066] [A145066.P15614521423247641551.f1, A145066.P15614521423247641551.a, A145066.P8211312693320076270.a] []

end A145066

/-! ## A145066.P8284525191388896571

`∑[∑[n+2]]+∑[C(n, 2)]`
-/

namespace A145066.P8284525191388896571
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A145066.P8284525191388896571

namespace A145066

/-- `∑[∑[n+2]]+∑[C(n, 2)]` -/
def P8284525191388896571.Spec : Prop :=
  ∀ n, (P8284525191388896571.a n : ℤ) = A145066 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8284525191388896571.correct : P8284525191388896571.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145066] [A145066.P8284525191388896571.f2, A145066.P8284525191388896571.f1, A145066.P8284525191388896571.f3, A145066.P8284525191388896571.a, A145066.P8211312693320076270.a] []

end A145066

/-! ## A145066.P17379469875574816484

`∑[∑[record[xor(1, n)]]]+n+1`
-/

namespace A145066.P17379469875574816484
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A145066.P17379469875574816484

namespace A145066

/-- `∑[∑[record[xor(1, n)]]]+n+1` -/
def P17379469875574816484.Spec : Prop :=
  ∀ n, (P17379469875574816484.a n : ℤ) = A145066 (n + 1)

end A145066

/-! ## A145066.P16121837136702221003

`∑[∑[ogf((2-x+x^2)/(1-2x+x^2))]]`
-/

namespace A145066.P16121837136702221003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P16121837136702221003

namespace A145066

/-- `∑[∑[ogf((2-x+x^2)/(1-2x+x^2))]]` -/
def P16121837136702221003.Spec : Prop :=
  ∀ n, P16121837136702221003.a n = A145066 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16121837136702221003.correct : P16121837136702221003.Spec := by
  sequence_tactic Tactics.keepers_merged [A145066] [A145066.P16121837136702221003.f2, A145066.P16121837136702221003.f1, A145066.P16121837136702221003.a, A145066.P8211312693320076270.a] []

end A145066

/-! ## A145066.P17610239528598747061

`∑[∑[or(1, 2*n)]]+n+1`
-/

namespace A145066.P17610239528598747061
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A145066.P17610239528598747061

namespace A145066

/-- `∑[∑[or(1, 2*n)]]+n+1` -/
def P17610239528598747061.Spec : Prop :=
  ∀ n, (P17610239528598747061.a n : ℤ) = A145066 (n + 1)

end A145066

/-! ## A145066.P15953071291861966191

`∑[∑[xor(1, 2*n)]]+n+1`
-/

namespace A145066.P15953071291861966191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A145066.P15953071291861966191

namespace A145066

/-- `∑[∑[xor(1, 2*n)]]+n+1` -/
def P15953071291861966191.Spec : Prop :=
  ∀ n, (P15953071291861966191.a n : ℤ) = A145066 (n + 1)

end A145066

/-! ## A145066.P13517435911381112280

`-∑[n-lcm(n+1, n+2)]`
-/

namespace A145066.P13517435911381112280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.lcm (n + 1) (n + 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145066.P13517435911381112280

namespace A145066

/-- `-∑[n-lcm(n+1, n+2)]` -/
def P13517435911381112280.Spec : Prop :=
  ∀ n, P13517435911381112280.a n = A145066 (n + 1)

end A145066

/-! ## A145066.P588781317135946725

`∑[1-∑[a(n-1)-2]]` with `a(0)=-1`
-/

namespace A145066.P588781317135946725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145066.P588781317135946725

namespace A145066

/-- `∑[1-∑[a(n-1)-2]]` -/
def P588781317135946725.Spec : Prop :=
  ∀ n, P588781317135946725.a n = A145066 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P588781317135946725.correct : P588781317135946725.Spec := by
  sequence_tactic Tactics.keepers_merged [A145066] [A145066.P588781317135946725.f2, A145066.P588781317135946725.f1, A145066.P588781317135946725.a, A145066.P8211312693320076270.a] []

end A145066

/-! ## A145066.P14574686426472541705

`2*∑[(n+1)*cosh(log(n+1))]`
-/

namespace A145066.P14574686426472541705
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.cosh (Real.log (n + 1 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145066.P14574686426472541705

namespace A145066

/-- `2*∑[(n+1)*cosh(log(n+1))]` -/
def P14574686426472541705.Spec : Prop :=
  ∀ n, P14574686426472541705.a n = (A145066 (n + 1) : ℝ)

end A145066

/-! ## A145066.P7888874794905349606

`∑[(n+1)^acos(cos(2))]+n+1`
-/

namespace A145066.P7888874794905349606
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (Real.arccos (Real.cos (2 : ℝ)))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℝ)

end

end A145066.P7888874794905349606

namespace A145066

/-- `∑[(n+1)^acos(cos(2))]+n+1` -/
def P7888874794905349606.Spec : Prop :=
  ∀ n, P7888874794905349606.a n = (A145066 (n + 1) : ℝ)

end A145066

/-! ## A145066.P7919171621203703462

`-∑[n-record[(n-1)*(n-2)]]`
-/

namespace A145066.P7919171621203703462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((n : ℤ) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145066.P7919171621203703462

namespace A145066

/-- `-∑[n-record[(n-1)*(n-2)]]` -/
def P7919171621203703462.Spec : Prop :=
  ∀ n, P7919171621203703462.a n = A145066 (n + 1)

end A145066

/-! ## A145066.P15451960245222874418

`∑[lcm(n, n²+n)]+∑[n+2]`
-/

namespace A145066.P15451960245222874418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n ^ 2 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A145066.P15451960245222874418

namespace A145066

/-- `∑[lcm(n, n²+n)]+∑[n+2]` -/
def P15451960245222874418.Spec : Prop :=
  ∀ n, (P15451960245222874418.a n : ℤ) = A145066 (n + 1)

end A145066

/-! ## A145066.P7629222381901320792

`∑[∑[lcm(2, 2*n+1)]+2]/2`
-/

namespace A145066.P7629222381901320792
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A145066.P7629222381901320792

namespace A145066

/-- `∑[∑[lcm(2, 2*n+1)]+2]/2` -/
def P7629222381901320792.Spec : Prop :=
  ∀ n, P7629222381901320792.a n = (A145066 (n + 1) : ℚ)

end A145066

/-!
# A145067: Zero followed by partial sums of A008865.

The programs for A145067, the canonical program `A145067.P6854459650020157410` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145067 has offset 1).

The definition of A145067 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145067.P5760418589596212207

`a(n-1)+n²-2` with `a(0)=0`
-/

namespace A145067.P5760418589596212207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n ^ 2 : ℤ) - 2

end

end A145067.P5760418589596212207

namespace A145067

/-- `a(n-1)+n²-2` -/
def P5760418589596212207.Spec : Prop :=
  ∀ n, P5760418589596212207.a n = A145067 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5760418589596212207.correct : P5760418589596212207.Spec := by
  sequence_tactic Tactics.keepers_merged [A145067] [A145067.P5760418589596212207.a, A145067.P6854459650020157410.a] []

end A145067

/-! ## A145067.P6431599925583017793

`ogf((-x+5x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A145067.P6431599925583017793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 5, -2] [1, -4, 6, -4, 1] n

end

end A145067.P6431599925583017793

namespace A145067

/-- `ogf((-x+5x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P6431599925583017793.Spec : Prop :=
  ∀ n, P6431599925583017793.a n = A145067 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6431599925583017793.correct : P6431599925583017793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145067, Nat.add_sub_cancel, A145067.P6431599925583017793.a, A145067.P6854459650020157410.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145067

/-! ## A145067.P10533551058749208852

`n*(2*(n+1)²-(n+1)-12)/6`
-/

namespace A145067.P10533551058749208852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) - 12) : ℚ) / 6

end

end A145067.P10533551058749208852

namespace A145067

/-- `n*(2*(n+1)²-(n+1)-12)/6` -/
def P10533551058749208852.Spec : Prop :=
  ∀ n, P10533551058749208852.a n = (A145067 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10533551058749208852.correct : P10533551058749208852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A145067, Nat.add_sub_cancel, A145067.P10533551058749208852.a, A145067.P6854459650020157410.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A145067, Nat.add_sub_cancel, A145067.P10533551058749208852.a, A145067.P6854459650020157410.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145067

/-! ## A145067.P6854459650020157410

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=-1, a(2)=1, a(3)=8`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145067

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6854459650020157410.Spec : Prop :=
  ∀ n, P6854459650020157410.a n = A145067 (n + 1)

theorem P6854459650020157410.correct : P6854459650020157410.Spec := by
  intro n
  simp only [A145067, Nat.add_sub_cancel]

end A145067

/-! ## A145067.P16961414557670581960

`∑[row(C(n², 2))]-n`
-/

namespace A145067.P16961414557670581960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (n ^ 2) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A145067.P16961414557670581960

namespace A145067

/-- `∑[row(C(n², 2))]-n` -/
def P16961414557670581960.Spec : Prop :=
  ∀ n, P16961414557670581960.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P17094022503660044129

`∑[or(2, n²-2)]+2`
-/

namespace A145067.P17094022503660044129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 ((n ^ 2 : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A145067.P17094022503660044129

namespace A145067

/-- `∑[or(2, n²-2)]+2` -/
def P17094022503660044129.Spec : Prop :=
  ∀ n, P17094022503660044129.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P9372883104965016246

`∑[n²-2%(n+2)]`
-/

namespace A145067.P9372883104965016246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ((2 % (n + 2) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P9372883104965016246

namespace A145067

/-- `∑[n²-2%(n+2)]` -/
def P9372883104965016246.Spec : Prop :=
  ∀ n, P9372883104965016246.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P2301537058655419315

`∑[n²-ceil(atan(2*n))]`
-/

namespace A145067.P2301537058655419315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ⌈Real.arctan (2 * n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P2301537058655419315

namespace A145067

/-- `∑[n²-ceil(atan(2*n))]` -/
def P2301537058655419315.Spec : Prop :=
  ∀ n, P2301537058655419315.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P17585514824229688626

`n²-(2-a(n-1))` with `a(0)=0`
-/

namespace A145067.P17585514824229688626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n ^ 2 : ℤ) - (2 - a (n - 1))

end

end A145067.P17585514824229688626

namespace A145067

/-- `n²-(2-a(n-1))` -/
def P17585514824229688626.Spec : Prop :=
  ∀ n, P17585514824229688626.a n = A145067 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17585514824229688626.correct : P17585514824229688626.Spec := by
  sequence_tactic Tactics.keepers_merged [A145067] [A145067.P17585514824229688626.a, A145067.P6854459650020157410.a] []

end A145067

/-! ## A145067.P4392544990538481841

`n*n+a(n-1)-2` with `a(0)=0`
-/

namespace A145067.P4392544990538481841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n * n : ℤ) + (a (n - 1) - 2)

end

end A145067.P4392544990538481841

namespace A145067

/-- `n*n+a(n-1)-2` -/
def P4392544990538481841.Spec : Prop :=
  ∀ n, P4392544990538481841.a n = A145067 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4392544990538481841.correct : P4392544990538481841.Spec := by
  sequence_tactic Tactics.keepers_merged [A145067] [A145067.P4392544990538481841.a, A145067.P6854459650020157410.a] []

end A145067

/-! ## A145067.P14516274733581047028

`∑[lcm(1-n², n-1)-1]`
-/

namespace A145067.P14516274733581047028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (1 - (n ^ 2 : ℤ)) ((n : ℤ) - 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P14516274733581047028

namespace A145067

/-- `∑[lcm(1-n², n-1)-1]` -/
def P14516274733581047028.Spec : Prop :=
  ∀ n, P14516274733581047028.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P948542339750759153

`∑[∑[a(n-1)+2]]` with `a(0)=0, a(1)=-1, a(2)=3`
-/

namespace A145067.P948542339750759153
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 3] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P948542339750759153

namespace A145067

/-- `∑[∑[a(n-1)+2]]` -/
def P948542339750759153.Spec : Prop :=
  ∀ n, P948542339750759153.a n = A145067 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P948542339750759153.correct : P948542339750759153.Spec := by
  sequence_tactic Tactics.keepers_merged [A145067] [A145067.P948542339750759153.f2, A145067.P948542339750759153.f1, A145067.P948542339750759153.a, A145067.P6854459650020157410.a] []

end A145067

/-! ## A145067.P17365065626391700000

`2-∑[∑[a(n-1)-2]-n]` with `a(0)=2`
-/

namespace A145067.P17365065626391700000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P17365065626391700000

namespace A145067

/-- `2-∑[∑[a(n-1)-2]-n]` -/
def P17365065626391700000.Spec : Prop :=
  ∀ n, P17365065626391700000.a n = A145067 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17365065626391700000.correct : P17365065626391700000.Spec := by
  sequence_tactic Tactics.keepers_merged [A145067] [A145067.P17365065626391700000.f2, A145067.P17365065626391700000.f1, A145067.P17365065626391700000.a, A145067.P6854459650020157410.a] []

end A145067

/-! ## A145067.P7716515913249575368

`n*(n-(2-a(n-1))/n)` with `a(0)=0`
-/

namespace A145067.P7716515913249575368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℚ) * ((n : ℚ) - (2 - a (n - 1)) / (n : ℚ))

end

end A145067.P7716515913249575368

namespace A145067

/-- `n*(n-(2-a(n-1))/n)` -/
def P7716515913249575368.Spec : Prop :=
  ∀ n, P7716515913249575368.a n = (A145067 (n + 1) : ℚ)

end A145067

/-! ## A145067.P8868330962394687564

`∑[n²-floor(atan(3*n-1))-1]`
-/

namespace A145067.P8868330962394687564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ⌊Real.arctan ((3 * n : ℤ) - 1 : ℝ)⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P8868330962394687564

namespace A145067

/-- `∑[n²-floor(atan(3*n-1))-1]` -/
def P8868330962394687564.Spec : Prop :=
  ∀ n, P8868330962394687564.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P712115401570799135

`(∑[n²]-2*n)*gcd(n, n-1)`
-/

namespace A145067.P712115401570799135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 * n : ℤ)) * (Int.gcd (n : ℤ) ((n : ℤ) - 1) : ℤ)

end

end A145067.P712115401570799135

namespace A145067

/-- `(∑[n²]-2*n)*gcd(n, n-1)` -/
def P712115401570799135.Spec : Prop :=
  ∀ n, P712115401570799135.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P6139834512528458313

`Δ[(n+3)/2*C(n, 3)-C(n, 2)]`
-/

namespace A145067.P6139834512528458313
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 2 * (Nat.choose n 3 : ℚ) - (Nat.choose n 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A145067.P6139834512528458313

namespace A145067

/-- `Δ[(n+3)/2*C(n, 3)-C(n, 2)]` -/
def P6139834512528458313.Spec : Prop :=
  ∀ n, P6139834512528458313.a n = (A145067 (n + 1) : ℚ)

end A145067

/-! ## A145067.P5435033483401011667

`floor(a(n-1)+lcm(n, n+1)-(n+2))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A145067.P5435033483401011667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (Nat.lcm n (n + 1) : ℤ) - (n + 2 : ℤ)

end

end A145067.P5435033483401011667

namespace A145067

/-- `floor(a(n-1)+lcm(n, n+1)-(n+2))` -/
def P5435033483401011667.Spec : Prop :=
  ∀ n, P5435033483401011667.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P10994550894041968118

`∑[C(2, 2*n+1)+∑[2*n]-(n+2)]`
-/

namespace A145067.P10994550894041968118
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (2 * n + 1) : ℤ) + (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n + 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145067.P10994550894041968118

namespace A145067

/-- `∑[C(2, 2*n+1)+∑[2*n]-(n+2)]` -/
def P10994550894041968118.Spec : Prop :=
  ∀ n, P10994550894041968118.a n = A145067 (n + 1)

end A145067

/-! ## A145067.P11505487006050695816

`2-A058372(n)`
-/

namespace A145067.P11505487006050695816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A058372 n

end

end A145067.P11505487006050695816

namespace A145067

/-- `2-A058372(n)` -/
def P11505487006050695816.Spec : Prop :=
  ∀ n, P11505487006050695816.a n = A145067 (n + 1)

end A145067

/-!
# A145068: Zero followed by partial sums of A059100, starting at n=1.

The programs for A145068, the canonical program `A145068.P573439538465589742` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145068 has offset 1).

The definition of A145068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145068.P5422240958309591548

`a(n-1)+n²+2` with `a(0)=0`
-/

namespace A145068.P5422240958309591548
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + n ^ 2 + 2

end

end A145068.P5422240958309591548

namespace A145068

/-- `a(n-1)+n²+2` -/
def P5422240958309591548.Spec : Prop :=
  ∀ n, (P5422240958309591548.a n : ℤ) = A145068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5422240958309591548.correct : P5422240958309591548.Spec := by
  sequence_tactic Tactics.keepers_merged [A145068] [A145068.P5422240958309591548.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P4306279249982080981

`ogf((3x-3x^2+2x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A145068.P4306279249982080981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -3, 2] [1, -4, 6, -4, 1] n

end

end A145068.P4306279249982080981

namespace A145068

/-- `ogf((3x-3x^2+2x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P4306279249982080981.Spec : Prop :=
  ∀ n, P4306279249982080981.a n = A145068 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4306279249982080981.correct : P4306279249982080981.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145068, Nat.add_sub_cancel, A145068.P4306279249982080981.a, A145068.P573439538465589742.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145068

/-! ## A145068.P9259630880304525902

`n*(2*(n+1)²-(n+1)+12)/6`
-/

namespace A145068.P9259630880304525902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((2 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 12) : ℚ) / 6

end

end A145068.P9259630880304525902

namespace A145068

/-- `n*(2*(n+1)²-(n+1)+12)/6` -/
def P9259630880304525902.Spec : Prop :=
  ∀ n, P9259630880304525902.a n = (A145068 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9259630880304525902.correct : P9259630880304525902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A145068, Nat.add_sub_cancel, A145068.P9259630880304525902.a, A145068.P573439538465589742.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A145068, Nat.add_sub_cancel, A145068.P9259630880304525902.a, A145068.P573439538465589742.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145068

/-! ## A145068.P573439538465589742

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=20`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145068

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P573439538465589742.Spec : Prop :=
  ∀ n, P573439538465589742.a n = A145068 (n + 1)

theorem P573439538465589742.correct : P573439538465589742.Spec := by
  intro n
  simp only [A145068, Nat.add_sub_cancel]

end A145068

/-! ## A145068.P11466398362696350889

`∑[or(2, n²)]-2`
-/

namespace A145068.P11466398362696350889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A145068.P11466398362696350889

namespace A145068

/-- `∑[or(2, n²)]-2` -/
def P11466398362696350889.Spec : Prop :=
  ∀ n, P11466398362696350889.a n = A145068 (n + 1)

end A145068

/-! ## A145068.P7123562156830780404

`∑[xor(2, n²)]-2`
-/

namespace A145068.P7123562156830780404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A145068.P7123562156830780404

namespace A145068

/-- `∑[xor(2, n²)]-2` -/
def P7123562156830780404.Spec : Prop :=
  ∀ n, P7123562156830780404.a n = A145068 (n + 1)

end A145068

/-! ## A145068.P4894094833125027912

`∑[2%(n+2)+n²]`
-/

namespace A145068.P4894094833125027912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 % (n + 2) + n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145068.P4894094833125027912

namespace A145068

/-- `∑[2%(n+2)+n²]` -/
def P4894094833125027912.Spec : Prop :=
  ∀ n, (P4894094833125027912.a n : ℤ) = A145068 (n + 1)

end A145068

/-! ## A145068.P1197889559012052721

`∑[(n²+2)*ceil(abs(sin(n)))]`
-/

namespace A145068.P1197889559012052721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 2 : ℤ) * ⌈|Real.sin (n : ℝ)|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145068.P1197889559012052721

namespace A145068

/-- `∑[(n²+2)*ceil(abs(sin(n)))]` -/
def P1197889559012052721.Spec : Prop :=
  ∀ n, P1197889559012052721.a n = A145068 (n + 1)

end A145068

/-! ## A145068.P4830748507512676355

`∑[∑[a(n-1)+2]]` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A145068.P4830748507512676355
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 3] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145068.P4830748507512676355

namespace A145068

/-- `∑[∑[a(n-1)+2]]` -/
def P4830748507512676355.Spec : Prop :=
  ∀ n, (P4830748507512676355.a n : ℤ) = A145068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4830748507512676355.correct : P4830748507512676355.Spec := by
  sequence_tactic Tactics.keepers_merged [A145068] [A145068.P4830748507512676355.f2, A145068.P4830748507512676355.f1, A145068.P4830748507512676355.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P192595549753264048

`n*n+a(n-1)+2` with `a(0)=0`
-/

namespace A145068.P192595549753264048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n * n + (a (n - 1) + 2)

end

end A145068.P192595549753264048

namespace A145068

/-- `n*n+a(n-1)+2` -/
def P192595549753264048.Spec : Prop :=
  ∀ n, (P192595549753264048.a n : ℤ) = A145068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P192595549753264048.correct : P192595549753264048.Spec := by
  sequence_tactic Tactics.keepers_merged [A145068] [A145068.P192595549753264048.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P13817163364469798954

`∑[2*n-(1-a(n-1))]` with `a(0)=0, a(1)=3`
-/

namespace A145068.P13817163364469798954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  (2 * n : ℤ) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145068.P13817163364469798954

namespace A145068

/-- `∑[2*n-(1-a(n-1))]` -/
def P13817163364469798954.Spec : Prop :=
  ∀ n, P13817163364469798954.a n = A145068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13817163364469798954.correct : P13817163364469798954.Spec := by
  sequence_tactic Tactics.keepers_merged [A145068] [A145068.P13817163364469798954.f1, A145068.P13817163364469798954.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P935761037435256201

`∑[3-∑[a(n-1)-2]]-2` with `a(0)=1`
-/

namespace A145068.P935761037435256201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A145068.P935761037435256201

namespace A145068

/-- `∑[3-∑[a(n-1)-2]]-2` -/
def P935761037435256201.Spec : Prop :=
  ∀ n, P935761037435256201.a n = A145068 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P935761037435256201.correct : P935761037435256201.Spec := by
  sequence_tactic Tactics.keepers_merged [A145068] [A145068.P935761037435256201.f2, A145068.P935761037435256201.f1, A145068.P935761037435256201.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P17064560814306932320

`gcd(∑[n²]+2*n, C(2, n+3))`
-/

namespace A145068.P17064560814306932320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ j ∈ Finset.range (n + 1), f1 j + 2 * n) (Nat.choose 2 (n + 3))

end

end A145068.P17064560814306932320

namespace A145068

/-- `gcd(∑[n²]+2*n, C(2, n+3))` -/
def P17064560814306932320.Spec : Prop :=
  ∀ n, (P17064560814306932320.a n : ℤ) = A145068 (n + 1)

end A145068

/-! ## A145068.P3223686323673940203

`(∑[n²]+2*n)*gcd(n, n+1)`
-/

namespace A145068.P3223686323673940203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 2 * n) * Nat.gcd n (n + 1)

end

end A145068.P3223686323673940203

namespace A145068

/-- `(∑[n²]+2*n)*gcd(n, n+1)` -/
def P3223686323673940203.Spec : Prop :=
  ∀ n, (P3223686323673940203.a n : ℤ) = A145068 (n + 1)

end A145068

/-! ## A145068.P9382212829807753849

`C(n+2, 3)+C(n+1, 3)+2*n`
-/

namespace A145068.P9382212829807753849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3 + Nat.choose (n + 1) 3 + 2 * n

end

end A145068.P9382212829807753849

namespace A145068

/-- `C(n+2, 3)+C(n+1, 3)+2*n` -/
def P9382212829807753849.Spec : Prop :=
  ∀ n, (P9382212829807753849.a n : ℤ) = A145068 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9382212829807753849.correct : P9382212829807753849.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145068] [A145068.P9382212829807753849.a, A145068.P573439538465589742.a] []

end A145068

/-! ## A145068.P15662222775027844797

`(∑[n²]+2*n)*and(1, 2*n+1)`
-/

namespace A145068.P15662222775027844797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 2 * n) * Nat.land 1 (2 * n + 1)

end

end A145068.P15662222775027844797

namespace A145068

/-- `(∑[n²]+2*n)*and(1, 2*n+1)` -/
def P15662222775027844797.Spec : Prop :=
  ∀ n, (P15662222775027844797.a n : ℤ) = A145068 (n + 1)

end A145068

/-! ## A145068.P14818750208302733006

`floor(a(n-1)+lcm(n, n-1)+n+2)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A145068.P14818750208302733006
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + Int.lcm (n : ℤ) ((n : ℤ) - 1) + (n + 2)

end

end A145068.P14818750208302733006

namespace A145068

/-- `floor(a(n-1)+lcm(n, n-1)+n+2)` -/
def P14818750208302733006.Spec : Prop :=
  ∀ n, (P14818750208302733006.a n : ℤ) = A145068 (n + 1)

end A145068

/-! ## A145068.P17028994385424623587

`∑[A010000(n)]-1`
-/

namespace A145068.P17028994385424623587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A145068.P17028994385424623587

namespace A145068

/-- `∑[A010000(n)]-1` -/
def P17028994385424623587.Spec : Prop :=
  ∀ n, P17028994385424623587.a n = A145068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17028994385424623587.correct : P17028994385424623587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145068] [A145068.P17028994385424623587.f1, A145068.P17028994385424623587.a, A145068.P573439538465589742.a] [A010000, A010000.P1819067532629414312.a]

end A145068

/-! ## A145068.P4626829007828016615

`Δ[A006008(n)]-1`
-/

namespace A145068.P4626829007828016615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A145068.P4626829007828016615

namespace A145068

/-- `Δ[A006008(n)]-1` -/
def P4626829007828016615.Spec : Prop :=
  ∀ n, P4626829007828016615.a n = A145068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4626829007828016615.correct : P4626829007828016615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145068] [A145068.P4626829007828016615.f1, A145068.P4626829007828016615.a, A145068.P573439538465589742.a] [A006008, A006008.P4028161414134753983.a]

end A145068

/-! ## A145068.P6108533876826701021

`∑[A059100(n)]-2`
-/

namespace A145068.P6108533876826701021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059100 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A145068.P6108533876826701021

namespace A145068

/-- `∑[A059100(n)]-2` -/
def P6108533876826701021.Spec : Prop :=
  ∀ n, P6108533876826701021.a n = A145068 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6108533876826701021.correct : P6108533876826701021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145068] [A145068.P6108533876826701021.f1, A145068.P6108533876826701021.a, A145068.P573439538465589742.a] [A059100, A059100.P4969484960020007252.a]

end A145068

/-!
# A145069: a(n) = n*(n^2 + 3*n + 5)/3.

The programs for A145069, the canonical program `A145069.P205354830491156560` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145069 has offset 0).

The definition of A145069 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n²+3*n+5)/3` (program `A145069.P1436585643638792611`, by `A145069.P1436585643638792611.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A145069.P873361299068099548

`ogf((3x-2x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A145069.P873361299068099548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2, 1] [1, -4, 6, -4, 1] n

end

end A145069.P873361299068099548

namespace A145069

/-- `ogf((3x-2x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P873361299068099548.Spec : Prop :=
  ∀ n, P873361299068099548.a n = A145069 n

/-- Found by the tactic `generating_function`. -/
theorem P873361299068099548.correct : P873361299068099548.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145069, Nat.add_sub_cancel, A145069.P873361299068099548.a, A145069.P205354830491156560.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A145069

/-! ## A145069.P1436585643638792611

`n*(n²+3*n+5)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A145069.P1436585643638792611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n ^ 2 + 3 * n + 5) : ℚ) / 3

end

end A145069.P1436585643638792611

namespace A145069

/-- `n*(n²+3*n+5)/3` -/
def P1436585643638792611.Spec : Prop :=
  ∀ n, P1436585643638792611.a n = (A145069 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P1436585643638792611.correct : P1436585643638792611.Spec := by
  intro n
  induction n with
  | zero => simp [A145069, A145069.P1436585643638792611.a, A145069.P205354830491156560.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A145069, Nat.add_sub_cancel, A145069.P1436585643638792611.a, A145069.P205354830491156560.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A145069

/-! ## A145069.P205354830491156560

`a(n-1)+n²+n+1` with `a(0)=0`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145069

/-- `a(n-1)+n²+n+1` -/
def P205354830491156560.Spec : Prop :=
  ∀ n, (P205354830491156560.a n : ℤ) = A145069 n

theorem P205354830491156560.correct : P205354830491156560.Spec := by
  intro n
  simp only [A145069]

end A145069

/-! ## A145069.P11429649797593440581

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=10, a(3)=23`
-/

namespace A145069.P11429649797593440581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 10, 23] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A145069.P11429649797593440581

namespace A145069

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P11429649797593440581.Spec : Prop :=
  ∀ n, P11429649797593440581.a n = A145069 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11429649797593440581.correct : P11429649797593440581.Spec := by
  sequence_tactic Tactics.keepers_merged [A145069] [A145069.P11429649797593440581.a, A145069.P205354830491156560.a] []

end A145069

/-! ## A145069.P9429865357963339164

`A007290(n+2)+n`
-/

namespace A145069.P9429865357963339164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007290 (n + 2) + (n : ℤ)

end

end A145069.P9429865357963339164

namespace A145069

/-- `A007290(n+2)+n` -/
def P9429865357963339164.Spec : Prop :=
  ∀ n, P9429865357963339164.a n = A145069 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9429865357963339164.correct : P9429865357963339164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145069] [A145069.P9429865357963339164.a, A145069.P205354830491156560.a] [A007290, A007290.P9295456119697579818.a]

end A145069

/-! ## A145069.P1079624668995723835

`∑{#}[n-1, 3*(#+1)+(n-(#+1))²]`
-/

namespace A145069.P1079624668995723835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((3 * (k + 1) : ℤ) + ((n : ℤ) - (k + 1 : ℤ)) ^ 2)

end

end A145069.P1079624668995723835

namespace A145069

/-- `∑{#}[n-1, 3*(#+1)+(n-(#+1))²]` -/
def P1079624668995723835.Spec : Prop :=
  ∀ n, P1079624668995723835.a n = A145069 n

end A145069

/-! ## A145069.P11391027138618193509

`∑[∑[or(2*n, char[1])]]`
-/

namespace A145069.P11391027138618193509
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 * n) (if ∃ j, f3 j = n then 1 else 0)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P11391027138618193509

namespace A145069

/-- `∑[∑[or(2*n, char[1])]]` -/
def P11391027138618193509.Spec : Prop :=
  ∀ n, (P11391027138618193509.a n : ℤ) = A145069 n

end A145069

/-! ## A145069.P5885894281325685188

`∑[∑[xor(2*n, char[1])]]`
-/

namespace A145069.P5885894281325685188
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (if ∃ j, f3 j = n then 1 else 0)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P5885894281325685188

namespace A145069

/-- `∑[∑[xor(2*n, char[1])]]` -/
def P5885894281325685188.Spec : Prop :=
  ∀ n, (P5885894281325685188.a n : ℤ) = A145069 n

end A145069

/-! ## A145069.P12256602523337850214

`∑[ceil(n/acot(n+1))]`
-/

namespace A145069.P12256602523337850214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / SequenceMachineLib.acot (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P12256602523337850214

namespace A145069

/-- `∑[ceil(n/acot(n+1))]` -/
def P12256602523337850214.Spec : Prop :=
  ∀ n, P12256602523337850214.a n = A145069 n

end A145069

/-! ## A145069.P9132065661633259555

`2*C(n+2, 3)+n`
-/

namespace A145069.P9132065661633259555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (n + 2) 3 + n

end

end A145069.P9132065661633259555

namespace A145069

/-- `2*C(n+2, 3)+n` -/
def P9132065661633259555.Spec : Prop :=
  ∀ n, (P9132065661633259555.a n : ℤ) = A145069 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9132065661633259555.correct : P9132065661633259555.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145069] [A145069.P9132065661633259555.a, A145069.P205354830491156560.a] []

end A145069

/-! ## A145069.P8746460332510784694

`xor(-1, ∑[n-(n+1)²])`
-/

namespace A145069.P8746460332510784694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145069.P8746460332510784694

namespace A145069

/-- `xor(-1, ∑[n-(n+1)²])` -/
def P8746460332510784694.Spec : Prop :=
  ∀ n, P8746460332510784694.a n = A145069 n

end A145069

/-! ## A145069.P7021961769777018726

`∑[ceil(n/sin(1/(n+1)))]`
-/

namespace A145069.P7021961769777018726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.sin (1 / (n + 1 : ℚ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P7021961769777018726

namespace A145069

/-- `∑[ceil(n/sin(1/(n+1)))]` -/
def P7021961769777018726.Spec : Prop :=
  ∀ n, P7021961769777018726.a n = A145069 n

end A145069

/-! ## A145069.P10015098774185035345

`∑[ceil(n/atan(1/(n+1)))]`
-/

namespace A145069.P10015098774185035345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.arctan (1 / (n + 1 : ℚ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P10015098774185035345

namespace A145069

/-- `∑[ceil(n/atan(1/(n+1)))]` -/
def P10015098774185035345.Spec : Prop :=
  ∀ n, P10015098774185035345.a n = A145069 n

end A145069

/-! ## A145069.P16405751984232669229

`∑[ceil(n/tanh(1/(n+1)))]`
-/

namespace A145069.P16405751984232669229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.tanh (1 / (n + 1 : ℚ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P16405751984232669229

namespace A145069

/-- `∑[ceil(n/tanh(1/(n+1)))]` -/
def P16405751984232669229.Spec : Prop :=
  ∀ n, P16405751984232669229.a n = A145069 n

end A145069

/-! ## A145069.P7491384458897922701

`∑[∑[a(n-1)+2]]` with `a(0)=0, a(1)=3, a(2)=4`
-/

namespace A145069.P7491384458897922701
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 4] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P7491384458897922701

namespace A145069

/-- `∑[∑[a(n-1)+2]]` -/
def P7491384458897922701.Spec : Prop :=
  ∀ n, (P7491384458897922701.a n : ℤ) = A145069 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7491384458897922701.correct : P7491384458897922701.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145069] [A145069.P7491384458897922701.f2, A145069.P7491384458897922701.f1, A145069.P7491384458897922701.a, A145069.P205354830491156560.a] []

end A145069

/-! ## A145069.P13069705561389842273

`n-∑[∑[a(n-1)-2]]` with `a(0)=0`
-/

namespace A145069.P13069705561389842273
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P13069705561389842273

namespace A145069

/-- `n-∑[∑[a(n-1)-2]]` -/
def P13069705561389842273.Spec : Prop :=
  ∀ n, P13069705561389842273.a n = A145069 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13069705561389842273.correct : P13069705561389842273.Spec := by
  sequence_tactic Tactics.offset_window_closers [A145069] [A145069.P13069705561389842273.f2, A145069.P13069705561389842273.f1, A145069.P13069705561389842273.a, A145069.P205354830491156560.a] []

end A145069

/-! ## A145069.P13638210408301689348

`a(n-1)+n²+n+1` with `a(0)=0`
-/

namespace A145069.P13638210408301689348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (n ^ 2 + n + 1)

end

end A145069.P13638210408301689348

namespace A145069

/-- `a(n-1)+n²+n+1` -/
def P13638210408301689348.Spec : Prop :=
  ∀ n, (P13638210408301689348.a n : ℤ) = A145069 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13638210408301689348.correct : P13638210408301689348.Spec := by
  intro n
  simp only [A145069, Nat.add_sub_cancel, A145069.P13638210408301689348.a, A145069.P205354830491156560.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A145069

/-! ## A145069.P16557383703886809342

`∑[(n²+1+n)%(n+1)²]`
-/

namespace A145069.P16557383703886809342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1 + n) % (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P16557383703886809342

namespace A145069

/-- `∑[(n²+1+n)%(n+1)²]` -/
def P16557383703886809342.Spec : Prop :=
  ∀ n, (P16557383703886809342.a n : ℤ) = A145069 n

end A145069

/-! ## A145069.P16930012608134955523

`∑[(n+1)²-(C(2, n+2)+n)]`
-/

namespace A145069.P16930012608134955523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (Nat.choose 2 (n + 2) + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145069.P16930012608134955523

namespace A145069

/-- `∑[(n+1)²-(C(2, n+2)+n)]` -/
def P16930012608134955523.Spec : Prop :=
  ∀ n, P16930012608134955523.a n = A145069 n

end A145069

/-! ## A145069.P6013017203897217319

`floor(n-1+∑[lcm(n, n+1)]+ϕ)`
-/

namespace A145069.P6013017203897217319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℝ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + Real.goldenRatio)⌋

end

end A145069.P6013017203897217319

namespace A145069

/-- `floor(n-1+∑[lcm(n, n+1)]+ϕ)` -/
def P6013017203897217319.Spec : Prop :=
  ∀ n, P6013017203897217319.a n = A145069 n

end A145069

/-!
# A145070: Partial sums of A006127, starting at n=1.

The programs for A145070, the canonical program `A145070.P5793002769868572772` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145070 has offset 1).

The definition of A145070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145070.P4970908593498177054

`a(n-1)+2^(n+1)+n+1` with `a(0)=3`
-/

namespace A145070.P4970908593498177054
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + 2 ^ (n + 1) + (n + 1)

end

end A145070.P4970908593498177054

namespace A145070

/-- `a(n-1)+2^(n+1)+n+1` -/
def P4970908593498177054.Spec : Prop :=
  ∀ n, (P4970908593498177054.a n : ℤ) = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4970908593498177054.correct : P4970908593498177054.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P4970908593498177054.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P10916544981912956207

`ogf((3-6x+2x^2)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A145070.P10916544981912956207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, 2] [1, -5, 9, -7, 2] n

end

end A145070.P10916544981912956207

namespace A145070

/-- `ogf((3-6x+2x^2)/(1-5x+9x^2-7x^3+2x^4))` -/
def P10916544981912956207.Spec : Prop :=
  ∀ n, P10916544981912956207.a n = A145070 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10916544981912956207.correct : P10916544981912956207.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145070, Nat.add_sub_cancel, A145070.P10916544981912956207.a, A145070.P5793002769868572772.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A145070

/-! ## A145070.P5793002769868572772

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=3, a(1)=9, a(2)=20, a(3)=40`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145070

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P5793002769868572772.Spec : Prop :=
  ∀ n, P5793002769868572772.a n = A145070 (n + 1)

theorem P5793002769868572772.correct : P5793002769868572772.Spec := by
  intro n
  simp only [A145070, Nat.add_sub_cancel]

end A145070

/-! ## A145070.P1445726529084709193

`∑[∑[∑{#}[2, #^n]]]`
-/

namespace A145070.P1445726529084709193
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), k ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145070.P1445726529084709193

namespace A145070

/-- `∑[∑[∑{#}[2, #^n]]]` -/
def P1445726529084709193.Spec : Prop :=
  ∀ n, (P1445726529084709193.a n : ℤ) = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1445726529084709193.correct : P1445726529084709193.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P1445726529084709193.f3, A145070.P1445726529084709193.f2, A145070.P1445726529084709193.f1, A145070.P1445726529084709193.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P6089342238555668940

`∑[1+∑[1+2^n]]`
-/

namespace A145070.P6089342238555668940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145070.P6089342238555668940

namespace A145070

/-- `∑[1+∑[1+2^n]]` -/
def P6089342238555668940.Spec : Prop :=
  ∀ n, (P6089342238555668940.a n : ℤ) = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6089342238555668940.correct : P6089342238555668940.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P6089342238555668940.f2, A145070.P6089342238555668940.f1, A145070.P6089342238555668940.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P529920419135959292

`∑[∑[2*a(n-1)-1]]` with `a(0)=3, a(1)=3`
-/

namespace A145070.P529920419135959292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  2 * f2 (n - 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145070.P529920419135959292

namespace A145070

/-- `∑[∑[2*a(n-1)-1]]` -/
def P529920419135959292.Spec : Prop :=
  ∀ n, P529920419135959292.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P529920419135959292.correct : P529920419135959292.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P529920419135959292.f2, A145070.P529920419135959292.f1, A145070.P529920419135959292.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P13175691405644223284

`2^(n+2)+C(n+2, 2)-2`
-/

namespace A145070.P13175691405644223284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) + ((Nat.choose (n + 2) 2 : ℤ) - 2)

end

end A145070.P13175691405644223284

namespace A145070

/-- `2^(n+2)+C(n+2, 2)-2` -/
def P13175691405644223284.Spec : Prop :=
  ∀ n, P13175691405644223284.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13175691405644223284.correct : P13175691405644223284.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P13175691405644223284.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P11853306703772545858

`2*a(n-1)+3-C(n, 2)` with `a(0)=3`
-/

namespace A145070.P11853306703772545858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  2 * a (n - 1) + (3 - (Nat.choose n 2 : ℤ))

end

end A145070.P11853306703772545858

namespace A145070

/-- `2*a(n-1)+3-C(n, 2)` -/
def P11853306703772545858.Spec : Prop :=
  ∀ n, P11853306703772545858.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11853306703772545858.correct : P11853306703772545858.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P11853306703772545858.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P10033752946368229303

`floor(∑[∑[a(n-1)+a(n-1)-1]])` with `a(0)=3, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A145070.P10033752946368229303
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145070.P10033752946368229303

namespace A145070

/-- `floor(∑[∑[a(n-1)+a(n-1)-1]])` -/
def P10033752946368229303.Spec : Prop :=
  ∀ n, P10033752946368229303.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10033752946368229303.correct : P10033752946368229303.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P10033752946368229303.f2, A145070.P10033752946368229303.f1, A145070.P10033752946368229303.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P5511655561018952129

`floor(∑[∑[a(n-1)-(1-a(n-1))]])` with `a(0)=3, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A145070.P5511655561018952129
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  f2 (n - 1) - (1 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145070.P5511655561018952129

namespace A145070

/-- `floor(∑[∑[a(n-1)-(1-a(n-1))]])` -/
def P5511655561018952129.Spec : Prop :=
  ∀ n, P5511655561018952129.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5511655561018952129.correct : P5511655561018952129.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P5511655561018952129.f2, A145070.P5511655561018952129.f1, A145070.P5511655561018952129.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P12736187844951995485

`∑[a(n-1)+a(n-1)-1]+∑[n]` with `a(0)=3`
-/

namespace A145070.P12736187844951995485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A145070.P12736187844951995485

namespace A145070

/-- `∑[a(n-1)+a(n-1)-1]+∑[n]` -/
def P12736187844951995485.Spec : Prop :=
  ∀ n, P12736187844951995485.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12736187844951995485.correct : P12736187844951995485.Spec := by
  sequence_tactic Tactics.keepers_merged [A145070] [A145070.P12736187844951995485.f1, A145070.P12736187844951995485.f2, A145070.P12736187844951995485.a, A145070.P5793002769868572772.a] []

end A145070

/-! ## A145070.P5923624652499392641

`A132925(n+2)-1`
-/

namespace A145070.P5923624652499392641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132925 (n + 2) - 1

end

end A145070.P5923624652499392641

namespace A145070

/-- `A132925(n+2)-1` -/
def P5923624652499392641.Spec : Prop :=
  ∀ n, P5923624652499392641.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5923624652499392641.correct : P5923624652499392641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P5923624652499392641.a, A145070.P5793002769868572772.a] [A132925, A132925.P9107122607479651301.a]

end A145070

/-! ## A145070.P16595713196082212734

`A145071(n+1)+∑[n]`
-/

namespace A145070.P16595713196082212734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145071 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A145070.P16595713196082212734

namespace A145070

/-- `A145071(n+1)+∑[n]` -/
def P16595713196082212734.Spec : Prop :=
  ∀ n, P16595713196082212734.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16595713196082212734.correct : P16595713196082212734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P16595713196082212734.f1, A145070.P16595713196082212734.a, A145070.P5793002769868572772.a] [A145071, A145071.P13247220487925818536.a]

end A145070

/-! ## A145070.P15881614744610562179

`∑[A198633(n)+n]+n`
-/

namespace A145070.P15881614744610562179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A145070.P15881614744610562179

namespace A145070

/-- `∑[A198633(n)+n]+n` -/
def P15881614744610562179.Spec : Prop :=
  ∀ n, P15881614744610562179.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15881614744610562179.correct : P15881614744610562179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P15881614744610562179.f1, A145070.P15881614744610562179.a, A145070.P5793002769868572772.a] [A198633, A198633.P10278667875976843597.a]

end A145070

/-! ## A145070.P11617790908928306863

`A116713(n+3)-(n+2)`
-/

namespace A145070.P11617790908928306863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116713 (n + 3) - (n + 2 : ℤ)

end

end A145070.P11617790908928306863

namespace A145070

/-- `A116713(n+3)-(n+2)` -/
def P11617790908928306863.Spec : Prop :=
  ∀ n, P11617790908928306863.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11617790908928306863.correct : P11617790908928306863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P11617790908928306863.a, A145070.P5793002769868572772.a] [A116713, A116713.P1068126215312003903.a]

end A145070

/-! ## A145070.P11545981565491419329

`A335439(n+3)-(n+3)`
-/

namespace A145070.P11545981565491419329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335439 (n + 3) - (n + 3 : ℤ)

end

end A145070.P11545981565491419329

namespace A145070

/-- `A335439(n+3)-(n+3)` -/
def P11545981565491419329.Spec : Prop :=
  ∀ n, P11545981565491419329.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11545981565491419329.correct : P11545981565491419329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P11545981565491419329.a, A145070.P5793002769868572772.a] [A335439, A335439.P4908253676086851328.a]

end A145070

/-! ## A145070.P7685373811635097273

`∑[∑[A000051(n)]]+1+n`
-/

namespace A145070.P7685373811635097273
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 + (n : ℤ)

end

end A145070.P7685373811635097273

namespace A145070

/-- `∑[∑[A000051(n)]]+1+n` -/
def P7685373811635097273.Spec : Prop :=
  ∀ n, P7685373811635097273.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7685373811635097273.correct : P7685373811635097273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P7685373811635097273.f2, A145070.P7685373811635097273.f1, A145070.P7685373811635097273.a, A145070.P5793002769868572772.a] [A000051, A000051.P14067217022188782580.a]

end A145070

/-! ## A145070.P580920679151884078

`∑[A052944(n+1)]+n+1`
-/

namespace A145070.P580920679151884078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052944 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A145070.P580920679151884078

namespace A145070

/-- `∑[A052944(n+1)]+n+1` -/
def P580920679151884078.Spec : Prop :=
  ∀ n, P580920679151884078.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P580920679151884078.correct : P580920679151884078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P580920679151884078.f1, A145070.P580920679151884078.a, A145070.P5793002769868572772.a] [A052944, A052944.P8155758912192775135.a]

end A145070

/-! ## A145070.P2118794214953200427

`A095121(n+1)+∑[n+1]`
-/

namespace A145070.P2118794214953200427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A145070.P2118794214953200427

namespace A145070

/-- `A095121(n+1)+∑[n+1]` -/
def P2118794214953200427.Spec : Prop :=
  ∀ n, P2118794214953200427.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2118794214953200427.correct : P2118794214953200427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P2118794214953200427.f1, A145070.P2118794214953200427.a, A145070.P5793002769868572772.a] [A095121, A095121.P4101196610852856255.a]

end A145070

/-! ## A145070.P15349216120730603268

`∑[A132736(n+1)]+n+1`
-/

namespace A145070.P15349216120730603268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A145070.P15349216120730603268

namespace A145070

/-- `∑[A132736(n+1)]+n+1` -/
def P15349216120730603268.Spec : Prop :=
  ∀ n, P15349216120730603268.a n = A145070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15349216120730603268.correct : P15349216120730603268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A145070] [A145070.P15349216120730603268.f1, A145070.P15349216120730603268.a, A145070.P5793002769868572772.a] [A132736, A132736.P5532838372142320237.a]

end A145070

/-!
# A145071: Partial sums of A000051, starting at n=1.

The programs for A145071, the canonical program `A145071.P13247220487925818536` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145071 has offset 1).

The definition of A145071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A145071.P12519590037899713282

`ogf((3-4x)/(1-4x+5x^2-2x^3))`
-/

namespace A145071.P12519590037899713282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4] [1, -4, 5, -2] n

end

end A145071.P12519590037899713282

namespace A145071

/-- `ogf((3-4x)/(1-4x+5x^2-2x^3))` -/
def P12519590037899713282.Spec : Prop :=
  ∀ n, P12519590037899713282.a n = A145071 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12519590037899713282.correct : P12519590037899713282.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A145071, Nat.add_sub_cancel, A145071.P12519590037899713282.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A145071

/-! ## A145071.P13247220487925818536

`2^(n+2)+n+1-2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145071

/-- `2^(n+2)+n+1-2` -/
def P13247220487925818536.Spec : Prop :=
  ∀ n, P13247220487925818536.a n = A145071 (n + 1)

theorem P13247220487925818536.correct : P13247220487925818536.Spec := by
  intro n
  simp only [A145071, Nat.add_sub_cancel]

end A145071

/-! ## A145071.P14158947041040639495

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=3, a(1)=8, a(2)=17`
-/

namespace A145071.P14158947041040639495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8, 17] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A145071.P14158947041040639495

namespace A145071

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P14158947041040639495.Spec : Prop :=
  ∀ n, P14158947041040639495.a n = A145071 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P14158947041040639495.correct : P14158947041040639495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A145071, Nat.add_sub_cancel, A145071.P14158947041040639495.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A145071, Nat.add_sub_cancel, A145071.P14158947041040639495.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145071

/-! ## A145071.P16308389415358701960

`A127330(C(n+2, 2)+n+1)`
-/

namespace A145071.P16308389415358701960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127330 (Nat.choose (n + 2) 2 + (n + 1))

end

end A145071.P16308389415358701960

namespace A145071

/-- `A127330(C(n+2, 2)+n+1)` -/
def P16308389415358701960.Spec : Prop :=
  ∀ n, P16308389415358701960.a n = A145071 (n + 1)

end A145071

/-! ## A145071.P289122100350519819

`∑[or(1, 2^(1+n))]`
-/

namespace A145071.P289122100350519819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P289122100350519819

namespace A145071

/-- `∑[or(1, 2^(1+n))]` -/
def P289122100350519819.Spec : Prop :=
  ∀ n, (P289122100350519819.a n : ℤ) = A145071 (n + 1)

end A145071

/-! ## A145071.P8806922634999309988

`∑[xor(1, 2^(1+n))]`
-/

namespace A145071.P8806922634999309988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ (1 + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P8806922634999309988

namespace A145071

/-- `∑[xor(1, 2^(1+n))]` -/
def P8806922634999309988.Spec : Prop :=
  ∀ n, (P8806922634999309988.a n : ℤ) = A145071 (n + 1)

end A145071

/-! ## A145071.P357785253360885518

`∑[∑{#}[2, #^(n+1)]]`
-/

namespace A145071.P357785253360885518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), k ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P357785253360885518

namespace A145071

/-- `∑[∑{#}[2, #^(n+1)]]` -/
def P357785253360885518.Spec : Prop :=
  ∀ n, (P357785253360885518.a n : ℤ) = A145071 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P357785253360885518.correct : P357785253360885518.Spec := by
  sequence_tactic Tactics.keepers_merged [A145071] [A145071.P357785253360885518.f2, A145071.P357785253360885518.f1, A145071.P357785253360885518.a, A145071.P13247220487925818536.a] []

end A145071

/-! ## A145071.P14441062051270193957

`∑[ogf((3-4x)/(1-3x+2x^2))]`
-/

namespace A145071.P14441062051270193957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P14441062051270193957

namespace A145071

/-- `∑[ogf((3-4x)/(1-3x+2x^2))]` -/
def P14441062051270193957.Spec : Prop :=
  ∀ n, P14441062051270193957.a n = A145071 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14441062051270193957.correct : P14441062051270193957.Spec := by
  sequence_tactic Tactics.keepers_merged [A145071] [A145071.P14441062051270193957.f1, A145071.P14441062051270193957.a, A145071.P13247220487925818536.a] []

end A145071

/-! ## A145071.P1977038080017020205

`or(n, 2^(n+2))-1`
-/

namespace A145071.P1977038080017020205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (2 ^ (n + 2)) : ℤ) - 1

end

end A145071.P1977038080017020205

namespace A145071

/-- `or(n, 2^(n+2))-1` -/
def P1977038080017020205.Spec : Prop :=
  ∀ n, P1977038080017020205.a n = A145071 (n + 1)

end A145071

/-! ## A145071.P14716055315359961532

`xor(n, 2^(n+2))-1`
-/

namespace A145071.P14716055315359961532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor n (2 ^ (n + 2)) : ℤ) - 1

end

end A145071.P14716055315359961532

namespace A145071

/-- `xor(n, 2^(n+2))-1` -/
def P14716055315359961532.Spec : Prop :=
  ∀ n, P14716055315359961532.a n = A145071 (n + 1)

end A145071

/-! ## A145071.P1330990967822759803

`∑[2*a(n-1)-1]` with `a(0)=3`
-/

namespace A145071.P1330990967822759803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P1330990967822759803

namespace A145071

/-- `∑[2*a(n-1)-1]` -/
def P1330990967822759803.Spec : Prop :=
  ∀ n, P1330990967822759803.a n = A145071 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1330990967822759803.correct : P1330990967822759803.Spec := by
  sequence_tactic Tactics.keepers_merged [A145071] [A145071.P1330990967822759803.f1, A145071.P1330990967822759803.a, A145071.P13247220487925818536.a] []

end A145071

/-! ## A145071.P13606634755523915786

`∑[lcm(2, a(n-1))-1]` with `a(0)=3`
-/

namespace A145071.P13606634755523915786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  (Int.lcm 2 (f1 (n - 1)) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P13606634755523915786

namespace A145071

/-- `∑[lcm(2, a(n-1))-1]` -/
def P13606634755523915786.Spec : Prop :=
  ∀ n, P13606634755523915786.a n = A145071 (n + 1)

end A145071

/-! ## A145071.P442336297248930973

`2*a(n-1)+3-n` with `a(0)=3`
-/

namespace A145071.P442336297248930973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  2 * a (n - 1) + 3 - (n : ℤ)

end

end A145071.P442336297248930973

namespace A145071

/-- `2*a(n-1)+3-n` -/
def P442336297248930973.Spec : Prop :=
  ∀ n, P442336297248930973.a n = A145071 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P442336297248930973.correct : P442336297248930973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145071, Nat.add_sub_cancel, A145071.P442336297248930973.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145071, Nat.add_sub_cancel, A145071.P442336297248930973.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145071

/-! ## A145071.P9757149590640066438

`3-(n-2*a(n-1))` with `a(0)=3`
-/

namespace A145071.P9757149590640066438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  3 - ((n : ℤ) - 2 * a (n - 1))

end

end A145071.P9757149590640066438

namespace A145071

/-- `3-(n-2*a(n-1))` -/
def P9757149590640066438.Spec : Prop :=
  ∀ n, P9757149590640066438.a n = A145071 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P9757149590640066438.correct : P9757149590640066438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A145071, Nat.add_sub_cancel, A145071.P9757149590640066438.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A145071, Nat.add_sub_cancel, A145071.P9757149590640066438.a, A145071.P13247220487925818536.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A145071

/-! ## A145071.P16120700961032597445

`∑[a(n-1)+a(n-1)-1]` with `a(0)=3`
-/

namespace A145071.P16120700961032597445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A145071.P16120700961032597445

namespace A145071

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P16120700961032597445.Spec : Prop :=
  ∀ n, P16120700961032597445.a n = A145071 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16120700961032597445.correct : P16120700961032597445.Spec := by
  sequence_tactic Tactics.keepers_merged [A145071] [A145071.P16120700961032597445.f1, A145071.P16120700961032597445.a, A145071.P13247220487925818536.a] []

end A145071

/-!
# A145072: G.f. satisfies: A(x) = (1+y)*A(y^2) where y = x*A(x).

The programs for A145072, there is no canonical definition to state claims against.
-/

/-! ## A145072.P4162241435817169825

`A120750(A148362(n))`
-/

namespace A145072.P4162241435817169825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120750 (A148362 n).toNat

end

end A145072.P4162241435817169825

/-! ## A145072.P10123075552321637742

`A008679(11*A148392(n))`
-/

namespace A145072.P10123075552321637742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (11 * A148392 n).toNat

end

end A145072.P10123075552321637742

/-! ## A145072.P16318810963815829372

`A248227(floor(sqrt(A361280(n))))`
-/

namespace A145072.P16318810963815829372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248227 (Int.sqrt (A361280 n)).toNat

end

end A145072.P16318810963815829372

/-!
# A145073: Coefficient of x^(3^n) in Q(x)^(n+1), where Q(x) = Sum_{k>=0} (x^(3^k) + x^(2*3^k)).

The programs for A145073, there is no canonical definition to state claims against.
-/

/-! ## A145073.P18106660138347217200

`or(n+1, A047590(A132070(n)))`
-/

namespace A145073.P18106660138347217200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (A047590 (A132070 n).toNat)

end

end A145073.P18106660138347217200

/-! ## A145073.P209002307736100566

`A062298(A120911(n+1)+A093303(n))`
-/

namespace A145073.P209002307736100566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (A120911 (n + 1) + A093303 n).toNat

end

end A145073.P209002307736100566

/-!
# A145074: Coefficient of x^(4^n) in Q(x)^(n+1) where Q(x) = Sum_{k>=0} (x^(4^k) + x^(2*4^k) + x^(3*4^k)).

The programs for A145074, there is no canonical definition to state claims against.
-/

/-! ## A145074.P6564368994611555114

`A057360(A201200(n)+4)`
-/

namespace A145074.P6564368994611555114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057360 (A201200 n + 4).toNat

end

end A145074.P6564368994611555114

/-!
# A145075: Coefficient of x^(5^n) in Q(x)^(n+1), where Q(x) = Sum_{k>=0} (x^(5^k) + x^(2*5^k) + x^(3*5^k) + x^(4*5^k)).

The programs for A145075, there is no canonical definition to state claims against.
-/

/-! ## A145075.P2798514003480432864

`A189477(record[∑[A182492(n)]])`
-/

namespace A145075.P2798514003480432864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182492 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189477 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A145075.P2798514003480432864

/-!
# A145079: Length of cycle of trajectory of n described in A098282, or -1 if no cycle is ever reached.

The programs for A145079, there is no canonical definition to state claims against.
-/

/-! ## A145079.P627116284413669480

`A013679(A145078(1+n))`
-/

namespace A145079.P627116284413669480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013679 (A145078 (1 + n)).toNat

end

end A145079.P627116284413669480

/-! ## A145079.P12868347131289769209

`A098282(A145078(n+1))`
-/

namespace A145079.P12868347131289769209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098282 (A145078 (n + 1)).toNat

end

end A145079.P12868347131289769209

/-! ## A145079.P11731437237729779531

`A043277(A145078(1+n)²)`
-/

namespace A145079.P11731437237729779531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043277 (A145078 (1 + n) ^ 2).toNat

end

end A145079.P11731437237729779531

/-! ## A145079.P12309943557754348629

`A013690(A145078(1+n)-1)`
-/

namespace A145079.P12309943557754348629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013690 (A145078 (1 + n) - 1).toNat

end

end A145079.P12309943557754348629

/-! ## A145079.P12973937781539867702

`A144865(A145078(n+1)+2)`
-/

namespace A145079.P12973937781539867702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144865 (A145078 (n + 1) + 2).toNat

end

end A145079.P12973937781539867702

/-! ## A145079.P16695008611169480655

`A008952(A145078(n+1)+3)`
-/

namespace A145079.P16695008611169480655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 (A145078 (n + 1) + 3).toNat

end

end A145079.P16695008611169480655

/-! ## A145079.P14250394179410347050

`A124832(lcm(2, A145078(n+1)))`
-/

namespace A145079.P14250394179410347050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124832 (Int.lcm 2 (A145078 (n + 1)))

end

end A145079.P14250394179410347050

/-! ## A145079.P349354982160263896

`A004070(or(4, A145078(n+1)))`
-/

namespace A145079.P349354982160263896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004070 (Int.lor 4 (A145078 (n + 1))).toNat

end

end A145079.P349354982160263896

/-! ## A145079.P2177093507735421533

`A010783(xor(3, A145078(n+1)))`
-/

namespace A145079.P2177093507735421533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010783 (Int.xor 3 (A145078 (n + 1))).toNat

end

end A145079.P2177093507735421533

/-!
# A145081: Row 1 of square table A145080; also equals row 1 of square table A145085.

The programs for A145081, there is no canonical definition to state claims against.
-/

/-! ## A145081.P7544113094891734551

`A145080(∑[n]+n)`
-/

namespace A145081.P7544113094891734551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A145081.P7544113094891734551

/-! ## A145081.P927686111256921625

`A145085(∑[n+2]-1)`
-/

namespace A145081.P927686111256921625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145085 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A145081.P927686111256921625

/-!
# A145082: Row 2 of square table A145080.

The programs for A145082, there is no canonical definition to state claims against.
-/

/-! ## A145082.P16516836359240550560

`A145080(∑[n+2]-1)`
-/

namespace A145082.P16516836359240550560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A145082.P16516836359240550560

/-! ## A145082.P18019509426680681750

`record[A145080(A099375(n)+n)]`
-/

namespace A145082.P18019509426680681750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (A099375 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145082.P18019509426680681750

/-! ## A145082.P10112789746878350415

`record[and(A145080(n), A185018(n))]`
-/

namespace A145082.P10112789746878350415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A145080 n) (A185018 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145082.P10112789746878350415

/-! ## A145082.P2245322103129236018

`record[A145080(n+1)*A185018(n)]`
-/

namespace A145082.P2245322103129236018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (n + 1) * A185018 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145082.P2245322103129236018

/-! ## A145082.P18259516638782814203

`record[A145080(n)/A145080(n+2)]`
-/

namespace A145082.P18259516638782814203
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145080 n : ℚ) / (A145080 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145082.P18259516638782814203

/-!
# A145083: Row 3 of square table A145080.

The programs for A145083, there is no canonical definition to state claims against.
-/

/-! ## A145083.P16936754395954977804

`A145080(∑[3+n])`
-/

namespace A145083.P16936754395954977804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145083.P16936754395954977804

/-! ## A145083.P14693248416789664667

`record[A073424(n+3)*A145080(n)]`
-/

namespace A145083.P14693248416789664667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 (n + 3) * A145080 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145083.P14693248416789664667

/-! ## A145083.P16211044821584857259

`record[A145080(n)/A145080(n+3)]`
-/

namespace A145083.P16211044821584857259
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145080 n : ℚ) / (A145080 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145083.P16211044821584857259

/-!
# A145084: Row 4 of square table A145080.

The programs for A145084, there is no canonical definition to state claims against.
-/

/-! ## A145084.P15614777234006066895

`A145080(∑[n+4]+2)`
-/

namespace A145084.P15614777234006066895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145080 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A145084.P15614777234006066895

/-! ## A145084.P7819073785829348797

`record[and(A145080(n), A185018(n+2))]`
-/

namespace A145084.P7819073785829348797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A145080 n) (A185018 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A145084.P7819073785829348797

/-!
# A145086: Row 0 of square table A145085.

The programs for A145086, there is no canonical definition to state claims against.
-/

/-! ## A145086.P17553107231064819294

`A145085(∑[n]+n)`
-/

namespace A145086.P17553107231064819294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145085 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A145086.P17553107231064819294

/-! ## A145086.P15185461445512662432

`A354361(A082938(n+1))`
-/

namespace A145086.P15185461445512662432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354361 (A082938 (n + 1)).toNat

end

end A145086.P15185461445512662432

/-!
# A145087: Row 2 of square table A145085.

The programs for A145087, there is no canonical definition to state claims against.
-/

/-! ## A145087.P15934676878616317105

`A145085(∑[n+3])`
-/

namespace A145087.P15934676878616317105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145085 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A145087.P15934676878616317105

/-!
# A145088: Row 3 of square table A145085.

The programs for A145088, there is no canonical definition to state claims against.
-/

/-! ## A145088.P8114749531118573479

`A145085(∑[n+4]+2)`
-/

namespace A145088.P8114749531118573479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145085 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A145088.P8114749531118573479

/-!
# A145089: Row 4 of square table A145085.

The programs for A145089, there is no canonical definition to state claims against.
-/

/-! ## A145089.P569564392146019873

`A145085(A052905(n+2))`
-/

namespace A145089.P569564392146019873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145085 (A052905 (n + 2)).toNat

end

end A145089.P569564392146019873

/-!
# A145090: G.f. satisfies: A(x) = A(y^2)/(1-y) where y = x*A(x).

The programs for A145090, there is no canonical definition to state claims against.
-/

/-! ## A145090.P13299445223666401987

`A008615(2*A192856(n))`
-/

namespace A145090.P13299445223666401987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (2 * A192856 n).toNat

end

end A145090.P13299445223666401987

/-! ## A145090.P18384626977092766592

`A289497(A137635(n))+floor(n/2)`
-/

namespace A145090.P18384626977092766592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289497 (A137635 n).toNat + ⌊(n : ℚ) / 2⌋

end

end A145090.P18384626977092766592

/-! ## A145090.P14886986592968132070

`A326329(n)+A008615(A150743(n))`
-/

namespace A145090.P14886986592968132070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326329 n + A008615 (A150743 n).toNat

end

end A145090.P14886986592968132070

/-!
# A145091: a(n) = n if n is a term of A301776, otherwise a(n) = 0.

The programs for A145091, the canonical program `A145091.P4026160424652438554` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145091 has offset 1).

The definition of A145091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145091.P4026160424652438554

`char[floor(3^(n/3))]*∑{p}[n+1, C(#, n)]`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A145091

/-- `char[floor(3^(n/3))]*∑{p}[n+1, C(#, n)]` -/
def P4026160424652438554.Spec : Prop :=
  ∀ n, (P4026160424652438554.a n : ℤ) = A145091 (n + 1)

theorem P4026160424652438554.correct : P4026160424652438554.Spec := by
  intro n
  simp only [A145091, Nat.add_sub_cancel]

end A145091

/-!
# A145094: Coefficients in expansion of Eisenstein series q*E'_4.

The programs for A145094, the canonical program `A145094.P15187296884426791891` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145094 has offset 1).

The definition of A145094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145094.P10082429063498939016

`(1+n)*A004009(1+n)`
-/

namespace A145094.P10082429063498939016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A004009 (1 + n)

end

end A145094.P10082429063498939016

namespace A145094

/-- `(1+n)*A004009(1+n)` -/
def P10082429063498939016.Spec : Prop :=
  ∀ n, P10082429063498939016.a n = A145094 (n + 1)

end A145094

/-! ## A145094.P12746805442500597582

`(n+1)/∏[A004009(n)/A004009(n+1)]`
-/

namespace A145094.P12746805442500597582
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004009 n : ℚ) / (A004009 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A145094.P12746805442500597582

namespace A145094

/-- `(n+1)/∏[A004009(n)/A004009(n+1)]` -/
def P12746805442500597582.Spec : Prop :=
  ∀ n, P12746805442500597582.a n = (A145094 (n + 1) : ℚ)

end A145094

/-! ## A145094.P898518295813681937

`(1+n)*Δ[A046948(n)]`
-/

namespace A145094.P898518295813681937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046948 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (f1 (n + 1) - f1 n)

end

end A145094.P898518295813681937

namespace A145094

/-- `(1+n)*Δ[A046948(n)]` -/
def P898518295813681937.Spec : Prop :=
  ∀ n, P898518295813681937.a n = A145094 (n + 1)

end A145094

/-! ## A145094.P15187296884426791891

`5*6*8*A281372(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145094

/-- `5*6*8*A281372(n+1)` -/
def P15187296884426791891.Spec : Prop :=
  ∀ n, P15187296884426791891.a n = A145094 (n + 1)

theorem P15187296884426791891.correct : P15187296884426791891.Spec := by
  intro n
  simp only [A145094, Nat.add_sub_cancel]

end A145094

/-! ## A145094.P13168160306847462422

`A004009(A008619(2*n))*A008619(2*n)`
-/

namespace A145094.P13168160306847462422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004009 (A008619 (2 * n)).toNat * A008619 (2 * n)

end

end A145094.P13168160306847462422

namespace A145094

/-- `A004009(A008619(2*n))*A008619(2*n)` -/
def P13168160306847462422.Spec : Prop :=
  ∀ n, P13168160306847462422.a n = A145094 (n + 1)

end A145094

/-! ## A145094.P4129656640505334172

`A004009(A008611(3*n))*A008611(3*n)`
-/

namespace A145094.P4129656640505334172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004009 (A008611 (3 * n)).toNat * A008611 (3 * n)

end

end A145094.P4129656640505334172

namespace A145094

/-- `A004009(A008611(3*n))*A008611(3*n)` -/
def P4129656640505334172.Spec : Prop :=
  ∀ n, P4129656640505334172.a n = A145094 (n + 1)

end A145094

/-! ## A145094.P9364546046477831635

`A004009(A008620(3*n))*A008620(3*n)`
-/

namespace A145094.P9364546046477831635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004009 (A008620 (3 * n)).toNat * A008620 (3 * n)

end

end A145094.P9364546046477831635

namespace A145094

/-- `A004009(A008620(3*n))*A008620(3*n)` -/
def P9364546046477831635.Spec : Prop :=
  ∀ n, P9364546046477831635.a n = A145094 (n + 1)

end A145094

/-! ## A145094.P16045642013866633782

`(n+1)*A072839(3*6*(n+1))`
-/

namespace A145094.P16045642013866633782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A072839 (3 * (6 * (n + 1)))

end

end A145094.P16045642013866633782

namespace A145094

/-- `(n+1)*A072839(3*6*(n+1))` -/
def P16045642013866633782.Spec : Prop :=
  ∀ n, P16045642013866633782.a n = A145094 (n + 1)

end A145094

/-!
# A145095: Coefficients in expansion of Eisenstein series -q*E'_6.

The programs for A145095, the canonical program `A145095.P3869338394449944261` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145095 has offset 1).

The definition of A145095 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A282050, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A145095.P3869338394449944261

`504*A282050(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145095

/-- `504*A282050(n+1)` -/
def P3869338394449944261.Spec : Prop :=
  ∀ n, P3869338394449944261.a n = A145095 (n + 1)

theorem P3869338394449944261.correct : P3869338394449944261.Spec := by
  intro n
  simp only [A145095, Nat.add_sub_cancel]

end A145095

/-! ## A145095.P9254231339806963711

`abs((n+1)*A013973(n+1))`
-/

namespace A145095.P9254231339806963711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) * A013973 (n + 1)|

end

end A145095.P9254231339806963711

namespace A145095

/-- `abs((n+1)*A013973(n+1))` -/
def P9254231339806963711.Spec : Prop :=
  ∀ n, P9254231339806963711.a n = A145095 (n + 1)

end A145095

/-! ## A145095.P7217690441957482656

`-((n+1)*A013973(A000027(n+1)))`
-/

namespace A145095.P7217690441957482656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n + 1 : ℤ) * A013973 (A000027 (n + 1)).toNat)

end

end A145095.P7217690441957482656

namespace A145095

/-- `-((n+1)*A013973(A000027(n+1)))` -/
def P7217690441957482656.Spec : Prop :=
  ∀ n, P7217690441957482656.a n = A145095 (n + 1)

end A145095

/-! ## A145095.P5043041653748161556

`(1-A000027(n+2))*A013973(n+1)`
-/

namespace A145095.P5043041653748161556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000027 (n + 2)) * A013973 (n + 1)

end

end A145095.P5043041653748161556

namespace A145095

/-- `(1-A000027(n+2))*A013973(n+1)` -/
def P5043041653748161556.Spec : Prop :=
  ∀ n, P5043041653748161556.a n = A145095 (n + 1)

end A145095

/-! ## A145095.P15884495616032080084

`A013973(n+1)/A006352(n+1)*A076835(n+1)`
-/

namespace A145095.P15884495616032080084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013973 (n + 1) : ℚ) / (A006352 (n + 1) : ℚ) * (A076835 (n + 1) : ℚ)

end

end A145095.P15884495616032080084

namespace A145095

/-- `A013973(n+1)/A006352(n+1)*A076835(n+1)` -/
def P15884495616032080084.Spec : Prop :=
  ∀ n, P15884495616032080084.a n = (A145095 (n + 1) : ℚ)

end A145095

/-! ## A145095.P7080918465096619575

`(2-A028310(n+3))*A013973(n+1)`
-/

namespace A145095.P7080918465096619575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A028310 (n + 3)) * A013973 (n + 1)

end

end A145095.P7080918465096619575

namespace A145095

/-- `(2-A028310(n+3))*A013973(n+1)` -/
def P7080918465096619575.Spec : Prop :=
  ∀ n, P7080918465096619575.a n = A145095 (n + 1)

end A145095

/-! ## A145095.P13382586667368934694

`A013973(n+1)*A130472(2*n+1)`
-/

namespace A145095.P13382586667368934694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013973 (n + 1) * A130472 (2 * n + 1)

end

end A145095.P13382586667368934694

namespace A145095

/-- `A013973(n+1)*A130472(2*n+1)` -/
def P13382586667368934694.Spec : Prop :=
  ∀ n, P13382586667368934694.a n = A145095 (n + 1)

end A145095

/-! ## A145095.P11787734689778218697

`(n-A001650((n+1)²))*A013973(n+1)`
-/

namespace A145095.P11787734689778218697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A001650 ((n + 1) ^ 2)) * A013973 (n + 1)

end

end A145095.P11787734689778218697

namespace A145095

/-- `(n-A001650((n+1)²))*A013973(n+1)` -/
def P11787734689778218697.Spec : Prop :=
  ∀ n, P11787734689778218697.a n = A145095 (n + 1)

end A145095

/-!
# A145096: Primes of the form 4*k^2 - 38*k + 131.

The programs for A145096, the canonical program `A145096.P17770612496946774651` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145096 has offset 1).

The definition of A145096 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145096.P17770612496946774651

`p?[A060566(2*n+30)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A145096

/-- `p?[A060566(2*n+30)]` -/
def P17770612496946774651.Spec : Prop :=
  ∀ n, P17770612496946774651.a n = A145096 (n + 1)

theorem P17770612496946774651.correct : P17770612496946774651.Spec := by
  intro n
  simp only [A145096, Nat.add_sub_cancel]

end A145096

/-! ## A145096.P14509163124946371684

`A279241(n+16)`
-/

namespace A145096.P14509163124946371684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279241 (n + 16)

end

end A145096.P14509163124946371684

namespace A145096

/-- `A279241(n+16)` -/
def P14509163124946371684.Spec : Prop :=
  ∀ n, P14509163124946371684.a n = A145096 (n + 1)

end A145096

/-!
# A145097: a(n) is the largest proper divisor of the Mersenne composite A065341(n).

The programs for A145097, there is no canonical definition to state claims against.
-/

/-! ## A145097.P7499984500895140678

`A065341(n+1)/A136030(n+1)`
-/

namespace A145097.P7499984500895140678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065341 (n + 1) : ℚ) / (A136030 (n + 1) : ℚ)

end

end A145097.P7499984500895140678

/-! ## A145097.P12840204441861172082

`record[A131952(n+1)]/A136030(n+1)`
-/

namespace A145097.P12840204441861172082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131952 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A136030 (n + 1) : ℚ)

end

end A145097.P12840204441861172082

/-! ## A145097.P14301601909710848366

`A065341(n+1)/A049479(A054723(n+1))`
-/

namespace A145097.P14301601909710848366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065341 (n + 1) : ℚ) / (A049479 (A054723 (n + 1)).toNat : ℚ)

end

end A145097.P14301601909710848366

/-! ## A145097.P2153079856510939960

`A000225(A054723(n+1))/A136030(n+1)`
-/

namespace A145097.P2153079856510939960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 (A054723 (n + 1)).toNat : ℚ) / (A136030 (n + 1) : ℚ)

end

end A145097.P2153079856510939960

/-! ## A145097.P5349574569994612239

`A001348(A135980(n+1))/A136030(n+1)`
-/

namespace A145097.P5349574569994612239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001348 (A135980 (n + 1)).toNat : ℚ) / (A136030 (n + 1) : ℚ)

end

end A145097.P5349574569994612239

/-!
# A145099: a(n) = 1 if the largest proper divisor of Mersenne composite A145097(n) is prime and a(n) = 0 in opposite case.

The programs for A145099, the canonical program `A145099.P1141554313569048508` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A145099 has offset 1).

The definition of A145099 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 183 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A145099.P1141554313569048508

`C(2, A135975(1+n))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A145099

/-- `C(2, A135975(1+n))` -/
def P1141554313569048508.Spec : Prop :=
  ∀ n, (P1141554313569048508.a n : ℤ) = A145099 (n + 1)

theorem P1141554313569048508.correct : P1141554313569048508.Spec := by
  intro n
  simp only [A145099, Nat.add_sub_cancel]

end A145099

/-! ## A145099.P4943637322493631708

`C(2, A046051(A054723(1+n)))`
-/

namespace A145099.P4943637322493631708
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A046051 (A054723 (1 + n)).toNat).toNat

end

end A145099.P4943637322493631708

namespace A145099

/-- `C(2, A046051(A054723(1+n)))` -/
def P4943637322493631708.Spec : Prop :=
  ∀ n, (P4943637322493631708.a n : ℤ) = A145099 (n + 1)

end A145099

/-! ## A145099.P1765899686033475346

`C(2, A088863(A135980(1+n)))`
-/

namespace A145099.P1765899686033475346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A088863 (A135980 (1 + n)).toNat).toNat

end

end A145099.P1765899686033475346

namespace A145099

/-- `C(2, A088863(A135980(1+n)))` -/
def P1765899686033475346.Spec : Prop :=
  ∀ n, (P1765899686033475346.a n : ℤ) = A145099 (n + 1)

end A145099

/-! ## A145099.P16172985645522905679

`A058026(row(A135975(n+1))!)`
-/

namespace A145099.P16172985645522905679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058026 (Nat.factorial (SequenceMachineLib.triRow (A135975 (n + 1)).toNat))

end

end A145099.P16172985645522905679

namespace A145099

/-- `A058026(row(A135975(n+1))!)` -/
def P16172985645522905679.Spec : Prop :=
  ∀ n, P16172985645522905679.a n = A145099 (n + 1)

end A145099

/-! ## A145099.P1893452850442070439

`col(A245334(row(A135975(n+1))))`
-/

namespace A145099.P1893452850442070439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A245334 (SequenceMachineLib.triRow (A135975 (n + 1)).toNat)).toNat

end

end A145099.P1893452850442070439

namespace A145099

/-- `col(A245334(row(A135975(n+1))))` -/
def P1893452850442070439.Spec : Prop :=
  ∀ n, (P1893452850442070439.a n : ℤ) = A145099 (n + 1)

end A145099

/-! ## A145099.P8912699171285879724

`A204814(row(A135975(n+1))+1)`
-/

namespace A145099.P8912699171285879724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204814 (SequenceMachineLib.triRow (A135975 (n + 1)).toNat + 1)

end

end A145099.P8912699171285879724

namespace A145099

/-- `A204814(row(A135975(n+1))+1)` -/
def P8912699171285879724.Spec : Prop :=
  ∀ n, P8912699171285879724.a n = A145099 (n + 1)

end A145099

/-! ## A145099.P15044871297263703714

`A054973(row(A135975(n+1))²²)`
-/

namespace A145099.P15044871297263703714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054973 ((SequenceMachineLib.triRow (A135975 (n + 1)).toNat ^ 2) ^ 2)

end

end A145099.P15044871297263703714

namespace A145099

/-- `A054973(row(A135975(n+1))²²)` -/
def P15044871297263703714.Spec : Prop :=
  ∀ n, P15044871297263703714.a n = A145099 (n + 1)

end A145099

/-! ## A145099.P10877705826016614559

`C(2, A046800(or(1, A054723(n+1))))`
-/

namespace A145099.P10877705826016614559
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A046800 (Int.lor 1 (A054723 (n + 1))).toNat).toNat

end

end A145099.P10877705826016614559

namespace A145099

/-- `C(2, A046800(or(1, A054723(n+1))))` -/
def P10877705826016614559.Spec : Prop :=
  ∀ n, (P10877705826016614559.a n : ℤ) = A145099 (n + 1)

end A145099

/-! ## A145099.P14309338064032592584

`C(2, A086251(or(1, A054723(n+1))))`
-/

namespace A145099.P14309338064032592584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A086251 (Int.lor 1 (A054723 (n + 1))).toNat).toNat

end

end A145099.P14309338064032592584

namespace A145099

/-- `C(2, A086251(or(1, A054723(n+1))))` -/
def P14309338064032592584.Spec : Prop :=
  ∀ n, (P14309338064032592584.a n : ℤ) = A145099 (n + 1)

end A145099

/-! ## A145099.P10244725426935849381

`floor(A000123(n)^(2-A135975(n+1)))`
-/

namespace A145099.P10244725426935849381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000123 n : ℚ) ^ (2 - A135975 (n + 1) : ℤ)⌋

end

end A145099.P10244725426935849381

namespace A145099

/-- `floor(A000123(n)^(2-A135975(n+1)))` -/
def P10244725426935849381.Spec : Prop :=
  ∀ n, P10244725426935849381.a n = A145099 (n + 1)

end A145099

/-! ## A145099.P13216843702078546514

`floor(A000010(n+1)^(2-A135975(n+1)))`
-/

namespace A145099.P13216843702078546514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000010 (n + 1) : ℚ) ^ (2 - A135975 (n + 1) : ℤ)⌋

end

end A145099.P13216843702078546514

namespace A145099

/-- `floor(A000010(n+1)^(2-A135975(n+1)))` -/
def P13216843702078546514.Spec : Prop :=
  ∀ n, P13216843702078546514.a n = A145099 (n + 1)

end A145099

/-! ## A145099.P16847783562672643385

`floor(A000040(n+1)^(2-A135975(n+1)))`
-/

namespace A145099.P16847783562672643385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) : ℚ) ^ (2 - A135975 (n + 1) : ℤ)⌋

end

end A145099.P16847783562672643385

namespace A145099

/-- `floor(A000040(n+1)^(2-A135975(n+1)))` -/
def P16847783562672643385.Spec : Prop :=
  ∀ n, P16847783562672643385.a n = A145099 (n + 1)

end A145099

