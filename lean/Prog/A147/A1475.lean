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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A147500: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147500, there is no canonical definition to state claims against.
-/

/-! ## A147500.P8733236918914047862

`A147502(2*(n+2))`
-/

namespace A147500.P8733236918914047862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147502 (2 * (n + 2))

end

end A147500.P8733236918914047862

/-! ## A147500.P1966259362462006604

`∏{d}[A144396(n+1), A147502(#)]`
-/

namespace A147500.P1966259362462006604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A147502 d

end

end A147500.P1966259362462006604

/-!
# A147501: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147501, there is no canonical definition to state claims against.
-/

/-! ## A147501.P1025077709202986562

`A147335(A077168(n)+1)`
-/

namespace A147501.P1025077709202986562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147335 (A077168 n + 1).toNat

end

end A147501.P1025077709202986562

/-!
# A147502: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147502, there is no canonical definition to state claims against.
-/

/-! ## A147502.P6611329566159842819

`A147500(∑[char[2*(char[1]+n)]])`
-/

namespace A147502.P6611329566159842819
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((if ∃ j, f3 j = n then 1 else 0) + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147500 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147502.P6611329566159842819

/-! ## A147502.P761063932687868924

`A117923(A147433(n+1))`
-/

namespace A147502.P761063932687868924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117923 (A147433 (n + 1)).toNat

end

end A147502.P761063932687868924

/-! ## A147502.P7412760827445053570

`A012265(5*A147252(n+1))`
-/

namespace A147502.P7412760827445053570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (5 * A147252 (n + 1)).toNat

end

end A147502.P7412760827445053570

/-! ## A147502.P1330789782713223282

`A147266(n+1)+1-A316530(A147252(n+1))`
-/

namespace A147502.P1330789782713223282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147266 (n + 1) + 1 - A316530 (A147252 (n + 1)).toNat

end

end A147502.P1330789782713223282

/-! ## A147502.P11479975774549572837

`1-(A194982(A147449(n+1))-A147266(n+1))`
-/

namespace A147502.P11479975774549572837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A194982 (A147449 (n + 1)).toNat - A147266 (n + 1))

end

end A147502.P11479975774549572837

/-!
# A147503: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147503, there is no canonical definition to state claims against.
-/

/-! ## A147503.P18370150882009072961

`A028310(A147479(n+1)%A147523(n+1)-A055277(n+1))`
-/

namespace A147503.P18370150882009072961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.tmod (A147479 (n + 1)) (A147523 (n + 1)) - A055277 (n + 1)).toNat

end

end A147503.P18370150882009072961

/-!
# A147504: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 1110-0110-0111 pattern in any orientation.

The programs for A147504, there is no canonical definition to state claims against.
-/

/-! ## A147504.P15148107413146412185

`A233764(A351707(n))`
-/

namespace A147504.P15148107413146412185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233764 (A351707 n).toNat

end

end A147504.P15148107413146412185

/-! ## A147504.P3411359800555064886

`A054900(A283842(n))+1`
-/

namespace A147504.P3411359800555064886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054900 (A283842 n).toNat + 1

end

end A147504.P3411359800555064886

/-! ## A147504.P10312175134092393085

`or(1, A059995(A242781(n)))`
-/

namespace A147504.P10312175134092393085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A059995 (A242781 n).toNat)

end

end A147504.P10312175134092393085

/-!
# A147505: Number of n X n binary arrays with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147505, there is no canonical definition to state claims against.
-/

/-! ## A147505.P90657985971061171

`A147507(2*(n+2))`
-/

namespace A147505.P90657985971061171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147507 (2 * (n + 2))

end

end A147505.P90657985971061171

/-! ## A147505.P2759232375181545618

`∏{d}[A144396(n+1), A147507(#)]`
-/

namespace A147505.P2759232375181545618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A147507 d

end

end A147505.P2759232375181545618

/-!
# A147506: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147506, there is no canonical definition to state claims against.
-/

/-! ## A147506.P11896511899103856111

`or(A117535(A159773(n+1)), A146576(n+1))`
-/

namespace A147506.P11896511899103856111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A117535 (A159773 (n + 1)).toNat) (A146576 (n + 1))

end

end A147506.P11896511899103856111

/-! ## A147506.P2213475283429587249

`A029931(A336023(n)²)`
-/

namespace A147506.P2213475283429587249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A336023 n ^ 2).toNat

end

end A147506.P2213475283429587249

/-! ## A147506.P16022075858081411871

`A133831(A216958(n+1))`
-/

namespace A147506.P16022075858081411871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133831 (A216958 (n + 1)).toNat

end

end A147506.P16022075858081411871

/-! ## A147506.P11743002835230736004

`A320313(A034066(n))+1`
-/

namespace A147506.P11743002835230736004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320313 (A034066 n).toNat + 1

end

end A147506.P11743002835230736004

/-!
# A147507: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147507, there is no canonical definition to state claims against.
-/

/-! ## A147507.P14670511006214706689

`A145101(A146043(n+1))`
-/

namespace A147507.P14670511006214706689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145101 (A146043 (n + 1)).toNat

end

end A147507.P14670511006214706689

/-! ## A147507.P8941390147027496358

`A166087(A147249(n+1))`
-/

namespace A147507.P8941390147027496358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166087 (A147249 (n + 1)).toNat

end

end A147507.P8941390147027496358

/-! ## A147507.P10909814293822573298

`A316265(A147378(n+1))`
-/

namespace A147507.P10909814293822573298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316265 (A147378 (n + 1)).toNat

end

end A147507.P10909814293822573298

/-! ## A147507.P87048026359765301

`A320055(A147187(n+1))`
-/

namespace A147507.P87048026359765301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320055 (A147187 (n + 1)).toNat

end

end A147507.P87048026359765301

/-!
# A147508: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147508, there is no canonical definition to state claims against.
-/

/-! ## A147508.P1824980110243234032

`A147510(2*(n+2))`
-/

namespace A147508.P1824980110243234032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147510 (2 * (n + 2))

end

end A147508.P1824980110243234032

/-! ## A147508.P1358502409312855141

`∏{d}[A144396(n+1), A147510(#)]`
-/

namespace A147508.P1358502409312855141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A147510 d

end

end A147508.P1358502409312855141

/-! ## A147508.P11700246714168905380

`A162235(A054357(n))`
-/

namespace A147508.P11700246714168905380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162235 (A054357 n).toNat

end

end A147508.P11700246714168905380

/-! ## A147508.P9492996126820505392

`A274933(A007021(n+4))`
-/

namespace A147508.P9492996126820505392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274933 (A007021 (n + 4)).toNat

end

end A147508.P9492996126820505392

/-!
# A147510: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147510, there is no canonical definition to state claims against.
-/

/-! ## A147510.P4027235326836869535

`A347179(round(A146370(n+1)/2))`
-/

namespace A147510.P4027235326836869535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347179 (SequenceMachineLib.roundAway ((A146370 (n + 1) : ℚ) / 2)).toNat

end

end A147510.P4027235326836869535

/-! ## A147510.P11630589057545235441

`A290966(A147190(n+1))-A360676(A146876(n+1))`
-/

namespace A147510.P11630589057545235441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290966 (A147190 (n + 1)).toNat - A360676 (A146876 (n + 1)).toNat

end

end A147510.P11630589057545235441

/-! ## A147510.P10123124711601508711

`A290966(A147190(n+1))-A360676(A147032(n+1))`
-/

namespace A147510.P10123124711601508711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290966 (A147190 (n + 1)).toNat - A360676 (A147032 (n + 1)).toNat

end

end A147510.P10123124711601508711

/-! ## A147510.P12648592558234147442

`A290966(A147190(n+1))-A360676(A147048(n+1))`
-/

namespace A147510.P12648592558234147442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290966 (A147190 (n + 1)).toNat - A360676 (A147048 (n + 1)).toNat

end

end A147510.P12648592558234147442

/-!
# A147511: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 11110-01111 pattern in any orientation.

The programs for A147511, there is no canonical definition to state claims against.
-/

/-! ## A147511.P7200732729077399892

`A115511(A123526(n+2))`
-/

namespace A147511.P7200732729077399892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115511 (A123526 (n + 2)).toNat

end

end A147511.P7200732729077399892

/-! ## A147511.P17159355379915491059

`A308167(A060455(n))+A060455(n)`
-/

namespace A147511.P17159355379915491059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308167 (A060455 n).toNat + A060455 n

end

end A147511.P17159355379915491059

/-! ## A147511.P7925146969004716876

`or(A097325(A000108(n)), A123526(n+2))`
-/

namespace A147511.P7925146969004716876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A097325 (A000108 n).toNat) (A123526 (n + 2))

end

end A147511.P7925146969004716876

/-! ## A147511.P706869554029299162

`or(A080843(A181153(n)), A123526(n+2))`
-/

namespace A147511.P706869554029299162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A080843 (A181153 n).toNat) (A123526 (n + 2))

end

end A147511.P706869554029299162

/-! ## A147511.P5044415794650459347

`A210717(A008304(n+1))+A123526(n+2)`
-/

namespace A147511.P5044415794650459347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210717 (A008304 (n + 1)).toNat + A123526 (n + 2)

end

end A147511.P5044415794650459347

/-!
# A147513: Numbers such that the n-th and (n+1)st terms are the successors of prime numbers and primes themselves and n+1 > n.

The programs for A147513, there is no canonical definition to state claims against.
-/

/-! ## A147513.P7025425032715071611

`record[p?[xor(n, ceil(n/6))]]`
-/

namespace A147513.P7025425032715071611
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ⌈(n : ℚ) / 6⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147513.P7025425032715071611

/-! ## A147513.P5375594310360062156

`or(1, ∑[gcd(n, ∑[n])+1]+1)`
-/

namespace A147513.P5375594310360062156
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A147513.P5375594310360062156

/-! ## A147513.P2114363665578449276

`∑[a(n-2)+2]` with `a(0)=3, a(1)=2, a(2)=2, a(3)=4, a(4)=2`
-/

namespace A147513.P2114363665578449276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 2, 4, 2] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147513.P2114363665578449276

/-! ## A147513.P6478115998869333869

`A362527(2+n)`
-/

namespace A147513.P6478115998869333869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362527 (2 + n)

end

end A147513.P6478115998869333869

/-!
# A147515: Numbers n with property that (2n)^4+3 is prime.

The programs for A147515, there is no canonical definition to state claims against.
-/

/-! ## A147515.P18427230117335942543

`A125259(n+1)/2`
-/

namespace A147515.P18427230117335942543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125259 (n + 1) : ℚ) / 2

end

end A147515.P18427230117335942543

/-! ## A147515.P18438905291415995168

`floor(sqrt(sqrt(A182344(1+n)))/2)`
-/

namespace A147515.P18438905291415995168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A182344 (1 + n) : ℝ)) / 2⌋

end

end A147515.P18438905291415995168

/-! ## A147515.P12602403185128653140

`A001281(A125259(1+n))`
-/

namespace A147515.P12602403185128653140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A125259 (1 + n)).toNat

end

end A147515.P12602403185128653140

/-! ## A147515.P1443032314499746854

`A025480(A125259(n+1))`
-/

namespace A147515.P1443032314499746854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A125259 (n + 1)).toNat

end

end A147515.P1443032314499746854

/-! ## A147515.P3647372779331897374

`A004524(A125259(n+1)+1)`
-/

namespace A147515.P3647372779331897374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A125259 (n + 1) + 1).toNat

end

end A147515.P3647372779331897374

/-! ## A147515.P8526177526758269775

`A004526(A125259(n+1)+1)`
-/

namespace A147515.P8526177526758269775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A125259 (n + 1) + 1).toNat

end

end A147515.P8526177526758269775

/-! ## A147515.P8845875401518205185

`A028242(A125259(n+1)+1)`
-/

namespace A147515.P8845875401518205185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A125259 (n + 1) + 1).toNat

end

end A147515.P8845875401518205185

/-! ## A147515.P10616886506066473616

`A026741(A125259(n+1)+2)-1`
-/

namespace A147515.P10616886506066473616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A125259 (n + 1) + 2).toNat - 1

end

end A147515.P10616886506066473616

/-! ## A147515.P4916126962346897840

`A026741(A125259(n+1)%A145202(n+1))`
-/

namespace A147515.P4916126962346897840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.tmod (A125259 (n + 1)) (A145202 (n + 1))).toNat

end

end A147515.P4916126962346897840

/-! ## A147515.P4962580937355270937

`A188134(2*A125259(n+1))`
-/

namespace A147515.P4962580937355270937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (2 * A125259 (n + 1)).toNat

end

end A147515.P4962580937355270937

/-! ## A147515.P9490968796903121364

`A076309(5*A125259(n+1))`
-/

namespace A147515.P9490968796903121364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (5 * A125259 (n + 1)).toNat

end

end A147515.P9490968796903121364

/-!
# A147516: List giving least odd integer of each prime signature.

The programs for A147516, there is no canonical definition to state claims against.
-/

/-! ## A147516.P2443452940603004648

`∩[A097273(n+1), A364561(n+1)]`
-/

namespace A147516.P2443452940603004648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147516.P2443452940603004648

/-! ## A147516.P15296048060234637341

`∩[A097273(n+1), A305409(n+1)]`
-/

namespace A147516.P15296048060234637341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305409 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147516.P15296048060234637341

/-! ## A147516.P3202557347902847103

`∩[2*n+1, A097273(n+1)]`
-/

namespace A147516.P3202557347902847103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147516.P3202557347902847103

/-! ## A147516.P5751928713806310580

`record[A000265(A097273(n+1))]`
-/

namespace A147516.P5751928713806310580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A097273 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147516.P5751928713806310580

/-! ## A147516.P17628947425952005650

`∩[A097273(n+1), A356845(n+1)]`
-/

namespace A147516.P17628947425952005650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147516.P17628947425952005650

/-! ## A147516.P15402326522542134930

`record[A097272(2*n+1)]`
-/

namespace A147516.P15402326522542134930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097272 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147516.P15402326522542134930

/-! ## A147516.P13425028706947676631

`record[A003961(A278223(n+1))]`
-/

namespace A147516.P13425028706947676631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A278223 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147516.P13425028706947676631

/-! ## A147516.P14821451849273607848

`record[A003961(A336158(n+1))]`
-/

namespace A147516.P14821451849273607848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A336158 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147516.P14821451849273607848

/-!
# A147517: Number of pairs of primes p < q such that (p+q)/2 = A002110(n), the n-th primorial.

The programs for A147517, the canonical program `A147517.P5188286717803758743` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147517 has offset 1).

The definition of A147517 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002375, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A147517.P5188286717803758743

`A002375(A002110(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A147517

/-- `A002375(A002110(n+1))` -/
def P5188286717803758743.Spec : Prop :=
  ∀ n, P5188286717803758743.a n = A147517 (n + 1)

theorem P5188286717803758743.correct : P5188286717803758743.Spec := by
  intro n
  simp only [A147517, Nat.add_sub_cancel]

end A147517

/-! ## A147517.P4106574154710072816

`A061357(∏[p?[xor(1, n)]])`
-/

namespace A147517.P4106574154710072816
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061357 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A147517.P4106574154710072816

namespace A147517

/-- `A061357(∏[p?[xor(1, n)]])` -/
def P4106574154710072816.Spec : Prop :=
  ∀ n, P4106574154710072816.a n = A147517 (n + 1)

end A147517

/-!
# A147518: Expansion of (1-x)/(1-4*x-6*x^2).

The programs for A147518, the canonical program `A147518.P8316269908322094976` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147518 has offset 0).

The definition of A147518 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-4x-6x^2))` (program `A147518.P8316269908322094976`, by `A147518.P8316269908322094976.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147518.P8316269908322094976

`ogf((1-x)/(1-4x-6x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147518

/-- `ogf((1-x)/(1-4x-6x^2))` -/
def P8316269908322094976.Spec : Prop :=
  ∀ n, P8316269908322094976.a n = A147518 n

theorem P8316269908322094976.correct : P8316269908322094976.Spec := by
  intro n
  simp only [A147518]

end A147518

/-! ## A147518.P13081835650995658098

`4*a(n-1)+6*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A147518.P13081835650995658098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * a (n - 1) + 6 * a (n - 2)

end

end A147518.P13081835650995658098

namespace A147518

/-- `4*a(n-1)+6*a(n-2)` -/
def P13081835650995658098.Spec : Prop :=
  ∀ n, (P13081835650995658098.a n : ℤ) = A147518 n

/-- Found by the tactic `generating_function`. -/
theorem P13081835650995658098.correct : P13081835650995658098.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147518, Nat.add_sub_cancel, A147518.P13081835650995658098.a, A147518.P8316269908322094976.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147518

/-! ## A147518.P876640545415930273

`∑{#}[n, A122016(C(n+1, 2)+#)*3^#]`
-/

namespace A147518.P876640545415930273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A122016 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A147518.P876640545415930273

namespace A147518

/-- `∑{#}[n, A122016(C(n+1, 2)+#)*3^#]` -/
def P876640545415930273.Spec : Prop :=
  ∀ n, P876640545415930273.a n = A147518 n

end A147518

/-! ## A147518.P12756803690650441989

`Δ[A085939(n)]`
-/

namespace A147518.P12756803690650441989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147518.P12756803690650441989

namespace A147518

/-- `Δ[A085939(n)]` -/
def P12756803690650441989.Spec : Prop :=
  ∀ n, P12756803690650441989.a n = A147518 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12756803690650441989.correct : P12756803690650441989.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147518, Nat.add_sub_cancel, A147518.P12756803690650441989.f1, A147518.P12756803690650441989.a, A147518.P8316269908322094976.a, A085939, A085939.P17061413947733976575.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [0, 1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147518

/-! ## A147518.P16172759901773551418

`A085939(n+1)-A085939(n)`
-/

namespace A147518.P16172759901773551418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085939 (n + 1) - A085939 n

end

end A147518.P16172759901773551418

namespace A147518

/-- `A085939(n+1)-A085939(n)` -/
def P16172759901773551418.Spec : Prop :=
  ∀ n, P16172759901773551418.a n = A147518 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16172759901773551418.correct : P16172759901773551418.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147518, Nat.add_sub_cancel, A147518.P16172759901773551418.a, A147518.P8316269908322094976.a, A085939, A085939.P17061413947733976575.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [0, 1] [1, -4, -6] [1] [1, -4, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147518

/-! ## A147518.P9007101419916417137

`(10+sqrt(10))*(2+sqrt(10))^n/20+(10-sqrt(10))*(2-sqrt(10))^n/20`
-/

namespace A147518.P9007101419916417137
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (10 + Real.sqrt (10 : ℝ)) * (2 + Real.sqrt (10 : ℝ)) ^ n / 20 + (10 - Real.sqrt (10 : ℝ)) * (2 - Real.sqrt (10 : ℝ)) ^ n / 20

end

end A147518.P9007101419916417137

namespace A147518

/-- `(10+sqrt(10))*(2+sqrt(10))^n/20+(10-sqrt(10))*(2-sqrt(10))^n/20` -/
def P9007101419916417137.Spec : Prop :=
  ∀ n, P9007101419916417137.a n = (A147518 n : ℝ)

end A147518

/-!
# A147520: a(n) = Smallest number x such that Euler Polynomial x^2 + x + 41 is divisible by 41^n.

The programs for A147520, there is no canonical definition to state claims against.
-/

/-! ## A147520.P3217074126573381663

`floor(sqrt(A147521(n+1)-A202018(n)))`
-/

namespace A147520.P3217074126573381663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A147521 (n + 1) - A202018 n)

end

end A147520.P3217074126573381663

/-! ## A147520.P5233292960039773511

`floor(sqrt(A147521(n+1)-A330673(n)))`
-/

namespace A147520.P5233292960039773511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A147521 (n + 1) - A330673 n)

end

end A147520.P5233292960039773511

/-! ## A147520.P3518288110209619758

`floor(sqrt(A147521(n+1)-A005846(n+1)))`
-/

namespace A147520.P3518288110209619758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A147521 (n + 1) - A005846 (n + 1))

end

end A147520.P3518288110209619758

/-! ## A147520.P844700642715926541

`floor(sqrt(A147521(n+1)-A284043(n+1)))`
-/

namespace A147520.P844700642715926541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A147521 (n + 1) - A284043 (n + 1))

end

end A147520.P844700642715926541

/-!
# A147523: a(n) = number of n-digit terms in A058369.

The programs for A147523, there is no canonical definition to state claims against.
-/

/-! ## A147523.P13555780203152418983

`A381783(n)+A080606(A233827(n))`
-/

namespace A147523.P13555780203152418983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381783 n + A080606 (A233827 n).toNat

end

end A147523.P13555780203152418983

/-!
# A147526: Numbers Y such that 309*Y^2 + 103 is a square.

The programs for A147526, there is no canonical definition to state claims against.
-/

/-! ## A147526.P2367538274567226993

`2*A147530(n+1)+1`
-/

namespace A147526.P2367538274567226993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A147530 (n + 1) + 1

end

end A147526.P2367538274567226993

/-!
# A147530: Numbers x such that there exists n in N : (x+1)^3 - x^3 = 103*n^2.

The programs for A147530, there is no canonical definition to state claims against.
-/

/-! ## A147530.P204629292024691872

`(A147526(n+1)-1)/2`
-/

namespace A147530.P204629292024691872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147526 (n + 1) - 1 : ℚ) / 2

end

end A147530.P204629292024691872

/-!
# A147532: Shifted Pascal sequence: p(x,n)=(1 + x)^(n + 1) + If[n < 2, 0, x*((1 - x)^(n + 1)*PolyLog[ -n, x]/x + (1 + x)^(n - 1))/2].

The programs for A147532, there is no canonical definition to state claims against.
-/

/-! ## A147532.P8353330597682135156

`A201512(A053534(n))-4`
-/

namespace A147532.P8353330597682135156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201512 (A053534 n).toNat - 4

end

end A147532.P8353330597682135156

/-! ## A147532.P10281406280357532918

`A286045(A053534(n)%A372436(2*n+5))`
-/

namespace A147532.P10281406280357532918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286045 (Int.tmod (A053534 n) (A372436 (2 * n + 5))).toNat

end

end A147532.P10281406280357532918

/-! ## A147532.P6849321392030739751

`A350029(A081577(n))`
-/

namespace A147532.P6849321392030739751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350029 (A081577 n).toNat

end

end A147532.P6849321392030739751

/-! ## A147532.P11860873015077733225

`A121701(2*A008288(n))`
-/

namespace A147532.P11860873015077733225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121701 (2 * A008288 n).toNat

end

end A147532.P11860873015077733225

/-! ## A147532.P859872228990695638

`A157684(2*A008288(n))`
-/

namespace A147532.P859872228990695638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157684 (2 * A008288 n).toNat

end

end A147532.P859872228990695638

/-!
# A147534: a(n) is congruent to (1,1,2) mod 3.

The programs for A147534, the canonical program `A147534.P17739865435016096986` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147534 has offset 1).

The definition of A147534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147534.P17739865435016096986

`a(n-3)+3` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147534

/-- `a(n-3)+3` -/
def P17739865435016096986.Spec : Prop :=
  ∀ n, (P17739865435016096986.a n : ℤ) = A147534 (n + 1)

theorem P17739865435016096986.correct : P17739865435016096986.Spec := by
  intro n
  simp only [A147534, Nat.add_sub_cancel]

end A147534

/-! ## A147534.P13684445506770551340

`ogf((1+x^2+x^3)/(1-x-x^3+x^4))`
-/

namespace A147534.P13684445506770551340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 1] [1, -1, 0, -1, 1] n

end

end A147534.P13684445506770551340

namespace A147534

/-- `ogf((1+x^2+x^3)/(1-x-x^3+x^4))` -/
def P13684445506770551340.Spec : Prop :=
  ∀ n, P13684445506770551340.a n = A147534 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13684445506770551340.correct : P13684445506770551340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147534, Nat.add_sub_cancel, A147534.P13684445506770551340.a, A147534.P17739865435016096986.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147534

/-! ## A147534.P11632647332108244236

`1+floor(n/3)+floor(2*n/3)`
-/

namespace A147534.P11632647332108244236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(n : ℚ) / 3⌋ + ⌊(2 * n : ℚ) / 3⌋

end

end A147534.P11632647332108244236

namespace A147534

/-- `1+floor(n/3)+floor(2*n/3)` -/
def P11632647332108244236.Spec : Prop :=
  ∀ n, P11632647332108244236.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P4768433853169222832

`(3*(n+1)-2-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3`
-/

namespace A147534.P4768433853169222832
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((3 * (n + 1) : ℤ) - 2 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) + Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 3

end

end A147534.P4768433853169222832

namespace A147534

/-- `(3*(n+1)-2-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3))/3` -/
def P4768433853169222832.Spec : Prop :=
  ∀ n, P4768433853169222832.a n = (A147534 (n + 1) : ℝ)

end A147534

/-! ## A147534.P3185627138380767981

`char[lcm(3, n)]+n`
-/

namespace A147534.P3185627138380767981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + n

end

end A147534.P3185627138380767981

namespace A147534

/-- `char[lcm(3, n)]+n` -/
def P3185627138380767981.Spec : Prop :=
  ∀ n, (P3185627138380767981.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P16747278033268935721

`4%gcd(3, n)+n`
-/

namespace A147534.P16747278033268935721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 % Nat.gcd 3 n + n

end

end A147534.P16747278033268935721

namespace A147534

/-- `4%gcd(3, n)+n` -/
def P16747278033268935721.Spec : Prop :=
  ∀ n, (P16747278033268935721.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P6836888823025661793

`∑[abs((1-n)%3)]`
-/

namespace A147534.P6836888823025661793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (1 - (n : ℤ)) 3|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P6836888823025661793

namespace A147534

/-- `∑[abs((1-n)%3)]` -/
def P6836888823025661793.Spec : Prop :=
  ∀ n, P6836888823025661793.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P16021642247690940987

`∑[dr(1-n)%3]`
-/

namespace A147534.P16021642247690940987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (1 - (n : ℤ)) % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P16021642247690940987

namespace A147534

/-- `∑[dr(1-n)%3]` -/
def P16021642247690940987.Spec : Prop :=
  ∀ n, (P16021642247690940987.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P4996470173938339898

`fp[n²%3+n]`
-/

namespace A147534.P4996470173938339898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A147534.P4996470173938339898

namespace A147534

/-- `fp[n²%3+n]` -/
def P4996470173938339898.Spec : Prop :=
  ∀ n, (P4996470173938339898.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P7572871714451978240

`floor(acot(n%3)+n)`
-/

namespace A147534.P7572871714451978240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot ((n % 3 : ℕ) : ℝ) + (n : ℝ)⌋

end

end A147534.P7572871714451978240

namespace A147534

/-- `floor(acot(n%3)+n)` -/
def P7572871714451978240.Spec : Prop :=
  ∀ n, P7572871714451978240.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P10476383070900456351

`∑[lcm(7, 1-n)%3]`
-/

namespace A147534.P10476383070900456351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 7 (1 - (n : ℤ)) % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P10476383070900456351

namespace A147534

/-- `∑[lcm(7, 1-n)%3]` -/
def P10476383070900456351.Spec : Prop :=
  ∀ n, (P10476383070900456351.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P7386217932394768753

`∑[∑{digits}[1-n, #]%3]`
-/

namespace A147534.P7386217932394768753
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P7386217932394768753

namespace A147534

/-- `∑[∑{digits}[1-n, #]%3]` -/
def P7386217932394768753.Spec : Prop :=
  ∀ n, (P7386217932394768753.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P16011087158919252146

`n+1-(n^10)%3`
-/

namespace A147534.P16011087158919252146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((n ^ 10 % 3 : ℕ) : ℤ)

end

end A147534.P16011087158919252146

namespace A147534

/-- `n+1-(n^10)%3` -/
def P16011087158919252146.Spec : Prop :=
  ∀ n, P16011087158919252146.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P15868513163453028543

`floor(atan((n+2)%3)+n)`
-/

namespace A147534.P15868513163453028543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (((n + 2) % 3 : ℕ) : ℝ) + (n : ℝ)⌋

end

end A147534.P15868513163453028543

namespace A147534

/-- `floor(atan((n+2)%3)+n)` -/
def P15868513163453028543.Spec : Prop :=
  ∀ n, P15868513163453028543.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P10132001953533677207

`ceil(cos((2*n)%6)+n)`
-/

namespace A147534.P10132001953533677207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos ((2 * n % 6 : ℕ) : ℝ) + (n : ℝ)⌉

end

end A147534.P10132001953533677207

namespace A147534

/-- `ceil(cos((2*n)%6)+n)` -/
def P10132001953533677207.Spec : Prop :=
  ∀ n, P10132001953533677207.a n = A147534 (n + 1)

end A147534

/-! ## A147534.P5994213107496287169

`fp[n+2-gcd(9, n²)]`
-/

namespace A147534.P5994213107496287169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (Nat.gcd 9 (n ^ 2) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A147534.P5994213107496287169

namespace A147534

/-- `fp[n+2-gcd(9, n²)]` -/
def P5994213107496287169.Spec : Prop :=
  ∀ n, (P5994213107496287169.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P8895097582480558462

`fp[sin((n+3)%3)+n]`
-/

namespace A147534.P8895097582480558462
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (((n + 3) % 3 : ℕ) : ℝ) + (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A147534.P8895097582480558462

namespace A147534

/-- `fp[sin((n+3)%3)+n]` -/
def P8895097582480558462.Spec : Prop :=
  ∀ n, (P8895097582480558462.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P11697989532163853831

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A147534.P11697989532163853831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P11697989532163853831

namespace A147534

/-- `∑[abs(a(n-3))]` -/
def P11697989532163853831.Spec : Prop :=
  ∀ n, (P11697989532163853831.a n : ℤ) = A147534 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11697989532163853831.correct : P11697989532163853831.Spec := by
  sequence_tactic Tactics.keepers_merged [A147534] [A147534.P11697989532163853831.f1, A147534.P11697989532163853831.a, A147534.P17739865435016096986.a] []

end A147534

/-! ## A147534.P4230927764750118427

`∑[dr(a(n-3))]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A147534.P4230927764750118427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P4230927764750118427

namespace A147534

/-- `∑[dr(a(n-3))]` -/
def P4230927764750118427.Spec : Prop :=
  ∀ n, (P4230927764750118427.a n : ℤ) = A147534 (n + 1)

end A147534

/-! ## A147534.P8485864514657226246

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A147534.P8485864514657226246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147534.P8485864514657226246

namespace A147534

/-- `∑[floor(a(n-3))]` -/
def P8485864514657226246.Spec : Prop :=
  ∀ n, (P8485864514657226246.a n : ℤ) = A147534 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8485864514657226246.correct : P8485864514657226246.Spec := by
  sequence_tactic Tactics.keepers_merged [A147534] [A147534.P8485864514657226246.f1, A147534.P8485864514657226246.a, A147534.P17739865435016096986.a] []

end A147534

/-!
# A147535: a(n) = 2*4^n + 4*3^n - 2^n.

The programs for A147535, the canonical program `A147535.P18348654175607518958` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147535 has offset 0).

The definition of A147535 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*4^n+4*3^n-2^n` (program `A147535.P18348654175607518958`, by `A147535.P18348654175607518958.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147535.P449340901095678873

`ogf((5-27x+32x^2)/(1-9x+26x^2-24x^3))`
-/

namespace A147535.P449340901095678873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -27, 32] [1, -9, 26, -24] n

end

end A147535.P449340901095678873

namespace A147535

/-- `ogf((5-27x+32x^2)/(1-9x+26x^2-24x^3))` -/
def P449340901095678873.Spec : Prop :=
  ∀ n, P449340901095678873.a n = A147535 n

/-- Found by the tactic `generating_function`. -/
theorem P449340901095678873.correct : P449340901095678873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147535, Nat.add_sub_cancel, A147535.P449340901095678873.a, A147535.P18348654175607518958.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147535

/-! ## A147535.P18348654175607518958

`2*4^n+4*3^n-2^n`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147535

/-- `2*4^n+4*3^n-2^n` -/
def P18348654175607518958.Spec : Prop :=
  ∀ n, P18348654175607518958.a n = A147535 n

theorem P18348654175607518958.correct : P18348654175607518958.Spec := by
  intro n
  simp only [A147535]

end A147535

/-! ## A147535.P566222935295925052

`9*a(n-1)-26*a(n-2)+24*a(n-3)` with `a(0)=5, a(1)=18, a(2)=64`
-/

namespace A147535.P566222935295925052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 18, 64] fun n a =>
  9 * a (n - 1) - 26 * a (n - 2) + 24 * a (n - 3)

end

end A147535.P566222935295925052

namespace A147535

/-- `9*a(n-1)-26*a(n-2)+24*a(n-3)` -/
def P566222935295925052.Spec : Prop :=
  ∀ n, P566222935295925052.a n = A147535 n

/-- Found by the tactic `recursion_induction`. -/
theorem P566222935295925052.correct : P566222935295925052.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A147535, Nat.add_sub_cancel, A147535.P566222935295925052.a, A147535.P18348654175607518958.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A147535, Nat.add_sub_cancel, A147535.P566222935295925052.a, A147535.P18348654175607518958.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A147535

/-! ## A147535.P1182781316398477252

`Δ[record[∑[(-2)^n]]+Δ[3^n-2^n]]`
-/

namespace A147535.P1182781316398477252
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - (2 ^ n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (f4 (n + 1) - f4 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147535.P1182781316398477252

namespace A147535

/-- `Δ[record[∑[(-2)^n]]+Δ[3^n-2^n]]` -/
def P1182781316398477252.Spec : Prop :=
  ∀ n, P1182781316398477252.a n = A147535 n

end A147535

/-! ## A147535.P9622389637990310735

`Δ[A027649(n)+∑[4^n/2]]`
-/

namespace A147535.P9622389637990310735
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027649 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147535.P9622389637990310735

namespace A147535

/-- `Δ[A027649(n)+∑[4^n/2]]` -/
def P9622389637990310735.Spec : Prop :=
  ∀ n, P9622389637990310735.a n = (A147535 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9622389637990310735.correct : P9622389637990310735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147535] [A147535.P9622389637990310735.f2, A147535.P9622389637990310735.f1, A147535.P9622389637990310735.a, A147535.P18348654175607518958.a] [A027649, A027649.P2434933350896167885.a]

end A147535

/-! ## A147535.P3007401284435243104

`Δ[A321358(n)+A027649(n)]`
-/

namespace A147535.P3007401284435243104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321358 n + A027649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147535.P3007401284435243104

namespace A147535

/-- `Δ[A321358(n)+A027649(n)]` -/
def P3007401284435243104.Spec : Prop :=
  ∀ n, P3007401284435243104.a n = A147535 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3007401284435243104.correct : P3007401284435243104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147535] [A147535.P3007401284435243104.f1, A147535.P3007401284435243104.a, A147535.P18348654175607518958.a] [A027649, A027649.P2434933350896167885.a, A321358, A321358.P3446411409430386847.a]

end A147535

/-! ## A147535.P10419183379400871040

`Δ[A087433(n+1)+Δ[A000392(n+1)]]`
-/

namespace A147535.P10419183379400871040
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087433 (n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147535.P10419183379400871040

namespace A147535

/-- `Δ[A087433(n+1)+Δ[A000392(n+1)]]` -/
def P10419183379400871040.Spec : Prop :=
  ∀ n, P10419183379400871040.a n = A147535 n

end A147535

/-!
# A147536: a(n) = 4*3^n+4^n.

The programs for A147536, the canonical program `A147536.P13867557462301412205` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147536 has offset 0).

The definition of A147536 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*3^n+4^n` (program `A147536.P13867557462301412205`, by `A147536.P13867557462301412205.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147536.P4933746708144526961

`ogf((5-19x)/(1-7x+12x^2))`
-/

namespace A147536.P4933746708144526961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -19] [1, -7, 12] n

end

end A147536.P4933746708144526961

namespace A147536

/-- `ogf((5-19x)/(1-7x+12x^2))` -/
def P4933746708144526961.Spec : Prop :=
  ∀ n, P4933746708144526961.a n = A147536 n

/-- Found by the tactic `generating_function`. -/
theorem P4933746708144526961.correct : P4933746708144526961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147536, Nat.add_sub_cancel, A147536.P4933746708144526961.a, A147536.P13867557462301412205.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147536

/-! ## A147536.P13867557462301412205

`4*3^n+4^n`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147536

/-- `4*3^n+4^n` -/
def P13867557462301412205.Spec : Prop :=
  ∀ n, (P13867557462301412205.a n : ℤ) = A147536 n

theorem P13867557462301412205.correct : P13867557462301412205.Spec := by
  intro n
  simp only [A147536]

end A147536

/-! ## A147536.P359522980422070153

`7*a(n-1)-12*a(n-2)` with `a(0)=5, a(1)=16`
-/

namespace A147536.P359522980422070153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 16] fun n a =>
  7 * a (n - 1) - 12 * a (n - 2)

end

end A147536.P359522980422070153

namespace A147536

/-- `7*a(n-1)-12*a(n-2)` -/
def P359522980422070153.Spec : Prop :=
  ∀ n, P359522980422070153.a n = A147536 n

/-- Found by the tactic `recursion_induction`. -/
theorem P359522980422070153.correct : P359522980422070153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147536, Nat.add_sub_cancel, A147536.P359522980422070153.a, A147536.P13867557462301412205.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147536, Nat.add_sub_cancel, A147536.P359522980422070153.a, A147536.P13867557462301412205.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A147536

/-! ## A147536.P3983745198236371024

`∑{#}[1, (4-#)^n*4^#]`
-/

namespace A147536.P3983745198236371024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (4 - (k : ℤ)) ^ n * (4 ^ k : ℤ)

end

end A147536.P3983745198236371024

namespace A147536

/-- `∑{#}[1, (4-#)^n*4^#]` -/
def P3983745198236371024.Spec : Prop :=
  ∀ n, P3983745198236371024.a n = A147536 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3983745198236371024.correct : P3983745198236371024.Spec := by
  sequence_tactic Tactics.keepers_merged [A147536] [A147536.P3983745198236371024.f1, A147536.P3983745198236371024.a, A147536.P13867557462301412205.a] []

end A147536

/-! ## A147536.P3205694290448929413

`4*(a(n-1)-3^(n-1))` with `a(0)=5`
-/

namespace A147536.P3205694290448929413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  4 * (a (n - 1) - (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A147536.P3205694290448929413

namespace A147536

/-- `4*(a(n-1)-3^(n-1))` -/
def P3205694290448929413.Spec : Prop :=
  ∀ n, P3205694290448929413.a n = (A147536 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3205694290448929413.correct : P3205694290448929413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A147536, Nat.add_sub_cancel, A147536.P3205694290448929413.a, A147536.P13867557462301412205.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A147536, Nat.add_sub_cancel, A147536.P3205694290448929413.a, A147536.P13867557462301412205.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A147536

/-! ## A147536.P5963805638115428310

`lcm(3, a(n-1))+4^(n-1)` with `a(0)=5`
-/

namespace A147536.P5963805638115428310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [5] fun n a =>
  (Int.lcm 3 (SequenceMachineLib.roundAway (a (n - 1))) : ℚ) + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A147536.P5963805638115428310

namespace A147536

/-- `lcm(3, a(n-1))+4^(n-1)` -/
def P5963805638115428310.Spec : Prop :=
  ∀ n, P5963805638115428310.a n = (A147536 n : ℚ)

end A147536

/-! ## A147536.P18365645445164853150

`Δ[Δ[3^n]+∑[4^((n-1)%(n+1))]]`
-/

namespace A147536.P18365645445164853150
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ) + ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147536.P18365645445164853150

namespace A147536

/-- `Δ[Δ[3^n]+∑[4^((n-1)%(n+1))]]` -/
def P18365645445164853150.Spec : Prop :=
  ∀ n, P18365645445164853150.a n = (A147536 n : ℚ)

end A147536

/-! ## A147536.P1998166389853801653

`Δ[3^n-1-record[∑[(-2)^n]]+3^n+4^n]`
-/

namespace A147536.P1998166389853801653
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - 1 - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (3 ^ n + 4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147536.P1998166389853801653

namespace A147536

/-- `Δ[3^n-1-record[∑[(-2)^n]]+3^n+4^n]` -/
def P1998166389853801653.Spec : Prop :=
  ∀ n, P1998166389853801653.a n = A147536 n

end A147536

/-! ## A147536.P4491576077527558092

`Δ[A025192(n+1)+A001045(2*n)]`
-/

namespace A147536.P4491576077527558092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 (n + 1) + A001045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147536.P4491576077527558092

namespace A147536

/-- `Δ[A025192(n+1)+A001045(2*n)]` -/
def P4491576077527558092.Spec : Prop :=
  ∀ n, P4491576077527558092.a n = A147536 n

end A147536

/-!
# A147537: Numbers whose binary representation is the concatenation of 2n-1 digits 1 and n digits 0.

The programs for A147537, the canonical program `A147537.P4208647685951691406` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147537 has offset 1).

The definition of A147537 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147537.P15644696683452892521

`ogf((2+8x)/(1-10x+16x^2))`
-/

namespace A147537.P15644696683452892521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 8] [1, -10, 16] n

end

end A147537.P15644696683452892521

namespace A147537

/-- `ogf((2+8x)/(1-10x+16x^2))` -/
def P15644696683452892521.Spec : Prop :=
  ∀ n, P15644696683452892521.a n = A147537 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15644696683452892521.correct : P15644696683452892521.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147537, Nat.add_sub_cancel, A147537.P15644696683452892521.a, A147537.P4208647685951691406.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147537

/-! ## A147537.P6395389551336461840

`2^n*(4^(n+1)-2)`
-/

namespace A147537.P6395389551336461840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * ((4 ^ (n + 1) : ℤ) - 2)

end

end A147537.P6395389551336461840

namespace A147537

/-- `2^n*(4^(n+1)-2)` -/
def P6395389551336461840.Spec : Prop :=
  ∀ n, P6395389551336461840.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6395389551336461840.correct : P6395389551336461840.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P6395389551336461840.a, A147537.P4208647685951691406.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P6395389551336461840.a, A147537.P4208647685951691406.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A147537

/-! ## A147537.P4208647685951691406

`10*a(n-1)-16*a(n-2)` with `a(0)=2, a(1)=28`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147537

/-- `10*a(n-1)-16*a(n-2)` -/
def P4208647685951691406.Spec : Prop :=
  ∀ n, P4208647685951691406.a n = A147537 (n + 1)

theorem P4208647685951691406.correct : P4208647685951691406.Spec := by
  intro n
  simp only [A147537, Nat.add_sub_cancel]

end A147537

/-! ## A147537.P665165196312331732

`∑{#}[2*n, 2^(#+n+1)]`
-/

namespace A147537.P665165196312331732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (k + n + 1)

end

end A147537.P665165196312331732

namespace A147537

/-- `∑{#}[2*n, 2^(#+n+1)]` -/
def P665165196312331732.Spec : Prop :=
  ∀ n, (P665165196312331732.a n : ℤ) = A147537 (n + 1)

end A147537

/-! ## A147537.P15926115846670892986

`lcm(4^(n+1)-2, 2^(n+1))`
-/

namespace A147537.P15926115846670892986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 ^ (n + 1) : ℤ) - 2) (2 ^ (n + 1) : ℤ)

end

end A147537.P15926115846670892986

namespace A147537

/-- `lcm(4^(n+1)-2, 2^(n+1))` -/
def P15926115846670892986.Spec : Prop :=
  ∀ n, (P15926115846670892986.a n : ℤ) = A147537 (n + 1)

end A147537

/-! ## A147537.P1282259982270853267

`A060549(6*n+3)`
-/

namespace A147537.P1282259982270853267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060549 (6 * n + 3)

end

end A147537.P1282259982270853267

namespace A147537

/-- `A060549(6*n+3)` -/
def P1282259982270853267.Spec : Prop :=
  ∀ n, P1282259982270853267.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1282259982270853267.correct : P1282259982270853267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P1282259982270853267.a, A147537.P4208647685951691406.a] [A060549, A060549.P14112489990380296126.a, A060546, A060546.P1654444225821562750.a, A060548, A060548.P8398797337320787600.a, A016116, A016116.P661627231399665482.a]

end A147537

/-! ## A147537.P13470136674480873446

`A020537(n)+2^n`
-/

namespace A147537.P13470136674480873446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020537 n + (2 ^ n : ℤ)

end

end A147537.P13470136674480873446

namespace A147537

/-- `A020537(n)+2^n` -/
def P13470136674480873446.Spec : Prop :=
  ∀ n, P13470136674480873446.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13470136674480873446.correct : P13470136674480873446.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P13470136674480873446.a, A147537.P4208647685951691406.a, A020537, A020537.P3829650220652913801.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P13470136674480873446.a, A147537.P4208647685951691406.a, A020537, A020537.P3829650220652913801.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147537

/-! ## A147537.P4578965078330028155

`A013731(n)-2^(n+1)`
-/

namespace A147537.P4578965078330028155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013731 n - (2 ^ (n + 1) : ℤ)

end

end A147537.P4578965078330028155

namespace A147537

/-- `A013731(n)-2^(n+1)` -/
def P4578965078330028155.Spec : Prop :=
  ∀ n, P4578965078330028155.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4578965078330028155.correct : P4578965078330028155.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P4578965078330028155.a, A147537.P4208647685951691406.a, A013731, A013731.P1768180079901164163.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P4578965078330028155.a, A147537.P4208647685951691406.a, A013731, A013731.P1768180079901164163.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A147537

/-! ## A147537.P13064912382305209595

`2^n+2^n*A141725(n)`
-/

namespace A147537.P13064912382305209595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (2 ^ n : ℤ) * A141725 n

end

end A147537.P13064912382305209595

namespace A147537

/-- `2^n+2^n*A141725(n)` -/
def P13064912382305209595.Spec : Prop :=
  ∀ n, P13064912382305209595.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13064912382305209595.correct : P13064912382305209595.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P13064912382305209595.a, A147537.P4208647685951691406.a, A141725, A141725.P3910336082841405750.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P13064912382305209595.a, A147537.P4208647685951691406.a, A141725, A141725.P3910336082841405750.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A147537

/-! ## A147537.P5405364632512442375

`or(2*a(n-1), A147538(n+1))` with `a(0)=2`
-/

namespace A147537.P5405364632512442375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.lor (2 * a (n - 1)) (A147538 (n + 1))

end

end A147537.P5405364632512442375

namespace A147537

/-- `or(2*a(n-1), A147538(n+1))` -/
def P5405364632512442375.Spec : Prop :=
  ∀ n, P5405364632512442375.a n = A147537 (n + 1)

end A147537

/-! ## A147537.P13258316698484460563

`A198852(n)-A126646(n)`
-/

namespace A147537.P13258316698484460563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198852 n - A126646 n

end

end A147537.P13258316698484460563

namespace A147537

/-- `A198852(n)-A126646(n)` -/
def P13258316698484460563.Spec : Prop :=
  ∀ n, P13258316698484460563.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13258316698484460563.correct : P13258316698484460563.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P13258316698484460563.a, A147537.P4208647685951691406.a, A126646, A126646.P3746310572697910447.a, A198852, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P13258316698484460563.a, A147537.P4208647685951691406.a, A126646, A126646.P3746310572697910447.a, A198852, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A147537

/-! ## A147537.P10914184512195881930

`A199552(n)-(A126646(n)+2)`
-/

namespace A147537.P10914184512195881930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199552 n - (A126646 n + 2)

end

end A147537.P10914184512195881930

namespace A147537

/-- `A199552(n)-(A126646(n)+2)` -/
def P10914184512195881930.Spec : Prop :=
  ∀ n, P10914184512195881930.a n = A147537 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10914184512195881930.correct : P10914184512195881930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147537, Nat.add_sub_cancel, A147537.P10914184512195881930.a, A147537.P4208647685951691406.a, A126646, A126646.P3746310572697910447.a, A199552, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147537, Nat.add_sub_cancel, A147537.P10914184512195881930.a, A147537.P4208647685951691406.a, A126646, A126646.P3746310572697910447.a, A199552, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A147537

/-! ## A147537.P9568318381908802192

`A199552(n)-(∑[A000079(n)]+2)`
-/

namespace A147537.P9568318381908802192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199552 n - (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A147537.P9568318381908802192

namespace A147537

/-- `A199552(n)-(∑[A000079(n)]+2)` -/
def P9568318381908802192.Spec : Prop :=
  ∀ n, P9568318381908802192.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9568318381908802192.correct : P9568318381908802192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P9568318381908802192.f1, A147537.P9568318381908802192.a, A147537.P4208647685951691406.a] [A000079, A000079.P10855139691139572931.a, A199552, A199552.P5501455736984969006.a]

end A147537

/-! ## A147537.P4134883142391587026

`A199552(n)-record[A077896(n)+2]`
-/

namespace A147537.P4134883142391587026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199552 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147537.P4134883142391587026

namespace A147537

/-- `A199552(n)-record[A077896(n)+2]` -/
def P4134883142391587026.Spec : Prop :=
  ∀ n, P4134883142391587026.a n = A147537 (n + 1)

end A147537

/-! ## A147537.P8559581942512688247

`record[2*A077957(n)*A126646(n)]`
-/

namespace A147537.P8559581942512688247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A077957 n * A126646 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147537.P8559581942512688247

namespace A147537

/-- `record[2*A077957(n)*A126646(n)]` -/
def P8559581942512688247.Spec : Prop :=
  ∀ n, P8559581942512688247.a n = A147537 (n + 1)

end A147537

/-! ## A147537.P13534670738028801299

`A147590(n+1)+A147590(n+1)`
-/

namespace A147537.P13534670738028801299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147590 (n + 1) + A147590 (n + 1)

end

end A147537.P13534670738028801299

namespace A147537

/-- `A147590(n+1)+A147590(n+1)` -/
def P13534670738028801299.Spec : Prop :=
  ∀ n, P13534670738028801299.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13534670738028801299.correct : P13534670738028801299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P13534670738028801299.a, A147537.P4208647685951691406.a] [A147590, A147590.P206251050893968105.a]

end A147537

/-! ## A147537.P15746972258319700519

`A092811(n+1)-A000079(n+1)`
-/

namespace A147537.P15746972258319700519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 (n + 1) - A000079 (n + 1)

end

end A147537.P15746972258319700519

namespace A147537

/-- `A092811(n+1)-A000079(n+1)` -/
def P15746972258319700519.Spec : Prop :=
  ∀ n, P15746972258319700519.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15746972258319700519.correct : P15746972258319700519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P15746972258319700519.a, A147537.P4208647685951691406.a] [A000079, A000079.P10855139691139572931.a, A092811, A092811.P667196124275537396.a]

end A147537

/-! ## A147537.P7170364238197090872

`A092811(n+1)-A011782(n+2)`
-/

namespace A147537.P7170364238197090872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 (n + 1) - A011782 (n + 2)

end

end A147537.P7170364238197090872

namespace A147537

/-- `A092811(n+1)-A011782(n+2)` -/
def P7170364238197090872.Spec : Prop :=
  ∀ n, P7170364238197090872.a n = A147537 (n + 1)

end A147537

/-! ## A147537.P11144343676586501951

`A120689(n+1)-A016116(2*n)`
-/

namespace A147537.P11144343676586501951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120689 (n + 1) - A016116 (2 * n)

end

end A147537.P11144343676586501951

namespace A147537

/-- `A120689(n+1)-A016116(2*n)` -/
def P11144343676586501951.Spec : Prop :=
  ∀ n, P11144343676586501951.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11144343676586501951.correct : P11144343676586501951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P11144343676586501951.a, A147537.P4208647685951691406.a] [A016116, A016116.P661627231399665482.a, A120689, A120689.P17888441581865915216.a]

end A147537

/-! ## A147537.P14123231056241043855

`A083332(2*n)+A083332(2*n)`
-/

namespace A147537.P14123231056241043855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083332 (2 * n) + A083332 (2 * n)

end

end A147537.P14123231056241043855

namespace A147537

/-- `A083332(2*n)+A083332(2*n)` -/
def P14123231056241043855.Spec : Prop :=
  ∀ n, P14123231056241043855.a n = A147537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14123231056241043855.correct : P14123231056241043855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147537] [A147537.P14123231056241043855.a, A147537.P4208647685951691406.a] [A083332, A083332.P5259686986981900542.a]

end A147537

/-!
# A147538: Numbers whose binary representation is the concatenation of n 1's and 2n-1 digits 0.

The programs for A147538, the canonical program `A147538.P3948891018729714867` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147538 has offset 1).

The definition of A147538 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147538.P1415152089917702502

`ogf(2/(1-12x+32x^2))`
-/

namespace A147538.P1415152089917702502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2] [1, -12, 32] n

end

end A147538.P1415152089917702502

namespace A147538

/-- `ogf(2/(1-12x+32x^2))` -/
def P1415152089917702502.Spec : Prop :=
  ∀ n, P1415152089917702502.a n = A147538 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1415152089917702502.correct : P1415152089917702502.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147538, Nat.add_sub_cancel, A147538.P1415152089917702502.a, A147538.P3948891018729714867.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147538

/-! ## A147538.P5690672895339788998

`2^(2*(n+1)-1)*(2^(n+1)-1)`
-/

namespace A147538.P5690672895339788998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ) * ((2 ^ (n + 1) : ℤ) - 1 : ℚ)

end

end A147538.P5690672895339788998

namespace A147538

/-- `2^(2*(n+1)-1)*(2^(n+1)-1)` -/
def P5690672895339788998.Spec : Prop :=
  ∀ n, P5690672895339788998.a n = (A147538 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5690672895339788998.correct : P5690672895339788998.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147538, Nat.add_sub_cancel, A147538.P5690672895339788998.a, A147538.P3948891018729714867.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147538, Nat.add_sub_cancel, A147538.P5690672895339788998.a, A147538.P3948891018729714867.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A147538

/-! ## A147538.P3948891018729714867

`12*a(n-1)-32*a(n-2)` with `a(0)=2, a(1)=24`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147538

/-- `12*a(n-1)-32*a(n-2)` -/
def P3948891018729714867.Spec : Prop :=
  ∀ n, P3948891018729714867.a n = A147538 (n + 1)

theorem P3948891018729714867.correct : P3948891018729714867.Spec := by
  intro n
  simp only [A147538, Nat.add_sub_cancel]

end A147538

/-! ## A147538.P13510187815151833433

`A059409(n+1)/2`
-/

namespace A147538.P13510187815151833433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059409 (n + 1) : ℚ) / 2

end

end A147538.P13510187815151833433

namespace A147538

/-- `A059409(n+1)/2` -/
def P13510187815151833433.Spec : Prop :=
  ∀ n, P13510187815151833433.a n = (A147538 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13510187815151833433.correct : P13510187815151833433.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147538, Nat.add_sub_cancel, A147538.P13510187815151833433.a, A147538.P3948891018729714867.a, A059409, A059409.P13303064921923202936.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147538, Nat.add_sub_cancel, A147538.P13510187815151833433.a, A147538.P3948891018729714867.a, A059409, A059409.P13303064921923202936.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147538

/-! ## A147538.P17204767879280590693

`2*lcm(4^n, ∑[2^n])`
-/

namespace A147538.P17204767879280590693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lcm (4 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147538.P17204767879280590693

namespace A147538

/-- `2*lcm(4^n, ∑[2^n])` -/
def P17204767879280590693.Spec : Prop :=
  ∀ n, (P17204767879280590693.a n : ℤ) = A147538 (n + 1)

end A147538

/-! ## A147538.P2427810979746451176

`∑{#}[n, 2^(2*n+#+1)]`
-/

namespace A147538.P2427810979746451176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (2 * n + k + 1)

end

end A147538.P2427810979746451176

namespace A147538

/-- `∑{#}[n, 2^(2*n+#+1)]` -/
def P2427810979746451176.Spec : Prop :=
  ∀ n, (P2427810979746451176.a n : ℤ) = A147538 (n + 1)

end A147538

/-! ## A147538.P13132957769418263010

`4^n*∑[2*a(n-1)]` with `a(0)=2`
-/

namespace A147538.P13132957769418263010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147538.P13132957769418263010

namespace A147538

/-- `4^n*∑[2*a(n-1)]` -/
def P13132957769418263010.Spec : Prop :=
  ∀ n, (P13132957769418263010.a n : ℤ) = A147538 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13132957769418263010.correct : P13132957769418263010.Spec := by
  sequence_tactic Tactics.keepers_merged [A147538] [A147538.P13132957769418263010.f1, A147538.P13132957769418263010.a, A147538.P3948891018729714867.a] []

end A147538

/-! ## A147538.P2360904816148578913

`C(2^(n+1), 2)*2^(n+1)`
-/

namespace A147538.P2360904816148578913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) 2 * 2 ^ (n + 1)

end

end A147538.P2360904816148578913

namespace A147538

/-- `C(2^(n+1), 2)*2^(n+1)` -/
def P2360904816148578913.Spec : Prop :=
  ∀ n, (P2360904816148578913.a n : ℤ) = A147538 (n + 1)

end A147538

/-! ## A147538.P1139499095871779448

`2*(4^n+4*a(n-1))` with `a(0)=2`
-/

namespace A147538.P1139499095871779448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * (4 ^ n + 4 * a (n - 1))

end

end A147538.P1139499095871779448

namespace A147538

/-- `2*(4^n+4*a(n-1))` -/
def P1139499095871779448.Spec : Prop :=
  ∀ n, (P1139499095871779448.a n : ℤ) = A147538 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1139499095871779448.correct : P1139499095871779448.Spec := by
  sequence_tactic Tactics.keepers_merged [A147538] [A147538.P1139499095871779448.a, A147538.P3948891018729714867.a] []

end A147538

/-! ## A147538.P5852526272606902028

`4*or(2*a(n-1), a(n-1))` with `a(0)=2`
-/

namespace A147538.P5852526272606902028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  4 * Nat.lor (2 * a (n - 1)) (a (n - 1))

end

end A147538.P5852526272606902028

namespace A147538

/-- `4*or(2*a(n-1), a(n-1))` -/
def P5852526272606902028.Spec : Prop :=
  ∀ n, (P5852526272606902028.a n : ℤ) = A147538 (n + 1)

end A147538

/-! ## A147538.P10851897815960388348

`A270822(Δ[n²])`
-/

namespace A147538.P10851897815960388348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270822 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A147538.P10851897815960388348

namespace A147538

/-- `A270822(Δ[n²])` -/
def P10851897815960388348.Spec : Prop :=
  ∀ n, P10851897815960388348.a n = A147538 (n + 1)

end A147538

/-! ## A147538.P14850381520157649104

`A291779(3*n+2)`
-/

namespace A147538.P14850381520157649104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291779 (3 * n + 2)

end

end A147538.P14850381520157649104

namespace A147538

/-- `A291779(3*n+2)` -/
def P14850381520157649104.Spec : Prop :=
  ∀ n, P14850381520157649104.a n = A147538 (n + 1)

end A147538

/-! ## A147538.P16450240929763636704

`A004171(n)+8*a(n-1)` with `a(0)=2`
-/

namespace A147538.P16450240929763636704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A004171 n + 8 * a (n - 1)

end

end A147538.P16450240929763636704

namespace A147538

/-- `A004171(n)+8*a(n-1)` -/
def P16450240929763636704.Spec : Prop :=
  ∀ n, P16450240929763636704.a n = A147538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16450240929763636704.correct : P16450240929763636704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147538] [A147538.P16450240929763636704.a, A147538.P3948891018729714867.a] [A004171, A004171.P4825528214568774058.a]

end A147538

/-! ## A147538.P16849953205911403978

`Δ[A046636(n)-record[∑[(-2)^n]]]`
-/

namespace A147538.P16849953205911403978
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046636 n - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147538.P16849953205911403978

namespace A147538

/-- `Δ[A046636(n)-record[∑[(-2)^n]]]` -/
def P16849953205911403978.Spec : Prop :=
  ∀ n, P16849953205911403978.a n = A147538 (n + 1)

end A147538

/-! ## A147538.P12790328046110951385

`A016170(n)+A016149(n)`
-/

namespace A147538.P12790328046110951385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016170 n + A016149 n

end

end A147538.P12790328046110951385

namespace A147538

/-- `A016170(n)+A016149(n)` -/
def P12790328046110951385.Spec : Prop :=
  ∀ n, P12790328046110951385.a n = A147538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12790328046110951385.correct : P12790328046110951385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147538] [A147538.P12790328046110951385.a, A147538.P3948891018729714867.a] [A016149, A016149.P6860525270807941389.a, A016170, A016170.P11222780645990716100.a]

end A147538

/-! ## A147538.P3932908491299913857

`A013731(n)-A004171(n)`
-/

namespace A147538.P3932908491299913857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013731 n - A004171 n

end

end A147538.P3932908491299913857

namespace A147538

/-- `A013731(n)-A004171(n)` -/
def P3932908491299913857.Spec : Prop :=
  ∀ n, P3932908491299913857.a n = A147538 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3932908491299913857.correct : P3932908491299913857.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147538, Nat.add_sub_cancel, A147538.P3932908491299913857.a, A147538.P3948891018729714867.a, A004171, A004171.P4825528214568774058.a, A013731, A013731.P1768180079901164163.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147538, Nat.add_sub_cancel, A147538.P3932908491299913857.a, A147538.P3948891018729714867.a, A004171, A004171.P4825528214568774058.a, A013731, A013731.P1768180079901164163.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147538

/-! ## A147538.P915944843700878005

`A199552(n)-A087289(n)`
-/

namespace A147538.P915944843700878005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199552 n - A087289 n

end

end A147538.P915944843700878005

namespace A147538

/-- `A199552(n)-A087289(n)` -/
def P915944843700878005.Spec : Prop :=
  ∀ n, P915944843700878005.a n = A147538 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P915944843700878005.correct : P915944843700878005.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147538, Nat.add_sub_cancel, A147538.P915944843700878005.a, A147538.P3948891018729714867.a, A087289, A087289.P15198016429533209097.a, A199552, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147538, Nat.add_sub_cancel, A147538.P915944843700878005.a, A147538.P3948891018729714867.a, A087289, A087289.P15198016429533209097.a, A199552, A199552.P5501455736984969006.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147538

/-! ## A147538.P4382310082932454144

`lcm(A004171(n), A126646(n))`
-/

namespace A147538.P4382310082932454144
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A004171 n) (A126646 n)

end

end A147538.P4382310082932454144

namespace A147538

/-- `lcm(A004171(n), A126646(n))` -/
def P4382310082932454144.Spec : Prop :=
  ∀ n, (P4382310082932454144.a n : ℤ) = A147538 (n + 1)

end A147538

/-! ## A147538.P7433875046758518709

`Δ[A046636(n)-A007583(n)]`
-/

namespace A147538.P7433875046758518709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046636 n - A007583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147538.P7433875046758518709

namespace A147538

/-- `Δ[A046636(n)-A007583(n)]` -/
def P7433875046758518709.Spec : Prop :=
  ∀ n, P7433875046758518709.a n = A147538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7433875046758518709.correct : P7433875046758518709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147538] [A147538.P7433875046758518709.f1, A147538.P7433875046758518709.a, A147538.P3948891018729714867.a] [A007583, A007583.P12280822276545964020.a, A046636, A046636.P15081528695269799440.a]

end A147538

/-! ## A147538.P11236709978681700855

`A081201(n+1)+A016149(n)`
-/

namespace A147538.P11236709978681700855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 (n + 1) + A016149 n

end

end A147538.P11236709978681700855

namespace A147538

/-- `A081201(n+1)+A016149(n)` -/
def P11236709978681700855.Spec : Prop :=
  ∀ n, P11236709978681700855.a n = A147538 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11236709978681700855.correct : P11236709978681700855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147538] [A147538.P11236709978681700855.a, A147538.P3948891018729714867.a] [A016149, A016149.P6860525270807941389.a, A081201, A081201.P12638881587723355303.a]

end A147538

/-!
# A147539: Numbers whose binary representation is the concatenation of n 1's, 2n-1 digits 0 and n 1's.

The programs for A147539, the canonical program `A147539.P2217430290266301534` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147539 has offset 1).

The definition of A147539 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147539.P2217430290266301534

`ogf((5-36x+136x^2)/(1-27x+202x^2-432x^3+256x^4))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147539

/-- `ogf((5-36x+136x^2)/(1-27x+202x^2-432x^3+256x^4))` -/
def P2217430290266301534.Spec : Prop :=
  ∀ n, P2217430290266301534.a n = A147539 (n + 1)

theorem P2217430290266301534.correct : P2217430290266301534.Spec := by
  intro n
  simp only [A147539, Nat.add_sub_cancel]

end A147539

/-! ## A147539.P775937595406362137

`2^(4*(n+1)-1)-2^(3*(n+1)-1)+2^(n+1)-1`
-/

namespace A147539.P775937595406362137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((4 * (n + 1) : ℤ) - 1 : ℤ) - (2 : ℚ) ^ ((3 * (n + 1) : ℤ) - 1 : ℤ) + (2 ^ (n + 1) : ℚ) - 1

end

end A147539.P775937595406362137

namespace A147539

/-- `2^(4*(n+1)-1)-2^(3*(n+1)-1)+2^(n+1)-1` -/
def P775937595406362137.Spec : Prop :=
  ∀ n, P775937595406362137.a n = (A147539 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P775937595406362137.correct : P775937595406362137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147539, Nat.add_sub_cancel, A147539.P775937595406362137.a, A147539.P2217430290266301534.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A147539

/-! ## A147539.P15446577767253063500

`∑[2^n]*A020737(3*n)`
-/

namespace A147539.P15446577767253063500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A020737 (3 * n)

end

end A147539.P15446577767253063500

namespace A147539

/-- `∑[2^n]*A020737(3*n)` -/
def P15446577767253063500.Spec : Prop :=
  ∀ n, P15446577767253063500.a n = A147539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15446577767253063500.correct : P15446577767253063500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P15446577767253063500.f1, A147539.P15446577767253063500.a, A147539.P2217430290266301534.a] [A020737, A020737.P8756672290686718691.a]

end A147539

/-! ## A147539.P12680571862149346052

`∑[2^n]*A000051(3*n+2)`
-/

namespace A147539.P12680571862149346052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000051 (3 * n + 2)

end

end A147539.P12680571862149346052

namespace A147539

/-- `∑[2^n]*A000051(3*n+2)` -/
def P12680571862149346052.Spec : Prop :=
  ∀ n, P12680571862149346052.a n = A147539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12680571862149346052.correct : P12680571862149346052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P12680571862149346052.f1, A147539.P12680571862149346052.a, A147539.P2217430290266301534.a] [A000051, A000051.P14067217022188782580.a]

end A147539

/-! ## A147539.P9315052211081253888

`∑[2^n]*A083318(3*n+2)`
-/

namespace A147539.P9315052211081253888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A083318 (3 * n + 2)

end

end A147539.P9315052211081253888

namespace A147539

/-- `∑[2^n]*A083318(3*n+2)` -/
def P9315052211081253888.Spec : Prop :=
  ∀ n, P9315052211081253888.a n = A147539 (n + 1)

end A147539

/-! ## A147539.P14142666143189478893

`(A000079(3*(n+1))/2+1)*∑[2^n]`
-/

namespace A147539.P14142666143189478893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000079 (3 * (n + 1)) : ℚ) / 2 + 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A147539.P14142666143189478893

namespace A147539

/-- `(A000079(3*(n+1))/2+1)*∑[2^n]` -/
def P14142666143189478893.Spec : Prop :=
  ∀ n, P14142666143189478893.a n = (A147539 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14142666143189478893.correct : P14142666143189478893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P14142666143189478893.f1, A147539.P14142666143189478893.a, A147539.P2217430290266301534.a] [A000079, A000079.P10855139691139572931.a]

end A147539

/-! ## A147539.P10743645925781692649

`A126646(n)*A199552(n)`
-/

namespace A147539.P10743645925781692649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n * A199552 n

end

end A147539.P10743645925781692649

namespace A147539

/-- `A126646(n)*A199552(n)` -/
def P10743645925781692649.Spec : Prop :=
  ∀ n, P10743645925781692649.a n = A147539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10743645925781692649.correct : P10743645925781692649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P10743645925781692649.a, A147539.P2217430290266301534.a] [A126646, A126646.P3746310572697910447.a, A199552, A199552.P5501455736984969006.a]

end A147539

/-! ## A147539.P10912417564264633681

`∑[A000079(n)]*A199552(n)`
-/

namespace A147539.P10912417564264633681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A199552 n

end

end A147539.P10912417564264633681

namespace A147539

/-- `∑[A000079(n)]*A199552(n)` -/
def P10912417564264633681.Spec : Prop :=
  ∀ n, P10912417564264633681.a n = A147539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10912417564264633681.correct : P10912417564264633681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P10912417564264633681.f1, A147539.P10912417564264633681.a, A147539.P2217430290266301534.a] [A000079, A000079.P10855139691139572931.a, A199552, A199552.P5501455736984969006.a]

end A147539

/-! ## A147539.P6725302056439453791

`record[A077896(n)]*A199552(n)`
-/

namespace A147539.P6725302056439453791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A199552 n

end

end A147539.P6725302056439453791

namespace A147539

/-- `record[A077896(n)]*A199552(n)` -/
def P6725302056439453791.Spec : Prop :=
  ∀ n, P6725302056439453791.a n = A147539 (n + 1)

end A147539

/-! ## A147539.P15582181529829589840

`(A013731(n)+1)*A126646(n)`
-/

namespace A147539.P15582181529829589840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A013731 n + 1) * A126646 n

end

end A147539.P15582181529829589840

namespace A147539

/-- `(A013731(n)+1)*A126646(n)` -/
def P15582181529829589840.Spec : Prop :=
  ∀ n, P15582181529829589840.a n = A147539 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15582181529829589840.correct : P15582181529829589840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147539] [A147539.P15582181529829589840.a, A147539.P2217430290266301534.a] [A013731, A013731.P1768180079901164163.a, A126646, A126646.P3746310572697910447.a]

end A147539

/-!
# A147540: Numbers whose binary representation is the concatenation of 2n-1 digits 1, n digits 0 and 2n-1 digits 1.

The programs for A147540, the canonical program `A147540.P3574019296201291641` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147540 has offset 1).

The definition of A147540 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147540.P3574019296201291641

`2^(5*(n+1)-2)-2^(3*(n+1)-1)+2^(2*(n+1)-1)-1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147540

/-- `2^(5*(n+1)-2)-2^(3*(n+1)-1)+2^(2*(n+1)-1)-1` -/
def P3574019296201291641.Spec : Prop :=
  ∀ n, P3574019296201291641.a n = (A147540 (n + 1) : ℚ)

end A147540

/-! ## A147540.P16946790078624594953

`or(1, 4*8^n)*A000225(2*n+1)`
-/

namespace A147540.P16946790078624594953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (4 * 8 ^ n) : ℤ) * A000225 (2 * n + 1)

end

end A147540.P16946790078624594953

namespace A147540

/-- `or(1, 4*8^n)*A000225(2*n+1)` -/
def P16946790078624594953.Spec : Prop :=
  ∀ n, P16946790078624594953.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P6990377872000772893

`record[4*T(n-1,k)+3]*A000051(3*n+2)` with `a(0)=1`
-/

namespace A147540.P6990377872000772893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) * A000051 (3 * n + 2)

end

end A147540.P6990377872000772893

namespace A147540

/-- `record[4*T(n-1,k)+3]*A000051(3*n+2)` -/
def P6990377872000772893.Spec : Prop :=
  ∀ n, P6990377872000772893.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P6306578880354851184

`A083420(n)*A199552(n)`
-/

namespace A147540.P6306578880354851184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n * A199552 n

end

end A147540.P6306578880354851184

namespace A147540

/-- `A083420(n)*A199552(n)` -/
def P6306578880354851184.Spec : Prop :=
  ∀ n, P6306578880354851184.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P12275386142156350166

`(A004171(n)-1)*A199552(n)`
-/

namespace A147540.P12275386142156350166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004171 n - 1) * A199552 n

end

end A147540.P12275386142156350166

namespace A147540

/-- `(A004171(n)-1)*A199552(n)` -/
def P12275386142156350166.Spec : Prop :=
  ∀ n, P12275386142156350166.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P3483028349139601252

`(A087289(n)-2)*A199552(n)`
-/

namespace A147540.P3483028349139601252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A087289 n - 2) * A199552 n

end

end A147540.P3483028349139601252

namespace A147540

/-- `(A087289(n)-2)*A199552(n)` -/
def P3483028349139601252.Spec : Prop :=
  ∀ n, P3483028349139601252.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P3256875906689046013

`A126646(2*n)*A199552(n)`
-/

namespace A147540.P3256875906689046013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (2 * n) * A199552 n

end

end A147540.P3256875906689046013

namespace A147540

/-- `A126646(2*n)*A199552(n)` -/
def P3256875906689046013.Spec : Prop :=
  ∀ n, P3256875906689046013.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P7574573637949609191

`A000225(2*n+1)*A199552(n)`
-/

namespace A147540.P7574573637949609191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A199552 n

end

end A147540.P7574573637949609191

namespace A147540

/-- `A000225(2*n+1)*A199552(n)` -/
def P7574573637949609191.Spec : Prop :=
  ∀ n, P7574573637949609191.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P17791771944849975307

`(A092811(n+1)+1)*A000225(2*n+1)`
-/

namespace A147540.P17791771944849975307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A092811 (n + 1) + 1) * A000225 (2 * n + 1)

end

end A147540.P17791771944849975307

namespace A147540

/-- `(A092811(n+1)+1)*A000225(2*n+1)` -/
def P17791771944849975307.Spec : Prop :=
  ∀ n, P17791771944849975307.a n = A147540 (n + 1)

end A147540

/-! ## A147540.P11141404207726819729

`A048578(A016777(n))*A083420(n)`
-/

namespace A147540.P11141404207726819729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 (A016777 n).toNat * A083420 n

end

end A147540.P11141404207726819729

namespace A147540

/-- `A048578(A016777(n))*A083420(n)` -/
def P11141404207726819729.Spec : Prop :=
  ∀ n, P11141404207726819729.a n = A147540 (n + 1)

end A147540

/-!
# A147543: a(n) = (8*5^n + 5*3^(n+1) - 5*2^n)/3.

The programs for A147543, the canonical program `A147543.P5875143363855045907` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147543 has offset 0).

The definition of A147543 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8*5^n+5*3^(n+1)-5*2^n)/3` (program `A147543.P14790007949284968643`, by `A147543.P14790007949284968643.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147543.P16706099147401069159

`ogf((6-35x+41x^2)/(1-10x+31x^2-30x^3))`
-/

namespace A147543.P16706099147401069159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -35, 41] [1, -10, 31, -30] n

end

end A147543.P16706099147401069159

namespace A147543

/-- `ogf((6-35x+41x^2)/(1-10x+31x^2-30x^3))` -/
def P16706099147401069159.Spec : Prop :=
  ∀ n, P16706099147401069159.a n = A147543 n

/-- Found by the tactic `generating_function`. -/
theorem P16706099147401069159.correct : P16706099147401069159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147543, Nat.add_sub_cancel, A147543.P16706099147401069159.a, A147543.P5875143363855045907.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147543

/-! ## A147543.P5875143363855045907

`10*a(n-1)-31*a(n-2)+30*a(n-3)` with `a(0)=6, a(1)=25, a(2)=105`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147543

/-- `10*a(n-1)-31*a(n-2)+30*a(n-3)` -/
def P5875143363855045907.Spec : Prop :=
  ∀ n, P5875143363855045907.a n = A147543 n

theorem P5875143363855045907.correct : P5875143363855045907.Spec := by
  intro n
  simp only [A147543]

end A147543

/-! ## A147543.P3994392883561060296

`(8*5^n-5*2^n)/3+5*3^n`
-/

namespace A147543.P3994392883561060296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 5 ^ n : ℤ) - (5 * 2 ^ n : ℤ) : ℚ) / 3 + (5 * 3 ^ n : ℚ)

end

end A147543.P3994392883561060296

namespace A147543

/-- `(8*5^n-5*2^n)/3+5*3^n` -/
def P3994392883561060296.Spec : Prop :=
  ∀ n, P3994392883561060296.a n = (A147543 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3994392883561060296.correct : P3994392883561060296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A147543, Nat.add_sub_cancel, A147543.P3994392883561060296.a, A147543.P5875143363855045907.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A147543, Nat.add_sub_cancel, A147543.P3994392883561060296.a, A147543.P5875143363855045907.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A147543

/-! ## A147543.P14790007949284968643

`(8*5^n+5*3^(n+1)-5*2^n)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A147543.P14790007949284968643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 5 ^ n + 5 * 3 ^ (n + 1) : ℤ) - (5 * 2 ^ n : ℤ) : ℚ) / 3

end

end A147543.P14790007949284968643

namespace A147543

/-- `(8*5^n+5*3^(n+1)-5*2^n)/3` -/
def P14790007949284968643.Spec : Prop :=
  ∀ n, P14790007949284968643.a n = (A147543 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14790007949284968643.correct : P14790007949284968643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A147543, Nat.add_sub_cancel, A147543.P14790007949284968643.a, A147543.P5875143363855045907.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A147543, Nat.add_sub_cancel, A147543.P14790007949284968643.a, A147543.P5875143363855045907.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A147543

/-! ## A147543.P17072387142238320252

`5*(a(n-1)-(A025192(n)-A011782(n)))` with `a(0)=6`
-/

namespace A147543.P17072387142238320252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  5 * (a (n - 1) - (A025192 n - A011782 n))

end

end A147543.P17072387142238320252

namespace A147543

/-- `5*(a(n-1)-(A025192(n)-A011782(n)))` -/
def P17072387142238320252.Spec : Prop :=
  ∀ n, P17072387142238320252.a n = A147543 n

end A147543

/-!
# A147544: Coefficient of x^n in product (1+x)*Product_{j>=1} (1 + prime(j)*x^j).

The programs for A147544, there is no canonical definition to state claims against.
-/

/-! ## A147544.P189641994545432938

`A147655(1+n)+A147655(n)`
-/

namespace A147544.P189641994545432938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147655 (1 + n) + A147655 n

end

end A147544.P189641994545432938

/-! ## A147544.P12366431093615323303

`A059174(n+2)-A007376(A111546(n))`
-/

namespace A147544.P12366431093615323303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059174 (n + 2) - A007376 (A111546 n).toNat

end

end A147544.P12366431093615323303

/-!
# A147545: Primes of the form p*2^k+1 with k>0 and p=1 or p in this sequence.

The programs for A147545, there is no canonical definition to state claims against.
-/

/-! ## A147545.P17205231648954721996

`p?[(n+1)*(n+1)%A014963(A292597(n+1))]`
-/

namespace A147545.P17205231648954721996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.tmod (n + 1 : ℤ) (A014963 (A292597 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A147545.P17205231648954721996

/-! ## A147545.P6321638646412861874

`p?[A074781(n+1)^A174793(n+1)!]`
-/

namespace A147545.P6321638646412861874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074781 (n + 1) ^ Nat.factorial (A174793 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A147545.P6321638646412861874

/-! ## A147545.P2433561228539836827

`A074781(∑[A185044(n)!])`
-/

namespace A147545.P2433561228539836827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A185044 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074781 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147545.P2433561228539836827

/-!
# A147546: Expansion of (7-41*x+42*x^2)/((1-6*x)*(1-3*x)*(1-2*x)).

The programs for A147546, the canonical program `A147546.P2460124782715602771` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147546 has offset 0).

The definition of A147546 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((7-41x+42x^2)/(1-11x+36x^2-36x^3))` (program `A147546.P2460124782715602771`, by `A147546.P2460124782715602771.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147546.P2460124782715602771

`ogf((7-41x+42x^2)/(1-11x+36x^2-36x^3))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147546

/-- `ogf((7-41x+42x^2)/(1-11x+36x^2-36x^3))` -/
def P2460124782715602771.Spec : Prop :=
  ∀ n, P2460124782715602771.a n = A147546 n

theorem P2460124782715602771.correct : P2460124782715602771.Spec := by
  intro n
  simp only [A147546]

end A147546

/-! ## A147546.P6662434146314382622

`6*3^n-3*2^n+4*6^n`
-/

namespace A147546.P6662434146314382622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * 3 ^ n : ℤ) - (3 * 2 ^ n : ℤ) + (4 * 6 ^ n : ℤ)

end

end A147546.P6662434146314382622

namespace A147546

/-- `6*3^n-3*2^n+4*6^n` -/
def P6662434146314382622.Spec : Prop :=
  ∀ n, P6662434146314382622.a n = A147546 n

/-- Found by the tactic `generating_function`. -/
theorem P6662434146314382622.correct : P6662434146314382622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147546, Nat.add_sub_cancel, A147546.P6662434146314382622.a, A147546.P2460124782715602771.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147546

/-! ## A147546.P11988417297988058620

`11*a(n-1)-36*a(n-2)+36*a(n-3)` with `a(0)=7, a(1)=36, a(2)=186`
-/

namespace A147546.P11988417297988058620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 36, 186] fun n a =>
  11 * a (n - 1) - 36 * a (n - 2) + 36 * a (n - 3)

end

end A147546.P11988417297988058620

namespace A147546

/-- `11*a(n-1)-36*a(n-2)+36*a(n-3)` -/
def P11988417297988058620.Spec : Prop :=
  ∀ n, P11988417297988058620.a n = A147546 n

/-- Found by the tactic `generating_function`. -/
theorem P11988417297988058620.correct : P11988417297988058620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147546, Nat.add_sub_cancel, A147546.P11988417297988058620.a, A147546.P2460124782715602771.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147546

/-! ## A147546.P6882183830339181191

`6*(a(n-1)-(3^n-2^n))` with `a(0)=7`
-/

namespace A147546.P6882183830339181191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  6 * (a (n - 1) - ((3 ^ n : ℤ) - (2 ^ n : ℤ)))

end

end A147546.P6882183830339181191

namespace A147546

/-- `6*(a(n-1)-(3^n-2^n))` -/
def P6882183830339181191.Spec : Prop :=
  ∀ n, P6882183830339181191.a n = A147546 n

/-- Found by the tactic `generating_function`. -/
theorem P6882183830339181191.correct : P6882183830339181191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147546, Nat.add_sub_cancel, A147546.P6882183830339181191.a, A147546.P2460124782715602771.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147546

/-! ## A147546.P2200799582254354500

`3*(2*a(n-1)-A056182(n))` with `a(0)=7`
-/

namespace A147546.P2200799582254354500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  3 * (2 * a (n - 1) - A056182 n)

end

end A147546.P2200799582254354500

namespace A147546

/-- `3*(2*a(n-1)-A056182(n))` -/
def P2200799582254354500.Spec : Prop :=
  ∀ n, P2200799582254354500.a n = A147546 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2200799582254354500.correct : P2200799582254354500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147546] [A147546.P2200799582254354500.a, A147546.P2460124782715602771.a] [A056182, A056182.P12278696812602532658.a]

end A147546

/-! ## A147546.P13633028183417053132

`Δ[6*a(n-1)-(A094729(n+1)+2)]` with `a(0)=2`
-/

namespace A147546.P13633028183417053132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  6 * f1 (n - 1) - (A094729 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147546.P13633028183417053132

namespace A147546

/-- `Δ[6*a(n-1)-(A094729(n+1)+2)]` -/
def P13633028183417053132.Spec : Prop :=
  ∀ n, P13633028183417053132.a n = A147546 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13633028183417053132.correct : P13633028183417053132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147546] [A147546.P13633028183417053132.f1, A147546.P13633028183417053132.a, A147546.P2460124782715602771.a] [A094729, A094729.P13902128729243799292.a]

end A147546

/-!
# A147550: Smallest n-digit number m such that phi(m) is minimal.

The programs for A147550, there is no canonical definition to state claims against.
-/

/-! ## A147550.P17479761726812110750

`A002202(A073508(n+1)+ceil(A014430(n)/2))`
-/

namespace A147550.P17479761726812110750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002202 (A073508 (n + 1) + ⌈(A014430 n : ℚ) / 2⌉).toNat

end

end A147550.P17479761726812110750

/-!
# A147551: Minimum of A000010(m) where m is an n-digit number.

The programs for A147551, there is no canonical definition to state claims against.
-/

/-! ## A147551.P7403592308466762898

`A000010(A147550(n+1))`
-/

namespace A147551.P7403592308466762898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A147550 (n + 1)).toNat

end

end A147551.P7403592308466762898

/-!
# A147552: Consider the cellular automaton based on the f.c.c. lattice described in A151776; sequence gives number of ON cells in generation n that lie in the (x,y) plane.

The programs for A147552, there is no canonical definition to state claims against.
-/

/-! ## A147552.P7467592847792655705

`A151836(n)+a(n-1)` with `a(0)=0`
-/

namespace A147552.P7467592847792655705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A151836 n + a (n - 1)

end

end A147552.P7467592847792655705

/-! ## A147552.P17906821135352640637

`∑[A151836(round(sqrt(n²+1)))]-1`
-/

namespace A147552.P17906821135352640637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151836 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A147552.P17906821135352640637

/-! ## A147552.P908047855296735755

`∑[A151836(n)-a(A102683(n-1)!-1)]` with `a(0)=0`
-/

namespace A147552.P908047855296735755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A151836 n - f1 (Nat.factorial (A102683 (n - 1)).toNat - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147552.P908047855296735755

/-! ## A147552.P18323571595445927167

`∑[A057427(n)*A151836(A028310(n))]`
-/

namespace A147552.P18323571595445927167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A151836 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147552.P18323571595445927167

/-! ## A147552.P17679285716871536460

`∑[A151836(A028310(n))%A000603(n)]`
-/

namespace A147552.P17679285716871536460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151836 (A028310 n).toNat) (A000603 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147552.P17679285716871536460

/-!
# A147554: Primes p such that p^2 divides p.p.p where dot "." means concatenation.

The programs for A147554, there is no canonical definition to state claims against.
-/

/-! ## A147554.P11914584013049356991

`∩[A181086(n+1), A243162(n+1)]`
-/

namespace A147554.P11914584013049356991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243162 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147554.P11914584013049356991

/-!
# A147555: Smallest prime factor of prime(n)-th repunit number.

The programs for A147555, there is no canonical definition to state claims against.
-/

/-! ## A147555.P10945721788699062634

`A067063(A000040(n+1))`
-/

namespace A147555.P10945721788699062634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067063 (A000040 (n + 1)).toNat

end

end A147555.P10945721788699062634

/-! ## A147555.P1970603293358971786

`A067063(record[A051698(n)])`
-/

namespace A147555.P1970603293358971786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067063 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A147555.P1970603293358971786

/-!
# A147556: Largest prime factor of prime(n)-th repunit number.

The programs for A147556, the canonical program `A147556.P8024516643723424636` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147556 has offset 1).

The definition of A147556 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003020, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A147556.P8024516643723424636

`A003020(A000040(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A147556

/-- `A003020(A000040(n+1))` -/
def P8024516643723424636.Spec : Prop :=
  ∀ n, P8024516643723424636.a n = A147556 (n + 1)

theorem P8024516643723424636.correct : P8024516643723424636.Spec := by
  intro n
  simp only [A147556, Nat.add_sub_cancel]

end A147556

/-! ## A147556.P13989373985293657200

`A003020(p?[comp[n²]])`
-/

namespace A147556.P13989373985293657200
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003020 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A147556.P13989373985293657200

namespace A147556

/-- `A003020(p?[comp[n²]])` -/
def P13989373985293657200.Spec : Prop :=
  ∀ n, P13989373985293657200.a n = A147556 (n + 1)

end A147556

/-! ## A147556.P5133415953319063924

`A061075(p?[xor(1, n)+1])`
-/

namespace A147556.P5133415953319063924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061075 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A147556.P5133415953319063924

namespace A147556

/-- `A061075(p?[xor(1, n)+1])` -/
def P5133415953319063924.Spec : Prop :=
  ∀ n, P5133415953319063924.a n = A147556 (n + 1)

end A147556

/-!
# A147560: a(n) = 4*A046162(n+1).

The programs for A147560, the canonical program `A147560.P7607383619755191846` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147560 has offset 0).

The definition of A147560 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147560.P7639988704642709226

`ogf((4x+16x^2+12x^3+52x^4+52x^5+12x^6+16x^7+4x^8)/(1-3x^3+3x^6-x^9))`
-/

namespace A147560.P7639988704642709226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 16, 12, 52, 52, 12, 16, 4] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A147560.P7639988704642709226

namespace A147560

/-- `ogf((4x+16x^2+12x^3+52x^4+52x^5+12x^6+16x^7+4x^8)/(1-3x^3+3x^6-x^9))` -/
def P7639988704642709226.Spec : Prop :=
  ∀ n, P7639988704642709226.a n = A147560 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7639988704642709226.correct : P7639988704642709226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147560, Nat.add_sub_cancel, A147560.P7639988704642709226.a, A147560.P7607383619755191846.a, A046162, A046162.P5469186504329055245.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 4, 16, 12, 52, 52, 12, 16, 4] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] [1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, 4, 3, 13, 13, 3, 4, 1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] [1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147560

/-! ## A147560.P7607383619755191846

`4*A046162(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A147560

/-- `4*A046162(n+1)` -/
def P7607383619755191846.Spec : Prop :=
  ∀ n, P7607383619755191846.a n = A147560 n

theorem P7607383619755191846.correct : P7607383619755191846.Spec := by
  intro n
  simp only [A147560]

end A147560

/-! ## A147560.P9986072487642673

`lcm(3, (2*n)²)/3`
-/

namespace A147560.P9986072487642673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 ((2 * n) ^ 2) : ℚ) / 3

end

end A147560.P9986072487642673

namespace A147560

/-- `lcm(3, (2*n)²)/3` -/
def P9986072487642673.Spec : Prop :=
  ∀ n, P9986072487642673.a n = (A147560 n : ℚ)

end A147560

/-! ## A147560.P112707787678331670

`(2*n)²/gcd(3, n)`
-/

namespace A147560.P112707787678331670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℚ) / (Nat.gcd 3 n : ℚ)

end

end A147560.P112707787678331670

namespace A147560

/-- `(2*n)²/gcd(3, n)` -/
def P112707787678331670.Spec : Prop :=
  ∀ n, P112707787678331670.a n = (A147560 n : ℚ)

end A147560

/-! ## A147560.P4622826124895697506

`n/3*lcm(6, 4*n)`
-/

namespace A147560.P4622826124895697506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (Nat.lcm 6 (4 * n) : ℚ)

end

end A147560.P4622826124895697506

namespace A147560

/-- `n/3*lcm(6, 4*n)` -/
def P4622826124895697506.Spec : Prop :=
  ∀ n, P4622826124895697506.a n = (A147560 n : ℚ)

end A147560

/-! ## A147560.P15703519714717819658

`4*gcd(n², C(n², 3))`
-/

namespace A147560.P15703519714717819658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.gcd (n ^ 2) (Nat.choose (n ^ 2) 3)

end

end A147560.P15703519714717819658

namespace A147560

/-- `4*gcd(n², C(n², 3))` -/
def P15703519714717819658.Spec : Prop :=
  ∀ n, (P15703519714717819658.a n : ℤ) = A147560 n

end A147560

/-! ## A147560.P5371496242630355257

`2*n*gcd(2*n, ∑[(2*n)²])`
-/

namespace A147560.P5371496242630355257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.gcd (2 * n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A147560.P5371496242630355257

namespace A147560

/-- `2*n*gcd(2*n, ∑[(2*n)²])` -/
def P5371496242630355257.Spec : Prop :=
  ∀ n, (P5371496242630355257.a n : ℤ) = A147560 n

end A147560

/-! ## A147560.P14085656898625781407

`2*n*2*n/gcd(n+3, 2*n+3)`
-/

namespace A147560.P14085656898625781407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) * ((2 * n : ℚ) / (Nat.gcd (n + 3) (2 * n + 3) : ℚ))

end

end A147560.P14085656898625781407

namespace A147560

/-- `2*n*2*n/gcd(n+3, 2*n+3)` -/
def P14085656898625781407.Spec : Prop :=
  ∀ n, P14085656898625781407.a n = (A147560 n : ℚ)

end A147560

/-! ## A147560.P15233020543452199912

`4*n*A051176(n)`
-/

namespace A147560.P15233020543452199912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) * A051176 n

end

end A147560.P15233020543452199912

namespace A147560

/-- `4*n*A051176(n)` -/
def P15233020543452199912.Spec : Prop :=
  ∀ n, P15233020543452199912.a n = A147560 n

end A147560

/-! ## A147560.P4043842882983534786

`n*(A130724(n)+n)`
-/

namespace A147560.P4043842882983534786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A130724 n + (n : ℤ))

end

end A147560.P4043842882983534786

namespace A147560

/-- `n*(A130724(n)+n)` -/
def P4043842882983534786.Spec : Prop :=
  ∀ n, P4043842882983534786.a n = A147560 n

end A147560

/-! ## A147560.P2919076217573312749

`(2*n)²/A109007(n)`
-/

namespace A147560.P2919076217573312749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℚ) / (A109007 n : ℚ)

end

end A147560.P2919076217573312749

namespace A147560

/-- `(2*n)²/A109007(n)` -/
def P2919076217573312749.Spec : Prop :=
  ∀ n, P2919076217573312749.a n = (A147560 n : ℚ)

end A147560

/-! ## A147560.P533082772574451950

`gcd((2*n)², A265021(n))`
-/

namespace A147560.P533082772574451950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * n) ^ 2 : ℤ) (A265021 n)

end

end A147560.P533082772574451950

namespace A147560

/-- `gcd((2*n)², A265021(n))` -/
def P533082772574451950.Spec : Prop :=
  ∀ n, (P533082772574451950.a n : ℤ) = A147560 n

end A147560

/-! ## A147560.P9497425955206446194

`A046162(Δ[n²])`
-/

namespace A147560.P9497425955206446194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A147560.P9497425955206446194

namespace A147560

/-- `A046162(Δ[n²])` -/
def P9497425955206446194.Spec : Prop :=
  ∀ n, P9497425955206446194.a n = A147560 n

end A147560

/-! ## A147560.P1758143287596845298

`n*(A283443(2*n)+n)`
-/

namespace A147560.P1758143287596845298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A283443 (2 * n) + (n : ℤ))

end

end A147560.P1758143287596845298

namespace A147560

/-- `n*(A283443(2*n)+n)` -/
def P1758143287596845298.Spec : Prop :=
  ∀ n, P1758143287596845298.a n = A147560 n

end A147560

/-! ## A147560.P13043108937061076583

`2*n*A186101(A109044(n))`
-/

namespace A147560.P13043108937061076583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A186101 (A109044 n).toNat

end

end A147560.P13043108937061076583

namespace A147560

/-- `2*n*A186101(A109044(n))` -/
def P13043108937061076583.Spec : Prop :=
  ∀ n, P13043108937061076583.a n = A147560 n

end A147560

/-! ## A147560.P16903538290206290795

`2*n*A186101(A187601(2*n))`
-/

namespace A147560.P16903538290206290795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A186101 (A187601 (2 * n)).toNat

end

end A147560.P16903538290206290795

namespace A147560

/-- `2*n*A186101(A187601(2*n))` -/
def P16903538290206290795.Spec : Prop :=
  ∀ n, P16903538290206290795.a n = A147560 n

end A147560

/-! ## A147560.P13199698030388101154

`2*n*A130724(A109047(2*n))`
-/

namespace A147560.P13199698030388101154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A130724 (A109047 (2 * n)).toNat

end

end A147560.P13199698030388101154

namespace A147560

/-- `2*n*A130724(A109047(2*n))` -/
def P13199698030388101154.Spec : Prop :=
  ∀ n, P13199698030388101154.a n = A147560 n

end A147560

/-! ## A147560.P3970378523666525996

`n*A186101(A066393(A109044(n)))`
-/

namespace A147560.P3970378523666525996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A186101 (A066393 (A109044 n).toNat).toNat

end

end A147560.P3970378523666525996

namespace A147560

/-- `n*A186101(A066393(A109044(n)))` -/
def P3970378523666525996.Spec : Prop :=
  ∀ n, P3970378523666525996.a n = A147560 n

end A147560

/-! ## A147560.P5813834761972870313

`2*n*A146306(A016825(2*n+1))`
-/

namespace A147560.P5813834761972870313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A146306 (A016825 (2 * n + 1)).toNat

end

end A147560.P5813834761972870313

namespace A147560

/-- `2*n*A146306(A016825(2*n+1))` -/
def P5813834761972870313.Spec : Prop :=
  ∀ n, P5813834761972870313.a n = A147560 n

end A147560

/-! ## A147560.P5655269028677371280

`n*A051724(A317316(2*n))`
-/

namespace A147560.P5655269028677371280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A051724 (A317316 (2 * n)).toNat

end

end A147560.P5655269028677371280

namespace A147560

/-- `n*A051724(A317316(2*n))` -/
def P5655269028677371280.Spec : Prop :=
  ∀ n, P5655269028677371280.a n = A147560 n

end A147560

/-!
# A147561: Number of representations of n in the Fibonacci-squared base system. The columns are ..., 64, 25, 9, 4, 1, 1 = ..., 8^2, 5^2, 3^2, 2^2, 1^2, 1^2, i.e., the Fibonacci numbers A000045 squared. The 'digits' are 0, 1 or 2.

The programs for A147561, there is no canonical definition to state claims against.
-/

/-! ## A147561.P4963018609559530247

`p?[∑[A143621(A303667(n))]]`
-/

namespace A147561.P4963018609559530247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143621 (A303667 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A147561.P4963018609559530247

/-! ## A147561.P8159939055721315857

`p?[A284559(n)%A091325(n+1)]`
-/

namespace A147561.P8159939055721315857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A284559 n) (A091325 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A147561.P8159939055721315857

/-! ## A147561.P12214167713345499387

`A053669(A274651(n+1)^A323224(n+3))`
-/

namespace A147561.P12214167713345499387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (SequenceMachineLib.roundAway ((A274651 (n + 1) : ℚ) ^ (A323224 (n + 3) : ℤ))).toNat

end

end A147561.P12214167713345499387

/-!
# A147562: Number of "ON" cells at n-th stage in the "Ulam-Warburton" two-dimensional cellular automaton.

The programs for A147562, the canonical program `A147562.P880216132473412622` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147562 has offset 0).

The definition of A147562 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A323650, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A147562.P880216132473412622

`A323650(2*n)/3`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A147562

/-- `A323650(2*n)/3` -/
def P880216132473412622.Spec : Prop :=
  ∀ n, P880216132473412622.a n = (A147562 n : ℚ)

end A147562

/-! ## A147562.P3494046025191388373

`floor(A160410(n)/3)`
-/

namespace A147562.P3494046025191388373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A160410 n : ℚ) / 3⌋

end

end A147562.P3494046025191388373

namespace A147562

/-- `floor(A160410(n)/3)` -/
def P3494046025191388373.Spec : Prop :=
  ∀ n, P3494046025191388373.a n = A147562 n

end A147562

/-! ## A147562.P15111040378003595116

`A147582(n)+a(n-1)` with `a(0)=0`
-/

namespace A147562.P15111040378003595116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A147582 n + a (n - 1)

end

end A147562.P15111040378003595116

namespace A147562

/-- `A147582(n)+a(n-1)` -/
def P15111040378003595116.Spec : Prop :=
  ∀ n, P15111040378003595116.a n = A147562 n

end A147562

/-! ## A147562.P10275344230221543547

`∑[A147582(round(sqrt(n²+1)))]-1`
-/

namespace A147562.P10275344230221543547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147582 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A147562.P10275344230221543547

namespace A147562

/-- `∑[A147582(round(sqrt(n²+1)))]-1` -/
def P10275344230221543547.Spec : Prop :=
  ∀ n, P10275344230221543547.a n = A147562 n

end A147562

/-! ## A147562.P14435698547082209924

`A160410(n)/2-A151917(n)`
-/

namespace A147562.P14435698547082209924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160410 n : ℚ) / 2 - (A151917 n : ℚ)

end

end A147562.P14435698547082209924

namespace A147562

/-- `A160410(n)/2-A151917(n)` -/
def P14435698547082209924.Spec : Prop :=
  ∀ n, P14435698547082209924.a n = (A147562 n : ℚ)

end A147562

/-! ## A147562.P3317095944491921606

`A390468(n)+A390468(n)-A139250(n)`
-/

namespace A147562.P3317095944491921606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390468 n + (A390468 n - A139250 n)

end

end A147562.P3317095944491921606

namespace A147562

/-- `A390468(n)+A390468(n)-A139250(n)` -/
def P3317095944491921606.Spec : Prop :=
  ∀ n, P3317095944491921606.a n = A147562 n

end A147562

/-! ## A147562.P14797878620530040182

`record[A151920(C(n, a(n-1)))]` with `a(0)=0, a(1)=1`
-/

namespace A147562.P14797878620530040182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A151920 (Nat.choose n (f1 (n - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147562.P14797878620530040182

namespace A147562

/-- `record[A151920(C(n, a(n-1)))]` -/
def P14797878620530040182.Spec : Prop :=
  ∀ n, P14797878620530040182.a n = A147562 n

end A147562

/-! ## A147562.P6423995523096885993

`floor(A151917(2*n)/2)`
-/

namespace A147562.P6423995523096885993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A151917 (2 * n) : ℚ) / 2⌋

end

end A147562.P6423995523096885993

namespace A147562

/-- `floor(A151917(2*n)/2)` -/
def P6423995523096885993.Spec : Prop :=
  ∀ n, P6423995523096885993.a n = A147562 n

end A147562

/-! ## A147562.P12478148678587257949

`A160410(n)-A151917(2*n)`
-/

namespace A147562.P12478148678587257949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160410 n - A151917 (2 * n)

end

end A147562.P12478148678587257949

namespace A147562

/-- `A160410(n)-A151917(2*n)` -/
def P12478148678587257949.Spec : Prop :=
  ∀ n, P12478148678587257949.a n = A147562 n

end A147562

/-! ## A147562.P7462262920378416857

`A151920(2*n)-A147582(n+1)`
-/

namespace A147562.P7462262920378416857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151920 (2 * n) - A147582 (n + 1)

end

end A147562.P7462262920378416857

namespace A147562

/-- `A151920(2*n)-A147582(n+1)` -/
def P7462262920378416857.Spec : Prop :=
  ∀ n, P7462262920378416857.a n = A147562 n

end A147562

/-! ## A147562.P13128284111896568464

`A151917(A005843(n))-2*A151917(n)`
-/

namespace A147562.P13128284111896568464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151917 (A005843 n).toNat - 2 * A151917 n

end

end A147562.P13128284111896568464

namespace A147562

/-- `A151917(A005843(n))-2*A151917(n)` -/
def P13128284111896568464.Spec : Prop :=
  ∀ n, P13128284111896568464.a n = A147562 n

end A147562

/-! ## A147562.P18280518715307498725

`record[A151920(n)-A147582(n+1)]`
-/

namespace A147562.P18280518715307498725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151920 n - A147582 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147562.P18280518715307498725

namespace A147562

/-- `record[A151920(n)-A147582(n+1)]` -/
def P18280518715307498725.Spec : Prop :=
  ∀ n, P18280518715307498725.a n = A147562 n

end A147562

/-! ## A147562.P2453810671396501056

`A160164(n)-A255166(n)`
-/

namespace A147562.P2453810671396501056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160164 n - A255166 n

end

end A147562.P2453810671396501056

namespace A147562

/-- `A160164(n)-A255166(n)` -/
def P2453810671396501056.Spec : Prop :=
  ∀ n, P2453810671396501056.a n = A147562 n

end A147562

/-! ## A147562.P10797336319250460888

`A139250(n)+A139250(n)-A255166(n)`
-/

namespace A147562.P10797336319250460888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139250 n + (A139250 n - A255166 n)

end

end A147562.P10797336319250460888

namespace A147562

/-- `A139250(n)+A139250(n)-A255166(n)` -/
def P10797336319250460888.Spec : Prop :=
  ∀ n, P10797336319250460888.a n = A147562 n

end A147562

/-! ## A147562.P10643824885939362997

`A187223(n)+A187220(n)`
-/

namespace A147562.P10643824885939362997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187223 n + A187220 n

end

end A147562.P10643824885939362997

namespace A147562

/-- `A187223(n)+A187220(n)` -/
def P10643824885939362997.Spec : Prop :=
  ∀ n, P10643824885939362997.a n = A147562 n

end A147562

/-! ## A147562.P6032517570295068109

`A187220(n+1)-A187564(n+1)`
-/

namespace A147562.P6032517570295068109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187220 (n + 1) - A187564 (n + 1)

end

end A147562.P6032517570295068109

namespace A147562

/-- `A187220(n+1)-A187564(n+1)` -/
def P6032517570295068109.Spec : Prop :=
  ∀ n, P6032517570295068109.a n = A147562 n

end A147562

/-! ## A147562.P384557588460622924

`A151920(2*n)-A079315(2*n+1)`
-/

namespace A147562.P384557588460622924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151920 (2 * n) - A079315 (2 * n + 1)

end

end A147562.P384557588460622924

namespace A147562

/-- `A151920(2*n)-A079315(2*n+1)` -/
def P384557588460622924.Spec : Prop :=
  ∀ n, P384557588460622924.a n = A147562 n

end A147562

/-! ## A147562.P12165073290283921590

`A151917(n)+A183060(n)-n`
-/

namespace A147562.P12165073290283921590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151917 n + (A183060 n - (n : ℤ))

end

end A147562.P12165073290283921590

namespace A147562

/-- `A151917(n)+A183060(n)-n` -/
def P12165073290283921590.Spec : Prop :=
  ∀ n, P12165073290283921590.a n = A147562 n

end A147562

/-! ## A147562.P5397267741784286496

`A130665(4*n)-(A151917(4*n)+A130665(2*n))`
-/

namespace A147562.P5397267741784286496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130665 (4 * n) - (A151917 (4 * n) + A130665 (2 * n))

end

end A147562.P5397267741784286496

namespace A147562

/-- `A130665(4*n)-(A151917(4*n)+A130665(2*n))` -/
def P5397267741784286496.Spec : Prop :=
  ∀ n, P5397267741784286496.a n = A147562 n

end A147562

/-! ## A147562.P4151118442381475205

`A079317(2*n)-A147582(n+1)`
-/

namespace A147562.P4151118442381475205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079317 (2 * n) - A147582 (n + 1)

end

end A147562.P4151118442381475205

namespace A147562

/-- `A079317(2*n)-A147582(n+1)` -/
def P4151118442381475205.Spec : Prop :=
  ∀ n, P4151118442381475205.a n = A147562 n

end A147562

/-!
# A147565: Triangle, T(n, k) = coefficients [x^k]( p(x, n) ), where p(x, n) = (1/2)*( (1+x)^n + 2^n*(1-x)^(n+1)*LerchPhi(x, -n, 1/2) ), read by rows.

The programs for A147565, the canonical program `A147565.P5558066993149349712` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147565 has offset 0).

The definition of A147565 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A147565.P5558066993149349712

`(A060187(n+1)+A007318(n))/2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A147565

/-- `(A060187(n+1)+A007318(n))/2` -/
def P5558066993149349712.Spec : Prop :=
  ∀ n, P5558066993149349712.a n = (A147565 n : ℚ)

end A147565

/-! ## A147565.P16518522030183857379

`(A168551(n)+A141689(n+1))/2`
-/

namespace A147565.P16518522030183857379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168551 n + A141689 (n + 1) : ℚ) / 2

end

end A147565.P16518522030183857379

namespace A147565

/-- `(A168551(n)+A141689(n+1))/2` -/
def P16518522030183857379.Spec : Prop :=
  ∀ n, P16518522030183857379.a n = (A147565 n : ℚ)

end A147565

/-! ## A147565.P10815227630039574214

`(A060187(n+1)+sqrt(A008459(n)))/2`
-/

namespace A147565.P10815227630039574214
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A060187 (n + 1) : ℝ) + Real.sqrt (A008459 n : ℝ)) / 2

end

end A147565.P10815227630039574214

namespace A147565

/-- `(A060187(n+1)+sqrt(A008459(n)))/2` -/
def P10815227630039574214.Spec : Prop :=
  ∀ n, P10815227630039574214.a n = (A147565 n : ℝ)

end A147565

/-! ## A147565.P3689844432367833599

`(A060187(n+1)+A028326(n)/2)/2`
-/

namespace A147565.P3689844432367833599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A060187 (n + 1) : ℚ) + (A028326 n : ℚ) / 2) / 2

end

end A147565.P3689844432367833599

namespace A147565

/-- `(A060187(n+1)+A028326(n)/2)/2` -/
def P3689844432367833599.Spec : Prop :=
  ∀ n, P3689844432367833599.a n = (A147565 n : ℚ)

end A147565

/-! ## A147565.P9269983831993796863

`A154334(n)-A290448(n)`
-/

namespace A147565.P9269983831993796863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154334 n - A290448 n

end

end A147565.P9269983831993796863

namespace A147565

/-- `A154334(n)-A290448(n)` -/
def P9269983831993796863.Spec : Prop :=
  ∀ n, P9269983831993796863.a n = A147565 n

end A147565

/-! ## A147565.P11633579838177230

`A007318(n)+A154337(n)-A168551(n)`
-/

namespace A147565.P11633579838177230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A154337 n - A168551 n)

end

end A147565.P11633579838177230

namespace A147565

/-- `A007318(n)+A154337(n)-A168551(n)` -/
def P11633579838177230.Spec : Prop :=
  ∀ n, P11633579838177230.a n = A147565 n

end A147565

/-! ## A147565.P9173312023141707988

`A007318(n)+A154334(n)-A141689(n+1)`
-/

namespace A147565.P9173312023141707988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A154334 n - A141689 (n + 1))

end

end A147565.P9173312023141707988

namespace A147565

/-- `A007318(n)+A154334(n)-A141689(n+1)` -/
def P9173312023141707988.Spec : Prop :=
  ∀ n, P9173312023141707988.a n = A147565 n

end A147565

/-! ## A147565.P1149050455521746166

`(A060187(n+1)+A014682(A028326(n)))/2`
-/

namespace A147565.P1149050455521746166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060187 (n + 1) + A014682 (A028326 n).toNat : ℚ) / 2

end

end A147565.P1149050455521746166

namespace A147565

/-- `(A060187(n+1)+A014682(A028326(n)))/2` -/
def P1149050455521746166.Spec : Prop :=
  ∀ n, P1149050455521746166.a n = (A147565 n : ℚ)

end A147565

/-! ## A147565.P11993884914470078572

`A262226(A061579(n))+A162590(n)`
-/

namespace A147565.P11993884914470078572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262226 (A061579 n).toNat + A162590 n

end

end A147565.P11993884914470078572

namespace A147565

/-- `A262226(A061579(n))+A162590(n)` -/
def P11993884914470078572.Spec : Prop :=
  ∀ n, P11993884914470078572.a n = A147565 n

end A147565

/-! ## A147565.P4871496630863894404

`A262227(n)+abs(A141665(n))`
-/

namespace A147565.P4871496630863894404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262227 n + |A141665 n|

end

end A147565.P4871496630863894404

namespace A147565

/-- `A262227(n)+abs(A141665(n))` -/
def P4871496630863894404.Spec : Prop :=
  ∀ n, P4871496630863894404.a n = A147565 n

end A147565

/-!
# A147566: Triangle, T(n, k) = coefficients [x^k]( p(x,n) ), where p(x, n) = (x+1)^n for n < 2, otherwise (x+1)^n + x*((1+x)^(n-2) + 2^(n-2)*(1-x)^(n-1)*LerchPhi(x, 2-n, 1/2)), read by rows.

The programs for A147566, there is no canonical definition to state claims against.
-/

/-! ## A147566.P12977022924548115566

`A014473(n)+A000005(A156045(n)²)`
-/

namespace A147566.P12977022924548115566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + A000005 (A156045 n ^ 2).toNat

end

end A147566.P12977022924548115566

/-! ## A147566.P4550234621387687764

`A000005(A156045(n)²)-(1-A007318(n))`
-/

namespace A147566.P4550234621387687764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A156045 n ^ 2).toNat - (1 - A007318 n)

end

end A147566.P4550234621387687764

/-! ## A147566.P6646892286315922234

`A004861(A007318(n))+A000005(A156045(n)²)`
-/

namespace A147566.P6646892286315922234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004861 (A007318 n).toNat + A000005 (A156045 n ^ 2).toNat

end

end A147566.P6646892286315922234

/-! ## A147566.P4828342305300369196

`A130067(A143087(n))`
-/

namespace A147566.P4828342305300369196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130067 (A143087 n).toNat

end

end A147566.P4828342305300369196

/-! ## A147566.P1581526550923657848

`A120677(A180959(n))`
-/

namespace A147566.P1581526550923657848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120677 (A180959 n).toNat

end

end A147566.P1581526550923657848

/-!
# A147567: a(n) = a(n-4) - a(n-8).

The programs for A147567, the canonical program `A147567.P2452866127648055267` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147567 has offset 0).

The definition of A147567 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-4)-a(n-8)` (program `A147567.P2452866127648055267`, by `A147567.P2452866127648055267.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147567.P2452866127648055267

`a(n-4)-a(n-8)` with `a(0)=2, a(1)=1, a(2)=3, a(3)=4, a(4)=1, a(5)=2, a(6)=-1, a(7)=3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147567

/-- `a(n-4)-a(n-8)` -/
def P2452866127648055267.Spec : Prop :=
  ∀ n, P2452866127648055267.a n = A147567 n

theorem P2452866127648055267.correct : P2452866127648055267.Spec := by
  intro n
  simp only [A147567]

end A147567

/-!
# A147568: a(n) = 2*A000695(n)+3.

The programs for A147568, the canonical program `A147568.P4088074706858455040` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147568 has offset 0).

The definition of A147568 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000695, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A147568.P4088074706858455040

`2*A000695(n)+3`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A147568

/-- `2*A000695(n)+3` -/
def P4088074706858455040.Spec : Prop :=
  ∀ n, P4088074706858455040.a n = A147568 n

theorem P4088074706858455040.correct : P4088074706858455040.Spec := by
  intro n
  simp only [A147568]

end A147568

/-! ## A147568.P8656351063896295976

`∑[ceil(xor(n, -n)²/3)]+3`
-/

namespace A147568.P8656351063896295976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-(n : ℤ)) ^ 2 : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A147568.P8656351063896295976

namespace A147568

/-- `∑[ceil(xor(n, -n)²/3)]+3` -/
def P8656351063896295976.Spec : Prop :=
  ∀ n, P8656351063896295976.a n = A147568 n

end A147568

/-! ## A147568.P7126893181439555559

`∑[∑{d}[and(n, -n), #²]+1]+2`
-/

namespace A147568.P7126893181439555559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, d ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A147568.P7126893181439555559

namespace A147568

/-- `∑[∑{d}[and(n, -n), #²]+1]+2` -/
def P7126893181439555559.Spec : Prop :=
  ∀ n, (P7126893181439555559.a n : ℤ) = A147568 n

end A147568

/-! ## A147568.P16131861852992744117

`a(n-1)+(xor(n, -n)²+2)/3` with `a(0)=3`
-/

namespace A147568.P16131861852992744117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (Int.xor (n : ℤ) (-(n : ℤ)) ^ 2 + 2 : ℚ) / 3

end

end A147568.P16131861852992744117

namespace A147568

/-- `a(n-1)+(xor(n, -n)²+2)/3` -/
def P16131861852992744117.Spec : Prop :=
  ∀ n, P16131861852992744117.a n = (A147568 n : ℚ)

end A147568

/-! ## A147568.P17622625500121323914

`2*(2*∑[and(n, -n)²]+n)/3+3`
-/

namespace A147568.P17622625500121323914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (((2 * (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ) : ℤ) : ℚ) / 3) + 3

end

end A147568.P17622625500121323914

namespace A147568

/-- `2*(2*∑[and(n, -n)²]+n)/3+3` -/
def P17622625500121323914.Spec : Prop :=
  ∀ n, P17622625500121323914.a n = (A147568 n : ℚ)

end A147568

/-! ## A147568.P8853994964973334955

`or(1, 3*a(n-1)+1-2*a(and(n, n-1)))` with `a(0)=3`
-/

namespace A147568.P8853994964973334955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  Int.lor 1 (3 * a (n - 1) + 1 - 2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat)

end

end A147568.P8853994964973334955

namespace A147568

/-- `or(1, 3*a(n-1)+1-2*a(and(n, n-1)))` -/
def P8853994964973334955.Spec : Prop :=
  ∀ n, P8853994964973334955.a n = A147568 n

end A147568

/-! ## A147568.P16197182981478675937

`xor(1, 3*a(n-1)+1-2*a(and(n, n-1)))` with `a(0)=3`
-/

namespace A147568.P16197182981478675937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  Int.xor 1 (3 * a (n - 1) + 1 - 2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat)

end

end A147568.P16197182981478675937

namespace A147568

/-- `xor(1, 3*a(n-1)+1-2*a(and(n, n-1)))` -/
def P16197182981478675937.Spec : Prop :=
  ∀ n, P16197182981478675937.a n = A147568 n

end A147568

/-! ## A147568.P7613326457700896648

`1-(a(n-1)+xor(3*(1-a(n-1)), a(n-1)))` with `a(0)=3`
-/

namespace A147568.P7613326457700896648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  1 - (a (n - 1) + Int.xor (3 * (1 - a (n - 1))) (a (n - 1)))

end

end A147568.P7613326457700896648

namespace A147568

/-- `1-(a(n-1)+xor(3*(1-a(n-1)), a(n-1)))` -/
def P7613326457700896648.Spec : Prop :=
  ∀ n, P7613326457700896648.a n = A147568 n

end A147568

/-! ## A147568.P6685622630934962032

`1-xor(3*(1-a(n-1)), a(n-1))-a(n-1)` with `a(0)=3`
-/

namespace A147568.P6685622630934962032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  1 - Int.xor (3 * (1 - a (n - 1))) (a (n - 1)) - a (n - 1)

end

end A147568.P6685622630934962032

namespace A147568

/-- `1-xor(3*(1-a(n-1)), a(n-1))-a(n-1)` -/
def P6685622630934962032.Spec : Prop :=
  ∀ n, P6685622630934962032.a n = A147568 n

end A147568

/-! ## A147568.P13605929759018244409

`A062880(n)+3`
-/

namespace A147568.P13605929759018244409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062880 n + 3

end

end A147568.P13605929759018244409

namespace A147568

/-- `A062880(n)+3` -/
def P13605929759018244409.Spec : Prop :=
  ∀ n, P13605929759018244409.a n = A147568 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13605929759018244409.correct : P13605929759018244409.Spec := by
  sequence_tactic Tactics.offset_window_closers [A147568] [A147568.P13605929759018244409.a, A147568.P4088074706858455040.a] []

end A147568

/-! ## A147568.P10106591982657815292

`A145812(n+1)+2`
-/

namespace A147568.P10106591982657815292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145812 (n + 1) + 2

end

end A147568.P10106591982657815292

namespace A147568

/-- `A145812(n+1)+2` -/
def P10106591982657815292.Spec : Prop :=
  ∀ n, P10106591982657815292.a n = A147568 n

end A147568

/-! ## A147568.P751776357393806725

`2*A098871(n)+1`
-/

namespace A147568.P751776357393806725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A098871 n + 1

end

end A147568.P751776357393806725

namespace A147568

/-- `2*A098871(n)+1` -/
def P751776357393806725.Spec : Prop :=
  ∀ n, P751776357393806725.a n = A147568 n

/-- Found by the tactic `unfold_references`. -/
theorem P751776357393806725.correct : P751776357393806725.Spec := by
  intro n
  simp only [A147568, Nat.add_sub_cancel, A147568.P751776357393806725.a, A147568.P4088074706858455040.a, A000695, A000695.P14587171459336407380.a, A098871, A098871.P11206898626946488056.a, A145812, A145812.P4139239826099623968.f1, A145812.P4139239826099623968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A147568

/-! ## A147568.P6546254202865495441

`A127988(n)/4+3`
-/

namespace A147568.P6546254202865495441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127988 n : ℚ) / 4 + 3

end

end A147568.P6546254202865495441

namespace A147568

/-- `A127988(n)/4+3` -/
def P6546254202865495441.Spec : Prop :=
  ∀ n, P6546254202865495441.a n = (A147568 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6546254202865495441.correct : P6546254202865495441.Spec := by
  intro n
  simp only [A147568, Nat.add_sub_cancel, A147568.P6546254202865495441.a, A147568.P4088074706858455040.a, A000695, A000695.P14587171459336407380.a, A127988, A127988.P16825810271688874760.a, A145812, A145812.P4139239826099623968.f1, A145812.P4139239826099623968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A147568

/-! ## A147568.P12348663164900543218

`(A145818(n+1)+5)/2`
-/

namespace A147568.P12348663164900543218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145818 (n + 1) + 5 : ℚ) / 2

end

end A147568.P12348663164900543218

namespace A147568

/-- `(A145818(n+1)+5)/2` -/
def P12348663164900543218.Spec : Prop :=
  ∀ n, P12348663164900543218.a n = (A147568 n : ℚ)

end A147568

/-! ## A147568.P7617456511238750498

`2/3*A001196(n)+3`
-/

namespace A147568.P7617456511238750498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A001196 n : ℚ) + 3

end

end A147568.P7617456511238750498

namespace A147568

/-- `2/3*A001196(n)+3` -/
def P7617456511238750498.Spec : Prop :=
  ∀ n, P7617456511238750498.a n = (A147568 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7617456511238750498.correct : P7617456511238750498.Spec := by
  intro n
  simp only [A147568, Nat.add_sub_cancel, A147568.P7617456511238750498.a, A147568.P4088074706858455040.a, A000695, A000695.P14587171459336407380.a, A001196, A001196.P5634847783591410852.a, A145812, A145812.P4139239826099623968.f1, A145812.P4139239826099623968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A147568

/-! ## A147568.P16566168744583098177

`xor(A010705(n), A062880(n))`
-/

namespace A147568.P16566168744583098177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010705 n) (A062880 n)

end

end A147568.P16566168744583098177

namespace A147568

/-- `xor(A010705(n), A062880(n))` -/
def P16566168744583098177.Spec : Prop :=
  ∀ n, P16566168744583098177.a n = A147568 n

end A147568

/-! ## A147568.P15974318501052031542

`A000695(n)+A098871(n)+2`
-/

namespace A147568.P15974318501052031542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n + (A098871 n + 2)

end

end A147568.P15974318501052031542

namespace A147568

/-- `A000695(n)+A098871(n)+2` -/
def P15974318501052031542.Spec : Prop :=
  ∀ n, P15974318501052031542.a n = A147568 n

/-- Found by the tactic `unfold_references`. -/
theorem P15974318501052031542.correct : P15974318501052031542.Spec := by
  intro n
  simp only [A147568, Nat.add_sub_cancel, A147568.P15974318501052031542.a, A147568.P4088074706858455040.a, A000695, A000695.P14587171459336407380.a, A098871, A098871.P11206898626946488056.a, A145812, A145812.P4139239826099623968.f1, A145812.P4139239826099623968.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A147568

/-! ## A147568.P11754735587513805480

`A212591(Δ[n²])+3`
-/

namespace A147568.P11754735587513805480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212591 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 3

end

end A147568.P11754735587513805480

namespace A147568

/-- `A212591(Δ[n²])+3` -/
def P11754735587513805480.Spec : Prop :=
  ∀ n, P11754735587513805480.a n = A147568 n

end A147568

/-! ## A147568.P6946580210108874374

`2*A023717(A003278(n+1))+1`
-/

namespace A147568.P6946580210108874374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023717 (A003278 (n + 1)).toNat + 1

end

end A147568.P6946580210108874374

namespace A147568

/-- `2*A023717(A003278(n+1))+1` -/
def P6946580210108874374.Spec : Prop :=
  ∀ n, P6946580210108874374.a n = A147568 n

end A147568

/-!
# A147569: a(n) = sigma(A020492(n)).

The programs for A147569, there is no canonical definition to state claims against.
-/

/-! ## A147569.P15157275152938257476

`A000203(A020492(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A147569.P15157275152938257476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A020492 (n + 1)).toNat

end

end A147569.P15157275152938257476

/-! ## A147569.P9304730879443028004

`A023897(1+n)*A147570(n+1)`
-/

namespace A147569.P9304730879443028004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023897 (1 + n) * A147570 (n + 1)

end

end A147569.P9304730879443028004

/-! ## A147569.P18081604273148181744

`∑{d}[A020492(1+n), #]`
-/

namespace A147569.P18081604273148181744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A147569.P18081604273148181744

/-! ## A147569.P433119548658898407

`∑{d}[∩[A015765(n+1), A015769(n+1)], #]`
-/

namespace A147569.P433119548658898407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015765 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015769 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A147569.P433119548658898407

/-! ## A147569.P9465056722356364281

`∑{d}[∩[A015769(n+1), A015771(n+1)], #]`
-/

namespace A147569.P9465056722356364281
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015769 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015771 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A147569.P9465056722356364281

/-! ## A147569.P7703644605005571294

`∑{d}[∪[A076375(n+1), A076484(n+1)], #]`
-/

namespace A147569.P7703644605005571294
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076375 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076484 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A147569.P7703644605005571294

/-! ## A147569.P733758618198800270

`A000010(A020492(n+1))*A023897(n+1)`
-/

namespace A147569.P733758618198800270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A020492 (n + 1)).toNat * A023897 (n + 1)

end

end A147569.P733758618198800270

/-!
# A147570: a(n) = phi(A020492(n)).

The programs for A147570, there is no canonical definition to state claims against.
-/

/-! ## A147570.P14900966119717212866

`A000010(A020492(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A147570.P14900966119717212866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A020492 (n + 1)).toNat

end

end A147570.P14900966119717212866

/-! ## A147570.P9091752952927417526

`A147569(n+1)/A023897(n+1)`
-/

namespace A147570.P9091752952927417526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147569 (n + 1) : ℚ) / (A023897 (n + 1) : ℚ)

end

end A147570.P9091752952927417526

/-! ## A147570.P6725427237837038132

`∑{d}[A020492(n+1), #/A023897(n+1)]`
-/

namespace A147570.P6725427237837038132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) / (A023897 (n + 1) : ℚ)

end

end A147570.P6725427237837038132

/-! ## A147570.P15443537477139674430

`A000203(A020492(n+1))/A023897(n+1)`
-/

namespace A147570.P15443537477139674430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A020492 (n + 1)).toNat : ℚ) / (A023897 (n + 1) : ℚ)

end

end A147570.P15443537477139674430

/-!
# A147571: Numbers with exactly 4 distinct prime divisors {2,3,5,7}.

The programs for A147571, there is no canonical definition to state claims against.
-/

/-! ## A147571.P13279293426598020350

`210*A002473(n+1)`
-/

namespace A147571.P13279293426598020350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  210 * A002473 (n + 1)

end

end A147571.P13279293426598020350

/-! ## A147571.P9444003006953291255

`30*A080194(n+1)`
-/

namespace A147571.P9444003006953291255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * A080194 (n + 1)

end

end A147571.P9444003006953291255

/-! ## A147571.P3830664349309207775

`7*10*A085126(n+1)`
-/

namespace A147571.P3830664349309207775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (10 * A085126 (n + 1))

end

end A147571.P3830664349309207775

/-! ## A147571.P14810650345177702251

`30*7*A085125(n+1)/2`
-/

namespace A147571.P14810650345177702251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  30 * (7 * ((A085125 (n + 1) : ℚ) / 2))

end

end A147571.P14810650345177702251

/-! ## A147571.P13672039089865283971

`∩[A055932(n+1), A080194(n+1)]`
-/

namespace A147571.P13672039089865283971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P13672039089865283971

/-! ## A147571.P2887083883877649928

`∩[A063996(n+1), A080194(n+1)]`
-/

namespace A147571.P2887083883877649928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P2887083883877649928

/-! ## A147571.P15745211483787823788

`∩[A063996(n+1), A085128(n+1)]`
-/

namespace A147571.P15745211483787823788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085128 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P15745211483787823788

/-! ## A147571.P12334442118012738276

`lcm(A080194(n+1), A249674(A002473(n+1)))`
-/

namespace A147571.P12334442118012738276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A080194 (n + 1)) (A249674 (A002473 (n + 1)).toNat)

end

end A147571.P12334442118012738276

/-! ## A147571.P4913977300535644512

`∩[2*A212665(n+1), A085129(n+1)]`
-/

namespace A147571.P4913977300535644512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A212665 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P4913977300535644512

/-! ## A147571.P4480085852194049179

`70*A057353(A085127(n+1))`
-/

namespace A147571.P4480085852194049179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  70 * A057353 (A085127 (n + 1)).toNat

end

end A147571.P4480085852194049179

/-! ## A147571.P11849324794696703035

`∩[A085125(n+1), A212665(n+1)]`
-/

namespace A147571.P11849324794696703035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212665 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P11849324794696703035

/-! ## A147571.P3076735121104161177

`∩[A085129(n+1), A212665(n+1)]`
-/

namespace A147571.P3076735121104161177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085129 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212665 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P3076735121104161177

/-! ## A147571.P15655730722549671919

`A249674(A080194(n+1))`
-/

namespace A147571.P15655730722549671919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249674 (A080194 (n + 1)).toNat

end

end A147571.P15655730722549671919

/-! ## A147571.P16969262372775082886

`∩[A080194(n+1), A226944(n+1)]`
-/

namespace A147571.P16969262372775082886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147571.P16969262372775082886

/-! ## A147571.P16151049478827118396

`filter[A085128(n+1), A358755(#)]`
-/

namespace A147571.P16151049478827118396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358755 (f1 j).toNat = 1) n)

end

end A147571.P16151049478827118396

/-!
# A147572: Numbers with exactly 5 distinct prime divisors {2,3,5,7,11}.

The programs for A147572, there is no canonical definition to state claims against.
-/

/-! ## A147572.P10446986599057810077

`210*A080195(n+1)`
-/

namespace A147572.P10446986599057810077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  210 * A080195 (n + 1)

end

end A147572.P10446986599057810077

/-! ## A147572.P5656830184371730043

`11*A051038(n+1)*210`
-/

namespace A147572.P5656830184371730043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A051038 (n + 1) * 210

end

end A147572.P5656830184371730043

/-! ## A147572.P1827746771216740277

`record[11*A052126(11*(n+1))]*210`
-/

namespace A147572.P1827746771216740277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A052126 (11 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * 210

end

end A147572.P1827746771216740277

/-! ## A147572.P14561565687200086572

`A249674(∩[A080195(n+1), A008589(n)])`
-/

namespace A147572.P14561565687200086572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008589 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249674 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A147572.P14561565687200086572

/-!
# A147576: Numbers with exactly 3 distinct odd prime divisors {3,5,7}.

The programs for A147576, there is no canonical definition to state claims against.
-/

/-! ## A147576.P10338282021224327923

`105*A108347(n+1)`
-/

namespace A147576.P10338282021224327923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  105 * A108347 (n + 1)

end

end A147576.P10338282021224327923

/-! ## A147576.P17986671260154951111

`∩[A085128(n+1), A361908(n+1)]`
-/

namespace A147576.P17986671260154951111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P17986671260154951111

/-! ## A147576.P1494075495618288847

`∩[A080194(n+1), A363523(n+1)]`
-/

namespace A147576.P1494075495618288847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P1494075495618288847

/-! ## A147576.P5978353697241006503

`∩[A325198(n+1), A363523(n+1)]`
-/

namespace A147576.P5978353697241006503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325198 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P5978353697241006503

/-! ## A147576.P10934918720515776543

`∩[A361908(n+1), A363523(n+1)]`
-/

namespace A147576.P10934918720515776543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363523 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P10934918720515776543

/-! ## A147576.P18336591259660700448

`∩[A078327(n+1), A080194(n+1)]`
-/

namespace A147576.P18336591259660700448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P18336591259660700448

/-! ## A147576.P2153567635643665589

`∩[A002473(n+1), A088595(n+1)]`
-/

namespace A147576.P2153567635643665589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P2153567635643665589

/-! ## A147576.P1422892672094462757

`∩[A080194(n+1), A088595(n+1)]`
-/

namespace A147576.P1422892672094462757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P1422892672094462757

/-! ## A147576.P257269564436639947

`∩[A085126(n+1), A088595(n+1)]`
-/

namespace A147576.P257269564436639947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P257269564436639947

/-! ## A147576.P10663939527272879578

`∩[A085128(n+1), A088595(n+1)]`
-/

namespace A147576.P10663939527272879578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P10663939527272879578

/-! ## A147576.P10045347858251888507

`∩[A088595(n+1), A108347(n+1)]`
-/

namespace A147576.P10045347858251888507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108347 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P10045347858251888507

/-! ## A147576.P14078652359527487264

`∩[A088595(n+1), A342950(n+1)]`
-/

namespace A147576.P14078652359527487264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342950 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P14078652359527487264

/-! ## A147576.P8233775459408131145

`∩[A057254(n+1), A088595(n+1)]`
-/

namespace A147576.P8233775459408131145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P8233775459408131145

/-! ## A147576.P10520103649156455796

`∩[A045602(n+1), A244193(n+1)]`
-/

namespace A147576.P10520103649156455796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045602 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P10520103649156455796

/-! ## A147576.P16484661483908559779

`∩[A057254(n+1), A244193(n+1)]`
-/

namespace A147576.P16484661483908559779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P16484661483908559779

/-! ## A147576.P7015232647488188935

`∩[A080194(n+1), A244193(n+1)]`
-/

namespace A147576.P7015232647488188935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080194 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P7015232647488188935

/-! ## A147576.P14888175982010041793

`∩[A085128(n+1), A244193(n+1)]`
-/

namespace A147576.P14888175982010041793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P14888175982010041793

/-! ## A147576.P15323785393361867347

`∩[A108347(n+1), A244193(n+1)]`
-/

namespace A147576.P15323785393361867347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108347 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147576.P15323785393361867347

/-!
# A147577: Numbers with exactly 4 distinct odd prime divisors {3,5,7,11}.

The programs for A147577, there is no canonical definition to state claims against.
-/

/-! ## A147577.P14545191613744125292

`∩[A080195(n+1), A089632(n+1)]`
-/

namespace A147577.P14545191613744125292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089632 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A147577.P14545191613744125292

/-! ## A147577.P7809024690796828396

`record[A000265(A147572(n+1)/2)]`
-/

namespace A147577.P7809024690796828396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((A147572 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147577.P7809024690796828396

/-! ## A147577.P9080166838082413469

`record[A000265(A147572(n+1))]`
-/

namespace A147577.P9080166838082413469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A147572 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147577.P9080166838082413469

/-! ## A147577.P12756341533794981629

`record[A000265(14*15*A080195(n+1))]`
-/

namespace A147577.P12756341533794981629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (14 * (15 * A080195 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147577.P12756341533794981629

/-! ## A147577.P4412545127313361662

`A008706(∩[A080195(n+1), A088595(n+1)])`
-/

namespace A147577.P4412545127313361662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088595 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A147577.P4412545127313361662

/-!
# A147582: First differences of A147562.

The programs for A147582, the canonical program `A147582.P8026772899085515765` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147582 has offset 1).

The definition of A147582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A147582.P3138176369735734286

`lcm(2, 2-3*a(and(n, n-1)))+2` with `a(0)=1`
-/

namespace A147582.P3138176369735734286
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm 2 (2 - (3 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat : ℤ)) + 2

end

end A147582.P3138176369735734286

namespace A147582

/-- `lcm(2, 2-3*a(and(n, n-1)))+2` -/
def P3138176369735734286.Spec : Prop :=
  ∀ n, (P3138176369735734286.a n : ℤ) = A147582 (n + 1)

end A147582

/-! ## A147582.P7915594872299895687

`(3-(-1)^n)*a(floor(n/2))+(1-(-1)^n)/2-(a(floor(n/2))+n%2)` with `a(0)=1, a(1)=4`
-/

namespace A147582.P7915594872299895687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  (3 - (-1) ^ n : ℚ) * a ⌊(n : ℚ) / 2⌋.toNat + (1 - (-1) ^ n : ℚ) / 2 - (a ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℚ))

end

end A147582.P7915594872299895687

namespace A147582

/-- `(3-(-1)^n)*a(floor(n/2))+(1-(-1)^n)/2-(a(floor(n/2))+n%2)` -/
def P7915594872299895687.Spec : Prop :=
  ∀ n, P7915594872299895687.a n = (A147582 (n + 1) : ℚ)

end A147582

/-! ## A147582.P10608626068281668982

`Δ[A147562(n)]`
-/

namespace A147582.P10608626068281668982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147562 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147582.P10608626068281668982

namespace A147582

/-- `Δ[A147562(n)]` -/
def P10608626068281668982.Spec : Prop :=
  ∀ n, P10608626068281668982.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P12738974515424983372

`floor(A161411(1+n)/3)`
-/

namespace A147582.P12738974515424983372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161411 (1 + n) : ℚ) / 3⌋

end

end A147582.P12738974515424983372

namespace A147582

/-- `floor(A161411(1+n)/3)` -/
def P12738974515424983372.Spec : Prop :=
  ∀ n, P12738974515424983372.a n = A147582 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12738974515424983372.correct : P12738974515424983372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147582] [A147582.P12738974515424983372.a, A147582.P8026772899085515765.a] [A048883, A048883.P5685372570370684853.a, A161411, A161411.P3251608708821509679.a, A053644, A053644.P1707366427427647095.a]

end A147582

/-! ## A147582.P8026772899085515765

`floor(12*A048883(n)/9)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A147582

/-- `floor(12*A048883(n)/9)` -/
def P8026772899085515765.Spec : Prop :=
  ∀ n, P8026772899085515765.a n = A147582 (n + 1)

theorem P8026772899085515765.correct : P8026772899085515765.Spec := by
  intro n
  simp only [A147582, Nat.add_sub_cancel]

end A147582

/-! ## A147582.P1511475466256218043

`A003946(A000120(n))`
-/

namespace A147582.P1511475466256218043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 (A000120 n).toNat

end

end A147582.P1511475466256218043

namespace A147582

/-- `A003946(A000120(n))` -/
def P1511475466256218043.Spec : Prop :=
  ∀ n, P1511475466256218043.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P14809514250111479060

`A052156(A063787(n+1))`
-/

namespace A147582.P14809514250111479060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052156 (A063787 (n + 1)).toNat

end

end A147582.P14809514250111479060

namespace A147582

/-- `A052156(A063787(n+1))` -/
def P14809514250111479060.Spec : Prop :=
  ∀ n, P14809514250111479060.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P5615712816399411263

`A003959(A151787(n+1))`
-/

namespace A147582.P5615712816399411263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A151787 (n + 1)).toNat

end

end A147582.P5615712816399411263

namespace A147582

/-- `A003959(A151787(n+1))` -/
def P5615712816399411263.Spec : Prop :=
  ∀ n, P5615712816399411263.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P14367327057505993531

`A266383(A001316(n)-1)`
-/

namespace A147582.P14367327057505993531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266383 (A001316 n - 1).toNat

end

end A147582.P14367327057505993531

namespace A147582

/-- `A266383(A001316(n)-1)` -/
def P14367327057505993531.Spec : Prop :=
  ∀ n, P14367327057505993531.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P7150377700352361008

`A068911(2*A000120(n))`
-/

namespace A147582.P7150377700352361008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068911 (2 * A000120 n).toNat

end

end A147582.P7150377700352361008

namespace A147582

/-- `A068911(2*A000120(n))` -/
def P7150377700352361008.Spec : Prop :=
  ∀ n, P7150377700352361008.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P16952449883108366674

`A147562(n+1)-A147562(n)`
-/

namespace A147582.P16952449883108366674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147562 (n + 1) - A147562 n

end

end A147582.P16952449883108366674

namespace A147582

/-- `A147562(n+1)-A147562(n)` -/
def P16952449883108366674.Spec : Prop :=
  ∀ n, P16952449883108366674.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P14435529093461767068

`A048883(n)+A162784(n)-A079318(n)`
-/

namespace A147582.P14435529093461767068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048883 n + (A162784 n - A079318 n)

end

end A147582.P14435529093461767068

namespace A147582

/-- `A048883(n)+A162784(n)-A079318(n)` -/
def P14435529093461767068.Spec : Prop :=
  ∀ n, P14435529093461767068.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P14184504125551369129

`Δ[floor(A160410(n)/3)]`
-/

namespace A147582.P14184504125551369129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A160410 n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147582.P14184504125551369129

namespace A147582

/-- `Δ[floor(A160410(n)/3)]` -/
def P14184504125551369129.Spec : Prop :=
  ∀ n, P14184504125551369129.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P12173894275151865063

`A194577(A117973(n))`
-/

namespace A147582.P12173894275151865063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194577 (A117973 n).toNat

end

end A147582.P12173894275151865063

namespace A147582

/-- `A194577(A117973(n))` -/
def P12173894275151865063.Spec : Prop :=
  ∀ n, P12173894275151865063.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P12837786767529967368

`A265746(A167275(n))`
-/

namespace A147582.P12837786767529967368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265746 (A167275 n).toNat

end

end A147582.P12837786767529967368

namespace A147582

/-- `A265746(A167275(n))` -/
def P12837786767529967368.Spec : Prop :=
  ∀ n, P12837786767529967368.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P565900255054223368

`A005836(A151787(n+1)+1)`
-/

namespace A147582.P565900255054223368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (A151787 (n + 1) + 1).toNat

end

end A147582.P565900255054223368

namespace A147582

/-- `A005836(A151787(n+1)+1)` -/
def P565900255054223368.Spec : Prop :=
  ∀ n, P565900255054223368.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P6119583687904235233

`A151566(2*A001316(n))-A151566(A001316(n))`
-/

namespace A147582.P6119583687904235233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151566 (2 * A001316 n).toNat - A151566 (A001316 n).toNat

end

end A147582.P6119583687904235233

namespace A147582

/-- `A151566(2*A001316(n))-A151566(A001316(n))` -/
def P6119583687904235233.Spec : Prop :=
  ∀ n, P6119583687904235233.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P2808085404325269047

`A151920(2*n)-A147562(n)`
-/

namespace A147582.P2808085404325269047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151920 (2 * n) - A147562 n

end

end A147582.P2808085404325269047

namespace A147582

/-- `A151920(2*n)-A147562(n)` -/
def P2808085404325269047.Spec : Prop :=
  ∀ n, P2808085404325269047.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P7086208891581180907

`A323651(Δ[n²])`
-/

namespace A147582.P7086208891581180907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323651 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A147582.P7086208891581180907

namespace A147582

/-- `A323651(Δ[n²])` -/
def P7086208891581180907.Spec : Prop :=
  ∀ n, P7086208891581180907.a n = A147582 (n + 1)

end A147582

/-! ## A147582.P17398077680217856175

`Δ[A323650(2*n)/3]`
-/

namespace A147582.P17398077680217856175
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323650 (2 * n) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147582.P17398077680217856175

namespace A147582

/-- `Δ[A323650(2*n)/3]` -/
def P17398077680217856175.Spec : Prop :=
  ∀ n, P17398077680217856175.a n = (A147582 (n + 1) : ℚ)

end A147582

/-!
# A147583: Number of partitions of n into distinct parts such that 5*u<=v for all pairs (u,v) of parts with u<v.

The programs for A147583, there is no canonical definition to state claims against.
-/

/-! ## A147583.P13340123858864598728

`∑[A010055(A374008(3*n+2)+A141214(n+1))]`
-/

namespace A147583.P13340123858864598728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (A374008 (3 * n + 2) + A141214 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147583.P13340123858864598728

/-! ## A147583.P14073142032265464824

`A046042(A115574(3*n+2)+A115566(n+1))`
-/

namespace A147583.P14073142032265464824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046042 (A115574 (3 * n + 2) + A115566 (n + 1)).toNat

end

end A147583.P14073142032265464824

/-! ## A147583.P3704749131731878733

`∑[char[A202749(A255616(n+3))*(n+1)]]`
-/

namespace A147583.P3704749131731878733
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202749 (A255616 (n + 3)).toNat * (n + 1 : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147583.P3704749131731878733

/-!
# A147584: First appearance of n in continued fraction for sqrt(2)+sqrt(3).

The programs for A147584, there is no canonical definition to state claims against.
-/

/-! ## A147584.P13145438163330655528

`fo[A089078(n)-1]+1`
-/

namespace A147584.P13145438163330655528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089078 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A147584.P13145438163330655528

/-!
# A147585: a(1) = 1; a(n) = (7*n-9)*a(n-1) for n > 1.

The programs for A147585, the canonical program `A147585.P17439088194210007631` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147585 has offset 1).

The definition of A147585 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*(n+1)-9)*a(n-1)` (program `A147585.P17439088194210007631`, by `A147585.P17439088194210007631.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147585.P17439088194210007631

`(7*(n+1)-9)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147585

/-- `(7*(n+1)-9)*a(n-1)` -/
def P17439088194210007631.Spec : Prop :=
  ∀ n, P17439088194210007631.a n = A147585 (n + 1)

theorem P17439088194210007631.correct : P17439088194210007631.Spec := by
  intro n
  simp only [A147585, Nat.add_sub_cancel]

end A147585

/-! ## A147585.P8864504083035966044

`∑{#}[n, A132393(C(n+1, 2)+#)*5^#*7^(n-#)]`
-/

namespace A147585.P8864504083035966044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A132393 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ) : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A147585.P8864504083035966044

namespace A147585

/-- `∑{#}[n, A132393(C(n+1, 2)+#)*5^#*7^(n-#)]` -/
def P8864504083035966044.Spec : Prop :=
  ∀ n, P8864504083035966044.a n = (A147585 (n + 1) : ℚ)

end A147585

/-! ## A147585.P11463629114569426956

`∏[floor(abs(7*n-ϕ))]`
-/

namespace A147585.P11463629114569426956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(7 * n : ℝ) - Real.goldenRatio|⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A147585.P11463629114569426956

namespace A147585

/-- `∏[floor(abs(7*n-ϕ))]` -/
def P11463629114569426956.Spec : Prop :=
  ∀ n, P11463629114569426956.a n = A147585 (n + 1)

end A147585

/-! ## A147585.P5163592511731922446

`∏[a(n-1)+7]` with `a(0)=1, a(1)=5`
-/

namespace A147585.P5163592511731922446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A147585.P5163592511731922446

namespace A147585

/-- `∏[a(n-1)+7]` -/
def P5163592511731922446.Spec : Prop :=
  ∀ n, (P5163592511731922446.a n : ℤ) = A147585 (n + 1)

end A147585

/-! ## A147585.P6198946368054865335

`a(n-1)*(7*n-2)` with `a(0)=1`
-/

namespace A147585.P6198946368054865335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * ((7 * n : ℤ) - 2)

end

end A147585.P6198946368054865335

namespace A147585

/-- `a(n-1)*(7*n-2)` -/
def P6198946368054865335.Spec : Prop :=
  ∀ n, P6198946368054865335.a n = A147585 (n + 1)

end A147585

/-!
# A147586: a(n) = A142710(n)/2.

The programs for A147586, the canonical program `A147586.P8350913002662612939` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147586 has offset 0).

The definition of A147586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147586.P8350913002662612939

`ogf((1-x-6x^2+6x^3+7x^4-2x^6)/(1-2x-7x^2+12x^3+11x^4-16x^5+4x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147586

/-- `ogf((1-x-6x^2+6x^3+7x^4-2x^6)/(1-2x-7x^2+12x^3+11x^4-16x^5+4x^6))` -/
def P8350913002662612939.Spec : Prop :=
  ∀ n, P8350913002662612939.a n = A147586 n

theorem P8350913002662612939.correct : P8350913002662612939.Spec := by
  intro n
  simp only [A147586]

end A147586

/-! ## A147586.P18346588282080735820

`A142710(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A147586.P18346588282080735820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A142710 n : ℚ) / 2

end

end A147586.P18346588282080735820

namespace A147586

/-- `A142710(n)/2` -/
def P18346588282080735820.Spec : Prop :=
  ∀ n, P18346588282080735820.a n = (A147586 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18346588282080735820.correct : P18346588282080735820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147586] [A147586.P18346588282080735820.a, A147586.P8350913002662612939.a] [A142710, A142710.P15116843330980903994.a, A142585, A142585.P12245037328497569780.a, A142586, A142586.P3948802429237657865.a]

end A147586

/-! ## A147586.P3974041813713311982

`(A142586(n)+A142585(n))/2`
-/

namespace A147586.P3974041813713311982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A142586 n + A142585 n : ℚ) / 2

end

end A147586.P3974041813713311982

namespace A147586

/-- `(A142586(n)+A142585(n))/2` -/
def P3974041813713311982.Spec : Prop :=
  ∀ n, P3974041813713311982.a n = (A147586 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3974041813713311982.correct : P3974041813713311982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147586, Nat.add_sub_cancel, A147586.P3974041813713311982.a, A147586.P8350913002662612939.a, A142585, A142585.P12245037328497569780.a, A142586, A142586.P3948802429237657865.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, -6, 6, 7, 0, -2] [1, -2, -7, 12, 11, -16, 4] [1] [1, -2, -7, 12, 11, -16, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 3, 2, 1] [1, 3, 1, -2] [1, -5, 7, -2] [1, -2, -7, 12, 11, -16, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147586

/-! ## A147586.P7350741382982696406

`A014682(A142710(n))`
-/

namespace A147586.P7350741382982696406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A142710 n).toNat

end

end A147586.P7350741382982696406

namespace A147586

/-- `A014682(A142710(n))` -/
def P7350741382982696406.Spec : Prop :=
  ∀ n, P7350741382982696406.a n = A147586 n

end A147586

/-! ## A147586.P8177351843468209317

`A273943(lcm(2, A142710(n)))`
-/

namespace A147586.P8177351843468209317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (Int.lcm 2 (A142710 n))

end

end A147586.P8177351843468209317

namespace A147586

/-- `A273943(lcm(2, A142710(n)))` -/
def P8177351843468209317.Spec : Prop :=
  ∀ n, P8177351843468209317.a n = A147586 n

end A147586

/-!
# A147587: a(n) = 14*n + 7.

The programs for A147587, the canonical program `A147587.P11285010749600289520` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147587 has offset 0).

The definition of A147587 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*n+7` (program `A147587.P11285010749600289520`, by `A147587.P11285010749600289520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147587.P11285010749600289520

`14*n+7`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147587

/-- `14*n+7` -/
def P11285010749600289520.Spec : Prop :=
  ∀ n, (P11285010749600289520.a n : ℤ) = A147587 n

theorem P11285010749600289520.correct : P11285010749600289520.Spec := by
  intro n
  simp only [A147587]

end A147587

/-!
# A147589: Concatenation of 2n-1 digits 1 and n-1 digits 0.

The programs for A147589, the canonical program `A147589.P5856800224404884279` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147589 has offset 1).

The definition of A147589 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147589.P5856800224404884279

`(10^(2*(n+1)-1)-1)*10^n/9`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147589

/-- `(10^(2*(n+1)-1)-1)*10^n/9` -/
def P5856800224404884279.Spec : Prop :=
  ∀ n, P5856800224404884279.a n = (A147589 (n + 1) : ℚ)

end A147589

/-! ## A147589.P9908379644254531705

`lcm(10^n, A002275(Δ[n²]))`
-/

namespace A147589.P9908379644254531705
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (10 ^ n : ℤ) (A002275 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A147589.P9908379644254531705

namespace A147589

/-- `lcm(10^n, A002275(Δ[n²]))` -/
def P9908379644254531705.Spec : Prop :=
  ∀ n, (P9908379644254531705.a n : ℤ) = A147589 (n + 1)

end A147589

/-! ## A147589.P12944659804752158543

`A003953(3*n)+10*a(n-1)` with `a(0)=1`
-/

namespace A147589.P12944659804752158543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003953 (3 * n) + 10 * a (n - 1)

end

end A147589.P12944659804752158543

namespace A147589

/-- `A003953(3*n)+10*a(n-1)` -/
def P12944659804752158543.Spec : Prop :=
  ∀ n, P12944659804752158543.a n = A147589 (n + 1)

end A147589

/-! ## A147589.P13766525347820759311

`lcm(floor(10^(2*n+1)/9), A011557(n))`
-/

namespace A147589.P13766525347820759311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌊(10 ^ (2 * n + 1) : ℚ) / 9⌋ (A011557 n)

end

end A147589.P13766525347820759311

namespace A147589

/-- `lcm(floor(10^(2*n+1)/9), A011557(n))` -/
def P13766525347820759311.Spec : Prop :=
  ∀ n, (P13766525347820759311.a n : ℤ) = A147589 (n + 1)

end A147589

/-! ## A147589.P2874490064032603861

`A002275(3*n+1)-∑[round(10^(n-1))]`
-/

namespace A147589.P2874490064032603861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((10 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (3 * n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147589.P2874490064032603861

namespace A147589

/-- `A002275(3*n+1)-∑[round(10^(n-1))]` -/
def P2874490064032603861.Spec : Prop :=
  ∀ n, P2874490064032603861.a n = A147589 (n + 1)

end A147589

/-!
# A147590: Numbers whose binary representation is the concatenation of 2n-1 digits 1 and n-1 digits 0.

The programs for A147590, the canonical program `A147590.P206251050893968105` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147590 has offset 1).

The definition of A147590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147590.P14288014550976023593

`ogf((1+4x)/(1-10x+16x^2))`
-/

namespace A147590.P14288014550976023593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -10, 16] n

end

end A147590.P14288014550976023593

namespace A147590

/-- `ogf((1+4x)/(1-10x+16x^2))` -/
def P14288014550976023593.Spec : Prop :=
  ∀ n, P14288014550976023593.a n = A147590 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14288014550976023593.correct : P14288014550976023593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147590, Nat.add_sub_cancel, A147590.P14288014550976023593.a, A147590.P206251050893968105.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A147590

/-! ## A147590.P9486523941459454466

`2^(n-1)*(4^(n+1)-2)`
-/

namespace A147590.P9486523941459454466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((4 ^ (n + 1) : ℤ) - 2 : ℚ)

end

end A147590.P9486523941459454466

namespace A147590

/-- `2^(n-1)*(4^(n+1)-2)` -/
def P9486523941459454466.Spec : Prop :=
  ∀ n, P9486523941459454466.a n = (A147590 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P9486523941459454466.correct : P9486523941459454466.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147590, Nat.add_sub_cancel, A147590.P9486523941459454466.a, A147590.P206251050893968105.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147590, Nat.add_sub_cancel, A147590.P9486523941459454466.a, A147590.P206251050893968105.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A147590

/-! ## A147590.P206251050893968105

`10*a(n-1)-16*a(n-2)` with `a(0)=1, a(1)=14`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147590

/-- `10*a(n-1)-16*a(n-2)` -/
def P206251050893968105.Spec : Prop :=
  ∀ n, P206251050893968105.a n = A147590 (n + 1)

theorem P206251050893968105.correct : P206251050893968105.Spec := by
  intro n
  simp only [A147590, Nat.add_sub_cancel]

end A147590

/-! ## A147590.P1861525701591571951

`A083332(2*n)`
-/

namespace A147590.P1861525701591571951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083332 (2 * n)

end

end A147590.P1861525701591571951

namespace A147590

/-- `A083332(2*n)` -/
def P1861525701591571951.Spec : Prop :=
  ∀ n, P1861525701591571951.a n = A147590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1861525701591571951.correct : P1861525701591571951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147590] [A147590.P1861525701591571951.a, A147590.P206251050893968105.a] [A083332, A083332.P5259686986981900542.a]

end A147590

/-! ## A147590.P17359315787005279145

`A147537(n+1)/2`
-/

namespace A147590.P17359315787005279145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147537 (n + 1) : ℚ) / 2

end

end A147590.P17359315787005279145

namespace A147590

/-- `A147537(n+1)/2` -/
def P17359315787005279145.Spec : Prop :=
  ∀ n, P17359315787005279145.a n = (A147590 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17359315787005279145.correct : P17359315787005279145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147590] [A147590.P17359315787005279145.a, A147590.P206251050893968105.a] [A147537, A147537.P4208647685951691406.a]

end A147590

/-! ## A147590.P9277374583371376122

`A020540(n)/4`
-/

namespace A147590.P9277374583371376122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020540 n : ℚ) / 4

end

end A147590.P9277374583371376122

namespace A147590

/-- `A020540(n)/4` -/
def P9277374583371376122.Spec : Prop :=
  ∀ n, P9277374583371376122.a n = (A147590 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P9277374583371376122.correct : P9277374583371376122.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147590, Nat.add_sub_cancel, A147590.P9277374583371376122.a, A147590.P206251050893968105.a, A020540, A020540.P2284246446562575547.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147590, Nat.add_sub_cancel, A147590.P9277374583371376122.a, A147590.P206251050893968105.a, A020540, A020540.P2284246446562575547.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A147590

/-! ## A147590.P15897352763020269085

`∑{#}[2*n, 2^(#+n)]`
-/

namespace A147590.P15897352763020269085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (k + n)

end

end A147590.P15897352763020269085

namespace A147590

/-- `∑{#}[2*n, 2^(#+n)]` -/
def P15897352763020269085.Spec : Prop :=
  ∀ n, (P15897352763020269085.a n : ℤ) = A147590 (n + 1)

end A147590

/-! ## A147590.P17257763314510491192

`xor(8^n-2^n, 8^n)`
-/

namespace A147590.P17257763314510491192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((8 ^ n : ℤ) - (2 ^ n : ℤ)) (8 ^ n : ℤ)

end

end A147590.P17257763314510491192

namespace A147590

/-- `xor(8^n-2^n, 8^n)` -/
def P17257763314510491192.Spec : Prop :=
  ∀ n, P17257763314510491192.a n = A147590 (n + 1)

end A147590

/-! ## A147590.P7066689868030444018

`lcm(2^n, record[gcd(2, n)^(n+1)-1])`
-/

namespace A147590.P7066689868030444018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n ^ (n + 1) : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ n : ℤ) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A147590.P7066689868030444018

namespace A147590

/-- `lcm(2^n, record[gcd(2, n)^(n+1)-1])` -/
def P7066689868030444018.Spec : Prop :=
  ∀ n, (P7066689868030444018.a n : ℤ) = A147590 (n + 1)

end A147590

/-! ## A147590.P17738947920275510831

`A060549(A016933(n))`
-/

namespace A147590.P17738947920275510831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060549 (A016933 n).toNat

end

end A147590.P17738947920275510831

namespace A147590

/-- `A060549(A016933(n))` -/
def P17738947920275510831.Spec : Prop :=
  ∀ n, P17738947920275510831.a n = A147590 (n + 1)

end A147590

/-! ## A147590.P10257933105386197520

`A248217(n)+A001018(n)`
-/

namespace A147590.P10257933105386197520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248217 n + A001018 n

end

end A147590.P10257933105386197520

namespace A147590

/-- `A248217(n)+A001018(n)` -/
def P10257933105386197520.Spec : Prop :=
  ∀ n, P10257933105386197520.a n = A147590 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10257933105386197520.correct : P10257933105386197520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147590, Nat.add_sub_cancel, A147590.P10257933105386197520.a, A147590.P206251050893968105.a, A001018, A001018.P5588564631493008987.a, A248217, A248217.P2520338047953216580.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147590, Nat.add_sub_cancel, A147590.P10257933105386197520.a, A147590.P206251050893968105.a, A001018, A001018.P5588564631493008987.a, A248217, A248217.P2520338047953216580.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147590

/-! ## A147590.P150232294722046839

`A013730(n)-A000079(n)`
-/

namespace A147590.P150232294722046839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013730 n - A000079 n

end

end A147590.P150232294722046839

namespace A147590

/-- `A013730(n)-A000079(n)` -/
def P150232294722046839.Spec : Prop :=
  ∀ n, P150232294722046839.a n = A147590 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P150232294722046839.correct : P150232294722046839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147590, Nat.add_sub_cancel, A147590.P150232294722046839.a, A147590.P206251050893968105.a, A000079, A000079.P10855139691139572931.a, A013730, A013730.P2917030097575924018.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147590, Nat.add_sub_cancel, A147590.P150232294722046839.a, A147590.P206251050893968105.a, A000079, A000079.P10855139691139572931.a, A013730, A013730.P2917030097575924018.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147590

/-! ## A147590.P16833164356194672420

`A199493(n)-A000051(n)`
-/

namespace A147590.P16833164356194672420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199493 n - A000051 n

end

end A147590.P16833164356194672420

namespace A147590

/-- `A199493(n)-A000051(n)` -/
def P16833164356194672420.Spec : Prop :=
  ∀ n, P16833164356194672420.a n = A147590 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16833164356194672420.correct : P16833164356194672420.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A147590, Nat.add_sub_cancel, A147590.P16833164356194672420.a, A147590.P206251050893968105.a, A000051, A000051.P14067217022188782580.a, A199493, A199493.P8566600676184767821.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A147590, Nat.add_sub_cancel, A147590.P16833164356194672420.a, A147590.P206251050893968105.a, A000051, A000051.P14067217022188782580.a, A199493, A199493.P8566600676184767821.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A147590

/-! ## A147590.P13342506969143167285

`lcm(A000079(n), A083420(n))`
-/

namespace A147590.P13342506969143167285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A083420 n)

end

end A147590.P13342506969143167285

namespace A147590

/-- `lcm(A000079(n), A083420(n))` -/
def P13342506969143167285.Spec : Prop :=
  ∀ n, (P13342506969143167285.a n : ℤ) = A147590 (n + 1)

end A147590

/-! ## A147590.P9664136729318797162

`record[A077957(n)*A126646(n)]`
-/

namespace A147590.P9664136729318797162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 n * A126646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147590.P9664136729318797162

namespace A147590

/-- `record[A077957(n)*A126646(n)]` -/
def P9664136729318797162.Spec : Prop :=
  ∀ n, P9664136729318797162.a n = A147590 (n + 1)

end A147590

/-! ## A147590.P12864702179757922329

`A013730(n)-A135318(2*n+1)`
-/

namespace A147590.P12864702179757922329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013730 n - A135318 (2 * n + 1)

end

end A147590.P12864702179757922329

namespace A147590

/-- `A013730(n)-A135318(2*n+1)` -/
def P12864702179757922329.Spec : Prop :=
  ∀ n, P12864702179757922329.a n = A147590 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12864702179757922329.correct : P12864702179757922329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147590] [A147590.P12864702179757922329.a, A147590.P206251050893968105.a] [A013730, A013730.P2917030097575924018.a, A135318, A135318.P10650517794508722738.a]

end A147590

/-!
# A147591: RootMeanSquare(digits of n) is an integer.

The programs for A147591, there is no canonical definition to state claims against.
-/

/-! ## A147591.P12127560884264364667

`A130573(A385297(n+2))`
-/

namespace A147591.P12127560884264364667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130573 (A385297 (n + 2)).toNat

end

end A147591.P12127560884264364667

/-! ## A147591.P13559454273901919182

`eq[A072137(n), A360098(n+1)]`
-/

namespace A147591.P13559454273901919182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072137 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A147591.P13559454273901919182

/-! ## A147591.P12999076383104894859

`eq[A151962(n), A360098(n+1)]`
-/

namespace A147591.P12999076383104894859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151962 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A147591.P12999076383104894859

/-! ## A147591.P13875830567392584429

`eq[A343383(n), A360098(n+1)]`
-/

namespace A147591.P13875830567392584429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343383 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A147591.P13875830567392584429

/-! ## A147591.P18210769900800116383

`lt[A040115(1+n)%A328371(n+1), 1]+1`
-/

namespace A147591.P18210769900800116383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040115 (1 + n)) (A328371 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A147591.P18210769900800116383

/-!
# A147592: Expansion of 1/(1 + x - x^2 - 3*x^3 - x^4 + x^5 + x^6).

The programs for A147592, the canonical program `A147592.P13440792499468915712` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147592 has offset 0).

The definition of A147592 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x-x^2-3x^3-x^4+x^5+x^6))` (program `A147592.P13440792499468915712`, by `A147592.P13440792499468915712.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147592.P13440792499468915712

`ogf(1/(1+x-x^2-3x^3-x^4+x^5+x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147592

/-- `ogf(1/(1+x-x^2-3x^3-x^4+x^5+x^6))` -/
def P13440792499468915712.Spec : Prop :=
  ∀ n, P13440792499468915712.a n = A147592 n

theorem P13440792499468915712.correct : P13440792499468915712.Spec := by
  intro n
  simp only [A147592]

end A147592

/-! ## A147592.P14567853803866133847

`A000931(2+n)-Δ[A104769(n)]`
-/

namespace A147592.P14567853803866133847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (2 + n) - (f1 (n + 1) - f1 n)

end

end A147592.P14567853803866133847

namespace A147592

/-- `A000931(2+n)-Δ[A104769(n)]` -/
def P14567853803866133847.Spec : Prop :=
  ∀ n, P14567853803866133847.a n = A147592 n

end A147592

/-! ## A147592.P2641400791698679470

`A078027(n+4)-Δ[A104769(n)]`
-/

namespace A147592.P2641400791698679470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (n + 4) - (f1 (n + 1) - f1 n)

end

end A147592.P2641400791698679470

namespace A147592

/-- `A078027(n+4)-Δ[A104769(n)]` -/
def P2641400791698679470.Spec : Prop :=
  ∀ n, P2641400791698679470.a n = A147592 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2641400791698679470.correct : P2641400791698679470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147592, Nat.add_sub_cancel, A147592.P2641400791698679470.f1, A147592.P2641400791698679470.a, A147592.P13440792499468915712.a, A078027, A078027.P18304454840992456444.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 1, -1, -3, -1, 1, 1] [1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -1] [1, 0, -1, -1] [1, 1, 0, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147592

/-! ## A147592.P2122485776789971514

`A104769(n+5)+A000931(n+2)`
-/

namespace A147592.P2122485776789971514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 (n + 5) + A000931 (n + 2)

end

end A147592.P2122485776789971514

namespace A147592

/-- `A104769(n+5)+A000931(n+2)` -/
def P2122485776789971514.Spec : Prop :=
  ∀ n, P2122485776789971514.a n = A147592 n

end A147592

/-! ## A147592.P4723420776222100502

`A000931(n+2)-A247917(n+4)`
-/

namespace A147592.P4723420776222100502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 2) - A247917 (n + 4)

end

end A147592.P4723420776222100502

namespace A147592

/-- `A000931(n+2)-A247917(n+4)` -/
def P4723420776222100502.Spec : Prop :=
  ∀ n, P4723420776222100502.a n = A147592 n

end A147592

/-! ## A147592.P377126665383888409

`A000931(n+2)-A176971(n+7)`
-/

namespace A147592.P377126665383888409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 2) - A176971 (n + 7)

end

end A147592.P377126665383888409

namespace A147592

/-- `A000931(n+2)-A176971(n+7)` -/
def P377126665383888409.Spec : Prop :=
  ∀ n, P377126665383888409.a n = A147592 n

end A147592

/-! ## A147592.P1870900479967797851

`Δ[A134816(n+2)-A104769(n)]`
-/

namespace A147592.P1870900479967797851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 2) - A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147592.P1870900479967797851

namespace A147592

/-- `Δ[A134816(n+2)-A104769(n)]` -/
def P1870900479967797851.Spec : Prop :=
  ∀ n, P1870900479967797851.a n = A147592 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P1870900479967797851.correct : P1870900479967797851.Spec := by
  sequence_tactic Tactics.window7_closers_references [A147592] [A147592.P1870900479967797851.f1, A147592.P1870900479967797851.a, A147592.P13440792499468915712.a] [A104769, A104769.P13020420248925921246.a, A134816, A134816.P8825365697420007670.a]

end A147592

/-! ## A147592.P7964937559006447830

`Δ[A052954(n+3)-A104769(n)]`
-/

namespace A147592.P7964937559006447830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052954 (n + 3) - A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147592.P7964937559006447830

namespace A147592

/-- `Δ[A052954(n+3)-A104769(n)]` -/
def P7964937559006447830.Spec : Prop :=
  ∀ n, P7964937559006447830.a n = A147592 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7964937559006447830.correct : P7964937559006447830.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147592, Nat.add_sub_cancel, A147592.P7964937559006447830.f1, A147592.P7964937559006447830.a, A147592.P13440792499468915712.a, A052954, A052954.P2225336564007639036.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 1, -1, -3, -1, 1, 1] [1, -1, -1, 0, 1] [1, 0, -3, -3, 4, 6, 0, -5, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [2, -1, -1, -1] [1, -1, -1, 0, 1] [1, 1, -1, -3, -1, 1, 1] [1, 0, -3, -3, 4, 6, 0, -5, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [2, -1, -1, -1] [1, -1, -1, 0, 1] [1, 1, -1, -3, -1, 1, 1] [1, 0, -3, -3, 4, 6, 0, -5, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, -1] [1, 1, 0, -1] [1, -1, -2, 0, 3, 1, -1, -1] [1, 0, -3, -3, 4, 6, 0, -5, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, -1] [1, 1, 0, -1] [1, -1, -2, 0, 3, 1, -1, -1] [1, 0, -3, -3, 4, 6, 0, -5, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147592

/-! ## A147592.P11646461370050132950

`Δ[A182097(n+3)-A104769(n)]`
-/

namespace A147592.P11646461370050132950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 3) - A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147592.P11646461370050132950

namespace A147592

/-- `Δ[A182097(n+3)-A104769(n)]` -/
def P11646461370050132950.Spec : Prop :=
  ∀ n, P11646461370050132950.a n = A147592 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11646461370050132950.correct : P11646461370050132950.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147592, Nat.add_sub_cancel, A147592.P11646461370050132950.f1, A147592.P11646461370050132950.a, A147592.P13440792499468915712.a, A104769, A104769.P13020420248925921246.a, A182097, A182097.P4426029162727447789.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, 1, -1, -3, -1, 1, 1] [1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, -1, -1] [1, 1, 0, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, 0, -1, -1] [1, 1, 0, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, -1] [1, 1, 0, -1] [1, 0, -1, -1] [1, 1, -1, -3, -1, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A147592

/-! ## A147592.P3680561320559740334

`Δ[A000931(A020715(n))-A104769(n)]`
-/

namespace A147592.P3680561320559740334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (A020715 n).toNat - A104769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A147592.P3680561320559740334

namespace A147592

/-- `Δ[A000931(A020715(n))-A104769(n)]` -/
def P3680561320559740334.Spec : Prop :=
  ∀ n, P3680561320559740334.a n = A147592 n

end A147592

/-!
# A147593: Expansion of 1/(1 - x + x^3 - 3*x^4 + x^5 - x^7 + x^8).

The programs for A147593, the canonical program `A147593.P9742816203289185505` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147593 has offset 0).

The definition of A147593 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+x^3-3x^4+x^5-x^7+x^8))` (program `A147593.P9742816203289185505`, by `A147593.P9742816203289185505.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147593.P9742816203289185505

`ogf(1/(1-x+x^3-3x^4+x^5-x^7+x^8))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147593

/-- `ogf(1/(1-x+x^3-3x^4+x^5-x^7+x^8))` -/
def P9742816203289185505.Spec : Prop :=
  ∀ n, P9742816203289185505.a n = A147593 n

theorem P9742816203289185505.correct : P9742816203289185505.Spec := by
  intro n
  simp only [A147593]

end A147593

/-!
# A147594: a(n) = sigma_0(n + a(n-1)), with a(1) = 1.

The programs for A147594, the canonical program `A147594.P14715063837161271747` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147594 has offset 1).

The definition of A147594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(n+1+a(n-1))` (program `A147594.P14715063837161271747`, by `A147594.P14715063837161271747.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147594.P14715063837161271747

`A000005(n+1+a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A147594

/-- `A000005(n+1+a(n-1))` -/
def P14715063837161271747.Spec : Prop :=
  ∀ n, P14715063837161271747.a n = A147594 (n + 1)

theorem P14715063837161271747.correct : P14715063837161271747.Spec := by
  intro n
  simp only [A147594, Nat.add_sub_cancel]

end A147594

/-! ## A147594.P10880777986176189574

`A000005(1+a(n-1)+n)` with `a(0)=1`
-/

namespace A147594.P10880777986176189574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000005 (1 + (a (n - 1) + (n : ℤ))).toNat

end

end A147594.P10880777986176189574

namespace A147594

/-- `A000005(1+a(n-1)+n)` -/
def P10880777986176189574.Spec : Prop :=
  ∀ n, P10880777986176189574.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P1476912664398942268

`A325765(a(n-1)+n)+1` with `a(0)=1`
-/

namespace A147594.P1476912664398942268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A325765 (a (n - 1) + (n : ℤ)).toNat + 1

end

end A147594.P1476912664398942268

namespace A147594

/-- `A325765(a(n-1)+n)+1` -/
def P1476912664398942268.Spec : Prop :=
  ∀ n, P1476912664398942268.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P11154286509207387047

`A032741(a(n-1)+n+1)+1` with `a(0)=1`
-/

namespace A147594.P11154286509207387047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A032741 (a (n - 1) + (n : ℤ) + 1).toNat + 1

end

end A147594.P11154286509207387047

namespace A147594

/-- `A032741(a(n-1)+n+1)+1` -/
def P11154286509207387047.Spec : Prop :=
  ∀ n, P11154286509207387047.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P4341785239565183584

`A321885(n+2)-(n+2)`
-/

namespace A147594.P4341785239565183584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321885 (n + 2) - (n + 2 : ℤ)

end

end A147594.P4341785239565183584

namespace A147594

/-- `A321885(n+2)-(n+2)` -/
def P4341785239565183584.Spec : Prop :=
  ∀ n, P4341785239565183584.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P13030922065608644946

`A096737(1+n+a(n-1))` with `a(0)=1`
-/

namespace A147594.P13030922065608644946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A096737 ((1 + n : ℤ) + a (n - 1)).toNat

end

end A147594.P13030922065608644946

namespace A147594

/-- `A096737(1+n+a(n-1))` -/
def P13030922065608644946.Spec : Prop :=
  ∀ n, P13030922065608644946.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P6986144597216548722

`A046951((a(n-1)+n+1)²)` with `a(0)=1`
-/

namespace A147594.P6986144597216548722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A046951 ((a (n - 1) + (n + 1 : ℤ)) ^ 2).toNat

end

end A147594.P6986144597216548722

namespace A147594

/-- `A046951((a(n-1)+n+1)²)` -/
def P6986144597216548722.Spec : Prop :=
  ∀ n, P6986144597216548722.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P16859273879338450524

`A322483((a(n-1)+n+1)²)` with `a(0)=1`
-/

namespace A147594.P16859273879338450524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A322483 ((a (n - 1) + (n + 1 : ℤ)) ^ 2).toNat

end

end A147594.P16859273879338450524

namespace A147594

/-- `A322483((a(n-1)+n+1)²)` -/
def P16859273879338450524.Spec : Prop :=
  ∀ n, P16859273879338450524.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P9587034305676595368

`A332712((a(n-1)+n+1)²)` with `a(0)=1`
-/

namespace A147594.P9587034305676595368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A332712 ((a (n - 1) + (n + 1 : ℤ)) ^ 2).toNat

end

end A147594.P9587034305676595368

namespace A147594

/-- `A332712((a(n-1)+n+1)²)` -/
def P9587034305676595368.Spec : Prop :=
  ∀ n, P9587034305676595368.a n = A147594 (n + 1)

end A147594

/-! ## A147594.P942152196317843858

`A365171((a(n-1)+n+1)²)` with `a(0)=1`
-/

namespace A147594.P942152196317843858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A365171 ((a (n - 1) + (n + 1 : ℤ)) ^ 2).toNat

end

end A147594.P942152196317843858

namespace A147594

/-- `A365171((a(n-1)+n+1)²)` -/
def P942152196317843858.Spec : Prop :=
  ∀ n, P942152196317843858.a n = A147594 (n + 1)

end A147594

/-!
# A147595: a(n) is the number whose binary representation is A138144(n).

The programs for A147595, the canonical program `A147595.P9533474071828458136` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147595 has offset 1).

The definition of A147595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147595.P17820458088138767616

`ogf((1-4x^4)/(1-3x+2x^2))`
-/

namespace A147595.P17820458088138767616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -4] [1, -3, 2] n

end

end A147595.P17820458088138767616

namespace A147595

/-- `ogf((1-4x^4)/(1-3x+2x^2))` -/
def P17820458088138767616.Spec : Prop :=
  ∀ n, P17820458088138767616.a n = A147595 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17820458088138767616.correct : P17820458088138767616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147595, Nat.add_sub_cancel, A147595.P17820458088138767616.a, A147595.P9533474071828458136.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147595

/-! ## A147595.P9533474071828458136

`3*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15, a(4)=27`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147595

/-- `3*a(n-1)-2*a(n-2)` -/
def P9533474071828458136.Spec : Prop :=
  ∀ n, P9533474071828458136.a n = A147595 (n + 1)

theorem P9533474071828458136.correct : P9533474071828458136.Spec := by
  intro n
  simp only [A147595, Nat.add_sub_cancel]

end A147595

/-! ## A147595.P4396491967313513744

`2*a(n-1)-3` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15`
-/

namespace A147595.P4396491967313513744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7, 15] fun n a =>
  2 * a (n - 1) - 3

end

end A147595.P4396491967313513744

namespace A147595

/-- `2*a(n-1)-3` -/
def P4396491967313513744.Spec : Prop :=
  ∀ n, P4396491967313513744.a n = A147595 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4396491967313513744.correct : P4396491967313513744.Spec := by
  sequence_tactic Tactics.keepers_merged [A147595] [A147595.P4396491967313513744.a, A147595.P9533474071828458136.a] []

end A147595

/-! ## A147595.P5194231062129985852

`2*A060013(2+n)-3`
-/

namespace A147595.P5194231062129985852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A060013 (2 + n) - 3

end

end A147595.P5194231062129985852

namespace A147595

/-- `2*A060013(2+n)-3` -/
def P5194231062129985852.Spec : Prop :=
  ∀ n, P5194231062129985852.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P5093233500679700001

`∑[record[ceil(A101229(n+1)/2)]]`
-/

namespace A147595.P5093233500679700001
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A101229 (n + 1) : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147595.P5093233500679700001

namespace A147595

/-- `∑[record[ceil(A101229(n+1)/2)]]` -/
def P5093233500679700001.Spec : Prop :=
  ∀ n, P5093233500679700001.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P13190476886258462492

`∑[2*ceil(or(n+1, A266550(n+2))/4)]-1`
-/

namespace A147595.P13190476886258462492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(Int.lor (n + 1 : ℤ) (A266550 (n + 2)) : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A147595.P13190476886258462492

namespace A147595

/-- `∑[2*ceil(or(n+1, A266550(n+2))/4)]-1` -/
def P13190476886258462492.Spec : Prop :=
  ∀ n, P13190476886258462492.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P4863243992337439644

`A003945(n)+3%A003188(n+1)`
-/

namespace A147595.P4863243992337439644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n + Int.tmod 3 (A003188 (n + 1))

end

end A147595.P4863243992337439644

namespace A147595

/-- `A003945(n)+3%A003188(n+1)` -/
def P4863243992337439644.Spec : Prop :=
  ∀ n, P4863243992337439644.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P18390195154034393156

`or(A134451(2*n)+1, A029744(2*n+1))`
-/

namespace A147595.P18390195154034393156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A134451 (2 * n) + 1) (A029744 (2 * n + 1))

end

end A147595.P18390195154034393156

namespace A147595

/-- `or(A134451(2*n)+1, A029744(2*n+1))` -/
def P18390195154034393156.Spec : Prop :=
  ∀ n, P18390195154034393156.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P10675866980835066042

`or(A003945(n), A282369(A005811(2*n)))`
-/

namespace A147595.P10675866980835066042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003945 n) (A282369 (A005811 (2 * n)).toNat)

end

end A147595.P10675866980835066042

namespace A147595

/-- `or(A003945(n), A282369(A005811(2*n)))` -/
def P10675866980835066042.Spec : Prop :=
  ∀ n, P10675866980835066042.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P8374211953004909344

`or(A003945(ceil(n/A003945(n))), A003945(n))`
-/

namespace A147595.P8374211953004909344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003945 ⌈(n : ℚ) / (A003945 n : ℚ)⌉.toNat) (A003945 n)

end

end A147595.P8374211953004909344

namespace A147595

/-- `or(A003945(ceil(n/A003945(n))), A003945(n))` -/
def P8374211953004909344.Spec : Prop :=
  ∀ n, P8374211953004909344.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P18418999630792510476

`∑[ceil(or(2*n+3, A033484(n))/4)]`
-/

namespace A147595.P18418999630792510476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.lor (2 * n + 3 : ℤ) (A033484 n) : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A147595.P18418999630792510476

namespace A147595

/-- `∑[ceil(or(2*n+3, A033484(n))/4)]` -/
def P18418999630792510476.Spec : Prop :=
  ∀ n, P18418999630792510476.a n = A147595 (n + 1)

end A147595

/-! ## A147595.P17632515728130702507

`A111286(n+2)-A147758(n+1)`
-/

namespace A147595.P17632515728130702507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111286 (n + 2) - A147758 (n + 1)

end

end A147595.P17632515728130702507

namespace A147595

/-- `A111286(n+2)-A147758(n+1)` -/
def P17632515728130702507.Spec : Prop :=
  ∀ n, P17632515728130702507.a n = A147595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17632515728130702507.correct : P17632515728130702507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147595] [A147595.P17632515728130702507.a, A147595.P9533474071828458136.a] [A111286, A111286.P3549598627187142190.a, A147758, A147758.P9405173105501044808.a]

end A147595

/-! ## A147595.P10484844256752493146

`A068156(n+1)-(A147758(n+1)+A068156(n))`
-/

namespace A147595.P10484844256752493146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068156 (n + 1) - (A147758 (n + 1) + A068156 n)

end

end A147595.P10484844256752493146

namespace A147595

/-- `A068156(n+1)-(A147758(n+1)+A068156(n))` -/
def P10484844256752493146.Spec : Prop :=
  ∀ n, P10484844256752493146.a n = A147595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10484844256752493146.correct : P10484844256752493146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147595] [A147595.P10484844256752493146.a, A147595.P9533474071828458136.a] [A068156, A068156.P1770333181684600762.a, A147758, A147758.P9405173105501044808.a]

end A147595

/-!
# A147596: a(n) is the number whose binary representation is A138145(n).

The programs for A147596, the canonical program `A147596.P14586652274117471926` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147596 has offset 1).

The definition of A147596 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147596.P11920082250699203133

`ogf((1-8x^6)/(1-3x+2x^2))`
-/

namespace A147596.P11920082250699203133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, 0, -8] [1, -3, 2] n

end

end A147596.P11920082250699203133

namespace A147596

/-- `ogf((1-8x^6)/(1-3x+2x^2))` -/
def P11920082250699203133.Spec : Prop :=
  ∀ n, P11920082250699203133.a n = A147596 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11920082250699203133.correct : P11920082250699203133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147596, Nat.add_sub_cancel, A147596.P11920082250699203133.a, A147596.P14586652274117471926.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147596

/-! ## A147596.P14586652274117471926

`3*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15, a(4)=31, a(5)=63, a(6)=119`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147596

/-- `3*a(n-1)-2*a(n-2)` -/
def P14586652274117471926.Spec : Prop :=
  ∀ n, P14586652274117471926.a n = A147596 (n + 1)

theorem P14586652274117471926.correct : P14586652274117471926.Spec := by
  intro n
  simp only [A147596, Nat.add_sub_cancel]

end A147596

/-! ## A147596.P4306655175137472838

`or(A052996(n)%8, A125176(n+1))`
-/

namespace A147596.P4306655175137472838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A052996 n) 8) (A125176 (n + 1))

end

end A147596.P4306655175137472838

namespace A147596

/-- `or(A052996(n)%8, A125176(n+1))` -/
def P4306655175137472838.Spec : Prop :=
  ∀ n, P4306655175137472838.a n = A147596 (n + 1)

end A147596

/-! ## A147596.P13196758615605481915

`or(A055010(n)%8, A125176(n+1))`
-/

namespace A147596.P13196758615605481915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A055010 n) 8) (A125176 (n + 1))

end

end A147596.P13196758615605481915

namespace A147596

/-- `or(A055010(n)%8, A125176(n+1))` -/
def P13196758615605481915.Spec : Prop :=
  ∀ n, P13196758615605481915.a n = A147596 (n + 1)

end A147596

/-! ## A147596.P12597407749442661676

`or(A126646(n)%8, A125176(n+1))`
-/

namespace A147596.P12597407749442661676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A126646 n) 8) (A125176 (n + 1))

end

end A147596.P12597407749442661676

namespace A147596

/-- `or(A126646(n)%8, A125176(n+1))` -/
def P12597407749442661676.Spec : Prop :=
  ∀ n, P12597407749442661676.a n = A147596 (n + 1)

end A147596

/-! ## A147596.P10142736406878744210

`or(dr(A001998(n)), A125176(n+1))`
-/

namespace A147596.P10142736406878744210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.digitalRoot (A001998 n) : ℤ) (A125176 (n + 1))

end

end A147596.P10142736406878744210

namespace A147596

/-- `or(dr(A001998(n)), A125176(n+1))` -/
def P10142736406878744210.Spec : Prop :=
  ∀ n, P10142736406878744210.a n = A147596 (n + 1)

end A147596

/-! ## A147596.P16929994356865592288

`or(1, A175095(A133263(n)))`
-/

namespace A147596.P16929994356865592288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A175095 (A133263 n).toNat)

end

end A147596.P16929994356865592288

namespace A147596

/-- `or(1, A175095(A133263(n)))` -/
def P16929994356865592288.Spec : Prop :=
  ∀ n, P16929994356865592288.a n = A147596 (n + 1)

end A147596

/-!
# A147597: a(n) is the number whose binary representation is A138146(n).

The programs for A147597, the canonical program `A147597.P4826203442190431542` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147597 has offset 1).

The definition of A147597 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A147597.P15717437581863022127

`ogf((1+2x-8x^3-16x^4)/(1-5x+4x^2))`
-/

namespace A147597.P15717437581863022127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -8, -16] [1, -5, 4] n

end

end A147597.P15717437581863022127

namespace A147597

/-- `ogf((1+2x-8x^3-16x^4)/(1-5x+4x^2))` -/
def P15717437581863022127.Spec : Prop :=
  ∀ n, P15717437581863022127.a n = A147597 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15717437581863022127.correct : P15717437581863022127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A147597, Nat.add_sub_cancel, A147597.P15717437581863022127.a, A147597.P4826203442190431542.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A147597

/-! ## A147597.P4826203442190431542

`5*a(n-1)-4*a(n-2)` with `a(0)=1, a(1)=7, a(2)=31, a(3)=119, a(4)=455`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147597

/-- `5*a(n-1)-4*a(n-2)` -/
def P4826203442190431542.Spec : Prop :=
  ∀ n, P4826203442190431542.a n = A147597 (n + 1)

theorem P4826203442190431542.correct : P4826203442190431542.Spec := by
  intro n
  simp only [A147597, Nat.add_sub_cancel]

end A147597

/-! ## A147597.P8011326193279972043

`A147596(Δ[n²])`
-/

namespace A147597.P8011326193279972043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147596 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A147597.P8011326193279972043

namespace A147597

/-- `A147596(Δ[n²])` -/
def P8011326193279972043.Spec : Prop :=
  ∀ n, P8011326193279972043.a n = A147597 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8011326193279972043.correct : P8011326193279972043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A147597] [A147597.P8011326193279972043.f1, A147597.P8011326193279972043.a, A147597.P4826203442190431542.a] [A147596, A147596.P14586652274117471926.a]

end A147597

/-! ## A147597.P2672279565208500729

`record[A147596(lcm(64, n+1)/64)]`
-/

namespace A147597.P2672279565208500729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147596 (SequenceMachineLib.roundAway ((Nat.lcm 64 (n + 1) : ℚ) / 64)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147597.P2672279565208500729

namespace A147597

/-- `record[A147596(lcm(64, n+1)/64)]` -/
def P2672279565208500729.Spec : Prop :=
  ∀ n, P2672279565208500729.a n = A147597 (n + 1)

end A147597

/-! ## A147597.P2861802333885548222

`record[A147596(Δ[A001318(n)])]`
-/

namespace A147597.P2861802333885548222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147596 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147597.P2861802333885548222

namespace A147597

/-- `record[A147596(Δ[A001318(n)])]` -/
def P2861802333885548222.Spec : Prop :=
  ∀ n, P2861802333885548222.a n = A147597 (n + 1)

end A147597

/-! ## A147597.P10703348071310890733

`record[A147596(A000265(n+1))]`
-/

namespace A147597.P10703348071310890733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147596 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147597.P10703348071310890733

namespace A147597

/-- `record[A147596(A000265(n+1))]` -/
def P10703348071310890733.Spec : Prop :=
  ∀ n, P10703348071310890733.a n = A147597 (n + 1)

end A147597

/-! ## A147597.P6274184016275205801

`record[A147596(A014681(n)+1)]`
-/

namespace A147597.P6274184016275205801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147596 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A147597.P6274184016275205801

namespace A147597

/-- `record[A147596(A014681(n)+1)]` -/
def P6274184016275205801.Spec : Prop :=
  ∀ n, P6274184016275205801.a n = A147597 (n + 1)

end A147597

/-! ## A147597.P8805120977573099

`or(dr(A001998(2*n)), A125176(2*n+1))`
-/

namespace A147597.P8805120977573099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.digitalRoot (A001998 (2 * n)) : ℤ) (A125176 (2 * n + 1))

end

end A147597.P8805120977573099

namespace A147597

/-- `or(dr(A001998(2*n)), A125176(2*n+1))` -/
def P8805120977573099.Spec : Prop :=
  ∀ n, P8805120977573099.a n = A147597 (n + 1)

end A147597

/-!
# A147598: Expansion of g.f. 1/((1-x^2+x^3+x^4-x^5)*(1-x-x^2+x^3-x^5)).

The programs for A147598, the canonical program `A147598.P11906197939817582265` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A147598 has offset 0).

The definition of A147598 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-2x^2+3x^3+x^4-5x^5+x^6+3x^7-2x^8-x^9+x^10))` (program `A147598.P11906197939817582265`, by `A147598.P11906197939817582265.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A147598.P11906197939817582265

`ogf(1/(1-x-2x^2+3x^3+x^4-5x^5+x^6+3x^7-2x^8-x^9+x^10))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A147598

/-- `ogf(1/(1-x-2x^2+3x^3+x^4-5x^5+x^6+3x^7-2x^8-x^9+x^10))` -/
def P11906197939817582265.Spec : Prop :=
  ∀ n, P11906197939817582265.a n = A147598 n

theorem P11906197939817582265.correct : P11906197939817582265.Spec := by
  intro n
  simp only [A147598]

end A147598

/-!
# A147599: Expansion of Product_{i>=1} (1+x^(4*i-1)).

The programs for A147599, there is no canonical definition to state claims against.
-/

/-! ## A147599.P11987661513056451871

`abs(A284316(n))`
-/

namespace A147599.P11987661513056451871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A284316 n|

end

end A147599.P11987661513056451871

/-! ## A147599.P16465921217891170846

`A033999(n)*A284316(n)`
-/

namespace A147599.P16465921217891170846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A284316 n

end

end A147599.P16465921217891170846

/-! ## A147599.P18318364683422313099

`gcd(A000038(n), A284316(n))`
-/

namespace A147599.P18318364683422313099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A284316 n)

end

end A147599.P18318364683422313099

/-! ## A147599.P6860485581934711931

`lcm(A020985(n), A284316(n))`
-/

namespace A147599.P6860485581934711931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A284316 n)

end

end A147599.P6860485581934711931

/-! ## A147599.P1268914192502891422

`A284316(n)/A033999(n+4)`
-/

namespace A147599.P1268914192502891422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284316 n : ℚ) / (A033999 (n + 4) : ℚ)

end

end A147599.P1268914192502891422

/-! ## A147599.P17651479169565484878

`A101455(2*n+1)*A284316(n)`
-/

namespace A147599.P17651479169565484878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (2 * n + 1) * A284316 n

end

end A147599.P17651479169565484878

/-! ## A147599.P1900257395872607794

`∑{d}[A284316(n), A000010(#)]`
-/

namespace A147599.P1900257395872607794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A147599.P1900257395872607794

/-! ## A147599.P9772008714537946232

`A018851(A284316(n)²)`
-/

namespace A147599.P9772008714537946232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A284316 n ^ 2).toNat

end

end A147599.P9772008714537946232

/-! ## A147599.P15577993909536575563

`A000194(A284316(n)²)`
-/

namespace A147599.P15577993909536575563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A284316 n ^ 2).toNat

end

end A147599.P15577993909536575563

/-! ## A147599.P13258243572104562265

`A000196(A284316(n)²)`
-/

namespace A147599.P13258243572104562265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A284316 n ^ 2).toNat

end

end A147599.P13258243572104562265

/-! ## A147599.P373097460626658581

`A037213(A284316(n)²)`
-/

namespace A147599.P373097460626658581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (A284316 n ^ 2).toNat

end

end A147599.P373097460626658581

