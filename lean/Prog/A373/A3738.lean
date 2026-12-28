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
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
import Seq.B009.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A373800: a(n) = max{b(1),...,b(n)}, where b = A280864.

The programs for A373800, there is no canonical definition to state claims against.
-/

/-! ## A373800.P2245013775869626555

`fp[fp[A280864(n+1)]]`
-/

namespace A373800.P2245013775869626555
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280864 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A373800.P2245013775869626555

/-!
# A373802: Primes in A373801 in order of their appearance.

The programs for A373802, there is no canonical definition to state claims against.
-/

/-! ## A373802.P2551972325955096810

`A373801(A373803(1+n))`
-/

namespace A373802.P2551972325955096810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (A373803 (1 + n)).toNat

end

end A373802.P2551972325955096810

/-! ## A373802.P9253807787495842691

`p?[A373801(n+1)]`
-/

namespace A373802.P9253807787495842691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373802.P9253807787495842691

/-! ## A373802.P7157587603487139745

`filter[A373801(n+1), A010051(#)]`
-/

namespace A373802.P7157587603487139745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A373802.P7157587603487139745

/-! ## A373802.P2829863017269499721

`filter[A373801(n+1), A323152(#)]`
-/

namespace A373802.P2829863017269499721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A373802.P2829863017269499721

/-! ## A373802.P12951061940177523213

`filter[A373801(n+1), A323153(#)]`
-/

namespace A373802.P12951061940177523213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A373802.P12951061940177523213

/-!
# A373803: Indices of primes in A373801.

The programs for A373803, there is no canonical definition to state claims against.
-/

/-! ## A373803.P536190368504699354

`eq[A008864(n+1), A373801(n+1)]`
-/

namespace A373803.P536190368504699354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373803.P536190368504699354

/-! ## A373803.P15732705256960157732

`eq[A055670(n+1), A373801(n+1)]`
-/

namespace A373803.P15732705256960157732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373803.P15732705256960157732

/-! ## A373803.P6234485037080587540

`eq[A175216(n+1), A373801(n+1)]`
-/

namespace A373803.P6234485037080587540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373803.P6234485037080587540

/-! ## A373803.P13919293150380541697

`record[A014688(n+1)-A373801(n+1)]`
-/

namespace A373803.P13919293150380541697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1) - A373801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373803.P13919293150380541697

/-! ## A373803.P61206129959719776

`eq[A000040(n+1)+1, A373801(n+1)]`
-/

namespace A373803.P61206129959719776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373803.P61206129959719776

/-!
# A373804: Primes in A374965 sorted into increasing order.

The programs for A373804, there is no canonical definition to state claims against.
-/

/-! ## A373804.P17556662687627026573

`∩[A091206(n+1), ∑[A249543(n+1)]]`
-/

namespace A373804.P17556662687627026573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091206 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249543 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373804.P17556662687627026573

/-!
# A373805: If a(n-1) is not a prime, then a(n) = 2*a(n-1) + S; otherwise set S = -S and a(n) = prime(n) + S; start with a(1) = S = 1.

The programs for A373805, there is no canonical definition to state claims against.
-/

/-! ## A373805.P2672194843257214074

`A087329(A164316(n))`
-/

namespace A373805.P2672194843257214074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087329 (A164316 n).toNat

end

end A373805.P2672194843257214074

/-! ## A373805.P14801926380446600713

`A035936(A044045(n+1))`
-/

namespace A373805.P14801926380446600713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035936 (A044045 (n + 1)).toNat

end

end A373805.P14801926380446600713

/-! ## A373805.P7961110050832381346

`A061266(A038392(n+2))`
-/

namespace A373805.P7961110050832381346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061266 (A038392 (n + 2)).toNat

end

end A373805.P7961110050832381346

/-! ## A373805.P6621224565410880162

`∑[A364347(A049902(n+1))]`
-/

namespace A373805.P6621224565410880162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364347 (A049902 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373805.P6621224565410880162

/-!
# A373806: Primes in A373805 in order of their occurrence.

The programs for A373806, there is no canonical definition to state claims against.
-/

/-! ## A373806.P14673035557024864409

`A373805(A373807(1+n))`
-/

namespace A373806.P14673035557024864409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (A373807 (1 + n)).toNat

end

end A373806.P14673035557024864409

/-! ## A373806.P521537239582620370

`p?[A373805(n+1)]`
-/

namespace A373806.P521537239582620370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A373806.P521537239582620370

/-! ## A373806.P16735372638046355295

`filter[A373805(n+1), A010051(#)]`
-/

namespace A373806.P16735372638046355295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A373806.P16735372638046355295

/-! ## A373806.P6593066008090055673

`filter[A373805(n+1), A323153(#)]`
-/

namespace A373806.P6593066008090055673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A373806.P6593066008090055673

/-! ## A373806.P3180418898097590169

`filter[A373805(n+1), A324823(#)]`
-/

namespace A373806.P3180418898097590169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324823 (f1 j).toNat = 1) n)

end

end A373806.P3180418898097590169

/-!
# A373807: Indices of prime terms in A373805.

The programs for A373807, there is no canonical definition to state claims against.
-/

/-! ## A373807.P1447449951143218173

`eq[0, A373805(n+1)%2]`
-/

namespace A373807.P1447449951143218173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373805 (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373807.P1447449951143218173

/-! ## A373807.P2507535304553780505

`lt[A373805(n+1), A182986(A026351(n))]`
-/

namespace A373807.P2507535304553780505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373805 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A026351 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373807.P2507535304553780505

/-! ## A373807.P3947876424528581780

`eq[2, A020639(A373805(n+1))]`
-/

namespace A373807.P3947876424528581780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A373805 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373807.P3947876424528581780

/-!
# A373810: a(n) is the smallest number of straight lines needed to intersect all points (k, phi(k)) for k = 1..n (where phi is the Euler totient function A000010).

The programs for A373810, there is no canonical definition to state claims against.
-/

/-! ## A373810.P10849481898693926176

`A003056(lt[A265604(n+2), n])`
-/

namespace A373810.P10849481898693926176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265604 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A373810.P10849481898693926176

/-! ## A373810.P8822257797909863179

`row(A008619(A344022(2*(n+1))))`
-/

namespace A373810.P8822257797909863179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A008619 (A344022 (2 * (n + 1))).toNat).toNat

end

end A373810.P8822257797909863179

/-! ## A373810.P10295778548906205278

`A373811(A093488(3*n+5)+n+1)`
-/

namespace A373810.P10295778548906205278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373811 (A093488 (3 * n + 5) + (n + 1 : ℤ)).toNat

end

end A373810.P10295778548906205278

/-!
# A373811: a(0) = 0. For n > 0, a(n) is the smallest number of straight lines needed to intersect all points (k, a(k)) for 0 <= k < n.

The programs for A373811, there is no canonical definition to state claims against.
-/

/-! ## A373811.P16735400799104404551

`fp[∑[A373812(n+1)]]`
-/

namespace A373811.P16735400799104404551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373812 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A373811.P16735400799104404551

/-! ## A373811.P17878465146312661957

`row(lt[-4, A260877(n+1)])`
-/

namespace A373811.P17878465146312661957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260877 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A373811.P17878465146312661957

/-! ## A373811.P1158262370619665231

`A003056(lt[-4, A260877(n+1)])`
-/

namespace A373811.P1158262370619665231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A373811.P1158262370619665231

/-!
# A373812: Lengths of successive runs of equal terms in A373811.

The programs for A373812, there is no canonical definition to state claims against.
-/

/-! ## A373812.P11950694525911221100

`runs[A373811(n)]`
-/

namespace A373812.P11950694525911221100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373811 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373812.P11950694525911221100

/-! ## A373812.P11159972686435814592

`A213728(A000992(n+1))+A206916(n)`
-/

namespace A373812.P11159972686435814592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213728 (A000992 (n + 1)).toNat + A206916 n

end

end A373812.P11159972686435814592

/-! ## A373812.P15844239052672748109

`A390084(n)+A353557(A397501(2*n+3))`
-/

namespace A373812.P15844239052672748109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390084 n + A353557 (A397501 (2 * n + 3)).toNat

end

end A373812.P15844239052672748109

/-! ## A373812.P4315161649507442988

`A081604(lcm(A096461(n+2), A193350(3*n+2)))`
-/

namespace A373812.P4315161649507442988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (Int.lcm (A096461 (n + 2)) (A193350 (3 * n + 2)))

end

end A373812.P4315161649507442988

/-!
# A373813: a(n) is the smallest number of straight lines needed to intersect all points (k, prime(k)) for k = 1..n.

The programs for A373813, there is no canonical definition to state claims against.
-/

/-! ## A373813.P16914426461900619307

`fp[A393446(n+1)-1]`
-/

namespace A373813.P16914426461900619307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393446 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A373813.P16914426461900619307

/-!
# A373814: RUNS transform of A373813.

The programs for A373814, there is no canonical definition to state claims against.
-/

/-! ## A373814.P17055148942347102006

`runs[A373813(1+n)]`
-/

namespace A373814.P17055148942347102006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373813 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373814.P17055148942347102006

/-! ## A373814.P18317982519330625209

`Δ[A000720(A393445(n+1))]`
-/

namespace A373814.P18317982519330625209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A393445 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373814.P18317982519330625209

/-! ## A373814.P10828935941311769472

`Δ[A393446(1+n)]`
-/

namespace A373814.P10828935941311769472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393446 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373814.P10828935941311769472

/-! ## A373814.P17104996866685670345

`A393446(n+2)-A393446(n+1)`
-/

namespace A373814.P17104996866685670345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393446 (n + 2) - A393446 (n + 1)

end

end A373814.P17104996866685670345

/-!
# A373815: RUNS transform of A373810.

The programs for A373815, there is no canonical definition to state claims against.
-/

/-! ## A373815.P12084805148865638537

`runs[A373810(n+1)]`
-/

namespace A373815.P12084805148865638537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373810 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373815.P12084805148865638537

/-! ## A373815.P1032748677513416022

`A093875(n+1)+A055642(A287470(n+1))`
-/

namespace A373815.P1032748677513416022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093875 (n + 1) + A055642 (A287470 (n + 1)).toNat

end

end A373815.P1032748677513416022

/-! ## A373815.P6074692907668638436

`A000120(A045925(n+4)+A030101(n))`
-/

namespace A373815.P6074692907668638436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A045925 (n + 4) + A030101 n).toNat

end

end A373815.P6074692907668638436

/-! ## A373815.P8804873588051543535

`A342087(3*n+1)+A055642(A000129(n))`
-/

namespace A373815.P8804873588051543535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342087 (3 * n + 1) + A055642 (A000129 n).toNat

end

end A373815.P8804873588051543535

/-! ## A373815.P399125747686807549

`A124767(A018008(n))+A060117(2*n+3)`
-/

namespace A373815.P399125747686807549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (A018008 n).toNat + A060117 (2 * n + 3)

end

end A373815.P399125747686807549

/-!
# A373817: Positions of terms > 1 in the run-lengths of the first differences of the odd primes.

The programs for A373817, there is no canonical definition to state claims against.
-/

/-! ## A373817.P10433078236125443413

`lt[1, runs[A076368(n+1)]]`
-/

namespace A373817.P10433078236125443413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373817.P10433078236125443413

/-! ## A373817.P18402813834952213970

`lt[1, runs[A125266(n+1)]]`
-/

namespace A373817.P18402813834952213970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373817.P18402813834952213970

/-! ## A373817.P353011811721939142

`lt[1, A333254(n+1)]+1`
-/

namespace A373817.P353011811721939142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A373817.P353011811721939142

/-! ## A373817.P4833576273311561587

`lt[1, runs[A001223(n+1)]]+1`
-/

namespace A373817.P4833576273311561587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373817.P4833576273311561587

/-! ## A373817.P1906934990557178293

`A262564(lt[1, A333254(n+1)])`
-/

namespace A373817.P1906934990557178293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262564 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A373817.P1906934990557178293

/-!
# A373818: Expansion of 1/(2 - 1/(1 - 9*x)^(1/3)).

The programs for A373818, there is no canonical definition to state claims against.
-/

/-! ## A373818.P13327587739438983945

`A062028(A109251(n))+1`
-/

namespace A373818.P13327587739438983945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 (A109251 n).toNat + 1

end

end A373818.P13327587739438983945

/-!
# A373819: Run-lengths (differing by 0) of the run-lengths (differing by 2) of the odd primes.

The programs for A373819, the canonical program `A373819.P234957895001885588` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373819 has offset 1).

The definition of A373819 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373819.P234957895001885588

`runs[runs[p?[2*n+1]-2*n]]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373819

/-- `runs[runs[p?[2*n+1]-2*n]]` -/
def P234957895001885588.Spec : Prop :=
  ∀ n, (P234957895001885588.a n : ℤ) = A373819 (n + 1)

theorem P234957895001885588.correct : P234957895001885588.Spec := by
  intro n
  simp only [A373819, Nat.add_sub_cancel]

end A373819

/-! ## A373819.P8895972084373985842

`runs[runs[A074239(n)]]`
-/

namespace A373819.P8895972084373985842
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074239 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P8895972084373985842

namespace A373819

/-- `runs[runs[A074239(n)]]` -/
def P8895972084373985842.Spec : Prop :=
  ∀ n, (P8895972084373985842.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P3715179620876654329

`runs[runs[A008507(n+1)]]`
-/

namespace A373819.P3715179620876654329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008507 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P3715179620876654329

namespace A373819

/-- `runs[runs[A008507(n+1)]]` -/
def P3715179620876654329.Spec : Prop :=
  ∀ n, (P3715179620876654329.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P11490328371529652963

`runs[runs[A129768(n+1)]]`
-/

namespace A373819.P11490328371529652963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129768 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P11490328371529652963

namespace A373819

/-- `runs[runs[A129768(n+1)]]` -/
def P11490328371529652963.Spec : Prop :=
  ∀ n, (P11490328371529652963.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P14507874070311257837

`runs[runs[A177018(n+1)]]`
-/

namespace A373819.P14507874070311257837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177018 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P14507874070311257837

namespace A373819

/-- `runs[runs[A177018(n+1)]]` -/
def P14507874070311257837.Spec : Prop :=
  ∀ n, (P14507874070311257837.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P13513621506138060426

`runs[runs[A024699(n+2)]]`
-/

namespace A373819.P13513621506138060426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024699 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P13513621506138060426

namespace A373819

/-- `runs[runs[A024699(n+2)]]` -/
def P13513621506138060426.Spec : Prop :=
  ∀ n, (P13513621506138060426.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P9572353152433359358

`runs[runs[A131733(n+2)]]`
-/

namespace A373819.P9572353152433359358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131733 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P9572353152433359358

namespace A373819

/-- `runs[runs[A131733(n+2)]]` -/
def P9572353152433359358.Spec : Prop :=
  ∀ n, (P9572353152433359358.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P3599293656025286686

`runs[runs[A173072(n+2)]]`
-/

namespace A373819.P3599293656025286686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173072 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P3599293656025286686

namespace A373819

/-- `runs[runs[A173072(n+2)]]` -/
def P3599293656025286686.Spec : Prop :=
  ∀ n, (P3599293656025286686.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P1007037942528227160

`runs[runs[A005097(n+1)-n]]`
-/

namespace A373819.P1007037942528227160
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P1007037942528227160

namespace A373819

/-- `runs[runs[A005097(n+1)-n]]` -/
def P1007037942528227160.Spec : Prop :=
  ∀ n, (P1007037942528227160.a n : ℤ) = A373819 (n + 1)

end A373819

/-! ## A373819.P17896291670227345525

`runs[A251092(1+n)]`
-/

namespace A373819.P17896291670227345525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251092 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373819.P17896291670227345525

namespace A373819

/-- `runs[A251092(1+n)]` -/
def P17896291670227345525.Spec : Prop :=
  ∀ n, (P17896291670227345525.a n : ℤ) = A373819 (n + 1)

end A373819

/-!
# A373820: Run-lengths (differing by 0) of antirun-lengths (differing by > 2) of odd primes.

The programs for A373820, the canonical program `A373820.P16395169258162887075` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373820 has offset 1).

The definition of A373820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7672 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373820.P16395169258162887075

`runs[A242767(2+n)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373820

/-- `runs[A242767(2+n)]` -/
def P16395169258162887075.Spec : Prop :=
  ∀ n, (P16395169258162887075.a n : ℤ) = A373820 (n + 1)

theorem P16395169258162887075.correct : P16395169258162887075.Spec := by
  intro n
  simp only [A373820, Nat.add_sub_cancel]

end A373820

/-! ## A373820.P5071983766364836348

`runs[A027833(round(sqrt(n²+1)))]`
-/

namespace A373820.P5071983766364836348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027833 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373820.P5071983766364836348

namespace A373820

/-- `runs[A027833(round(sqrt(n²+1)))]` -/
def P5071983766364836348.Spec : Prop :=
  ∀ n, (P5071983766364836348.a n : ℤ) = A373820 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5071983766364836348.correct : P5071983766364836348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373820] [A373820.P5071983766364836348.f1, A373820.P5071983766364836348.a, A373820.P16395169258162887075.f1, A373820.P16395169258162887075.a] [A027833, A027833.P2673229578852313683.f2, A027833.P2673229578852313683.f3, A027833.P2673229578852313683.f1, A027833.P2673229578852313683.a, A242767, A242767.P6276449245007787369.a, A001223, A001223.P5034056745985311719.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A373820

/-! ## A373820.P4035071874400398188

`A000007(n)+runs[A027833(n+1)]`
-/

namespace A373820.P4035071874400398188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027833 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)

end

end A373820.P4035071874400398188

namespace A373820

/-- `A000007(n)+runs[A027833(n+1)]` -/
def P4035071874400398188.Spec : Prop :=
  ∀ n, P4035071874400398188.a n = A373820 (n + 1)

end A373820

/-! ## A373820.P12394595761512807239

`runs[Δ[lt[A001223(n+1), 3]]]`
-/

namespace A373820.P12394595761512807239
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373820.P12394595761512807239

namespace A373820

/-- `runs[Δ[lt[A001223(n+1), 3]]]` -/
def P12394595761512807239.Spec : Prop :=
  ∀ n, (P12394595761512807239.a n : ℤ) = A373820 (n + 1)

end A373820

/-! ## A373820.P12214364301579045747

`runs[runs[A082462(1+n)]]`
-/

namespace A373820.P12214364301579045747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082462 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373820.P12214364301579045747

namespace A373820

/-- `runs[runs[A082462(1+n)]]` -/
def P12214364301579045747.Spec : Prop :=
  ∀ n, (P12214364301579045747.a n : ℤ) = A373820 (n + 1)

end A373820

/-! ## A373820.P10796185382655104392

`runs[runs[A242758(n+2)]]`
-/

namespace A373820.P10796185382655104392
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242758 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373820.P10796185382655104392

namespace A373820

/-- `runs[runs[A242758(n+2)]]` -/
def P10796185382655104392.Spec : Prop :=
  ∀ n, (P10796185382655104392.a n : ℤ) = A373820 (n + 1)

end A373820

/-! ## A373820.P16329349970087713771

`runs[runs[n-A074239(n)]]`
-/

namespace A373820.P16329349970087713771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A074239 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373820.P16329349970087713771

namespace A373820

/-- `runs[runs[n-A074239(n)]]` -/
def P16329349970087713771.Spec : Prop :=
  ∀ n, (P16329349970087713771.a n : ℤ) = A373820 (n + 1)

end A373820

/-!
# A373821: Run-lengths of run-lengths of first differences of odd primes.

The programs for A373821, the canonical program `A373821.P14724612053686344014` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373821 has offset 1).

The definition of A373821 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5426 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373821.P14724612053686344014

`runs[runs[A001223(n+2)]]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373821

/-- `runs[runs[A001223(n+2)]]` -/
def P14724612053686344014.Spec : Prop :=
  ∀ n, (P14724612053686344014.a n : ℤ) = A373821 (n + 1)

theorem P14724612053686344014.correct : P14724612053686344014.Spec := by
  intro n
  simp only [A373821, Nat.add_sub_cancel]

end A373821

/-! ## A373821.P15854848232455945595

`runs[runs[A092243(n+2)]]`
-/

namespace A373821.P15854848232455945595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092243 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P15854848232455945595

namespace A373821

/-- `runs[runs[A092243(n+2)]]` -/
def P15854848232455945595.Spec : Prop :=
  ∀ n, (P15854848232455945595.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P15041218480824245380

`runs[A333254(n+2)]`
-/

namespace A373821.P15041218480824245380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P15041218480824245380

namespace A373821

/-- `runs[A333254(n+2)]` -/
def P15041218480824245380.Spec : Prop :=
  ∀ n, (P15041218480824245380.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P7195300897036334214

`runs[runs[A176246(n+1)]]`
-/

namespace A373821.P7195300897036334214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176246 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P7195300897036334214

namespace A373821

/-- `runs[runs[A176246(n+1)]]` -/
def P7195300897036334214.Spec : Prop :=
  ∀ n, (P7195300897036334214.a n : ℤ) = A373821 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7195300897036334214.correct : P7195300897036334214.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373821] [A373821.P7195300897036334214.f2, A373821.P7195300897036334214.f1, A373821.P7195300897036334214.a, A373821.P14724612053686344014.f2, A373821.P14724612053686344014.f1, A373821.P14724612053686344014.a] [A001223, A001223.P5034056745985311719.a, A176246, A176246.P14955082673946823167.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A373821

/-! ## A373821.P17759208693567612902

`runs[runs[A028334(n+2)]]`
-/

namespace A373821.P17759208693567612902
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P17759208693567612902

namespace A373821

/-- `runs[runs[A028334(n+2)]]` -/
def P17759208693567612902.Spec : Prop :=
  ∀ n, (P17759208693567612902.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P12158185302764004300

`runs[runs[A100820(1+n)]]`
-/

namespace A373821.P12158185302764004300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100820 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P12158185302764004300

namespace A373821

/-- `runs[runs[A100820(1+n)]]` -/
def P12158185302764004300.Spec : Prop :=
  ∀ n, (P12158185302764004300.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P7846578916874744780

`runs[runs[A140299(n+1)]]`
-/

namespace A373821.P7846578916874744780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140299 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P7846578916874744780

namespace A373821

/-- `runs[runs[A140299(n+1)]]` -/
def P7846578916874744780.Spec : Prop :=
  ∀ n, (P7846578916874744780.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P7398860881499488118

`runs[runs[A046933(n+2)]]`
-/

namespace A373821.P7398860881499488118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P7398860881499488118

namespace A373821

/-- `runs[runs[A046933(n+2)]]` -/
def P7398860881499488118.Spec : Prop :=
  ∀ n, (P7398860881499488118.a n : ℤ) = A373821 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7398860881499488118.correct : P7398860881499488118.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373821] [A373821.P7398860881499488118.f2, A373821.P7398860881499488118.f1, A373821.P7398860881499488118.a, A373821.P14724612053686344014.f2, A373821.P14724612053686344014.f1, A373821.P14724612053686344014.a] [A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A373821

/-! ## A373821.P10516111226259881774

`runs[runs[A062357(n+2)]]`
-/

namespace A373821.P10516111226259881774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062357 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P10516111226259881774

namespace A373821

/-- `runs[runs[A062357(n+2)]]` -/
def P10516111226259881774.Spec : Prop :=
  ∀ n, (P10516111226259881774.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P16774593174430792435

`runs[runs[A074927(n+2)]]`
-/

namespace A373821.P16774593174430792435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074927 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P16774593174430792435

namespace A373821

/-- `runs[runs[A074927(n+2)]]` -/
def P16774593174430792435.Spec : Prop :=
  ∀ n, (P16774593174430792435.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P17493956225721189566

`runs[runs[A076821(n+2)]]`
-/

namespace A373821.P17493956225721189566
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076821 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P17493956225721189566

namespace A373821

/-- `runs[runs[A076821(n+2)]]` -/
def P17493956225721189566.Spec : Prop :=
  ∀ n, (P17493956225721189566.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P17145916379823984533

`runs[runs[A082910(n+2)]]`
-/

namespace A373821.P17145916379823984533
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082910 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P17145916379823984533

namespace A373821

/-- `runs[runs[A082910(n+2)]]` -/
def P17145916379823984533.Spec : Prop :=
  ∀ n, (P17145916379823984533.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P15552617586974169864

`runs[runs[A100803(n+2)]]`
-/

namespace A373821.P15552617586974169864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100803 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P15552617586974169864

namespace A373821

/-- `runs[runs[A100803(n+2)]]` -/
def P15552617586974169864.Spec : Prop :=
  ∀ n, (P15552617586974169864.a n : ℤ) = A373821 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15552617586974169864.correct : P15552617586974169864.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373821] [A373821.P15552617586974169864.f2, A373821.P15552617586974169864.f1, A373821.P15552617586974169864.a, A373821.P14724612053686344014.f2, A373821.P14724612053686344014.f1, A373821.P14724612053686344014.a] [A001223, A001223.P5034056745985311719.a, A100803, A100803.P18284078702291543981.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A373821

/-! ## A373821.P2089467506803446147

`runs[runs[A137780(n+2)]]`
-/

namespace A373821.P2089467506803446147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137780 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P2089467506803446147

namespace A373821

/-- `runs[runs[A137780(n+2)]]` -/
def P2089467506803446147.Spec : Prop :=
  ∀ n, (P2089467506803446147.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P827728210208190521

`runs[runs[A167770(n+2)]]`
-/

namespace A373821.P827728210208190521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167770 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P827728210208190521

namespace A373821

/-- `runs[runs[A167770(n+2)]]` -/
def P827728210208190521.Spec : Prop :=
  ∀ n, (P827728210208190521.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P9651937412919905920

`runs[runs[A175038(n+2)]]`
-/

namespace A373821.P9651937412919905920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175038 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P9651937412919905920

namespace A373821

/-- `runs[runs[A175038(n+2)]]` -/
def P9651937412919905920.Spec : Prop :=
  ∀ n, (P9651937412919905920.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P17695521141881156084

`runs[runs[A218075(n+2)]]`
-/

namespace A373821.P17695521141881156084
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218075 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P17695521141881156084

namespace A373821

/-- `runs[runs[A218075(n+2)]]` -/
def P17695521141881156084.Spec : Prop :=
  ∀ n, (P17695521141881156084.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P14166182736945157059

`runs[runs[A075526(n+2)]]`
-/

namespace A373821.P14166182736945157059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P14166182736945157059

namespace A373821

/-- `runs[runs[A075526(n+2)]]` -/
def P14166182736945157059.Spec : Prop :=
  ∀ n, (P14166182736945157059.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P6480443096733481386

`runs[runs[A054541(n+3)]]`
-/

namespace A373821.P6480443096733481386
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P6480443096733481386

namespace A373821

/-- `runs[runs[A054541(n+3)]]` -/
def P6480443096733481386.Spec : Prop :=
  ∀ n, (P6480443096733481386.a n : ℤ) = A373821 (n + 1)

end A373821

/-! ## A373821.P12871636988933985559

`runs[runs[A076368(n+3)]]`
-/

namespace A373821.P12871636988933985559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373821.P12871636988933985559

namespace A373821

/-- `runs[runs[A076368(n+3)]]` -/
def P12871636988933985559.Spec : Prop :=
  ∀ n, (P12871636988933985559.a n : ℤ) = A373821 (n + 1)

end A373821

/-!
# A373822: Sum of the n-th maximal run of first differences of odd primes.

The programs for A373822, the canonical program `A373822.P12172965673073767459` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373822 has offset 1).

The definition of A373822 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9156 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373822.P12172965673073767459

`Δ[A178943(2+n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373822

/-- `Δ[A178943(2+n)]` -/
def P12172965673073767459.Spec : Prop :=
  ∀ n, P12172965673073767459.a n = A373822 (n + 1)

theorem P12172965673073767459.correct : P12172965673073767459.Spec := by
  intro n
  simp only [A373822, Nat.add_sub_cancel]

end A373822

/-! ## A373822.P8441214782288357765

`runs[A166597(3+n)]`
-/

namespace A373822.P8441214782288357765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (3 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373822.P8441214782288357765

namespace A373822

/-- `runs[A166597(3+n)]` -/
def P8441214782288357765.Spec : Prop :=
  ∀ n, (P8441214782288357765.a n : ℤ) = A373822 (n + 1)

end A373822

/-! ## A373822.P9048331653816569259

`2*A373823(1+n)`
-/

namespace A373822.P9048331653816569259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A373823 (1 + n)

end

end A373822.P9048331653816569259

namespace A373822

/-- `2*A373823(1+n)` -/
def P9048331653816569259.Spec : Prop :=
  ∀ n, P9048331653816569259.a n = A373822 (n + 1)

end A373822

/-! ## A373822.P4478337527752673207

`A004277(A373823(n+1))`
-/

namespace A373822.P4478337527752673207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A373823 (n + 1)).toNat

end

end A373822.P4478337527752673207

namespace A373822

/-- `A004277(A373823(n+1))` -/
def P4478337527752673207.Spec : Prop :=
  ∀ n, P4478337527752673207.a n = A373822 (n + 1)

end A373822

/-! ## A373822.P5072590088725330060

`A178943(n+3)-A178943(n+2)`
-/

namespace A373822.P5072590088725330060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178943 (n + 3) - A178943 (n + 2)

end

end A373822.P5072590088725330060

namespace A373822

/-- `A178943(n+3)-A178943(n+2)` -/
def P5072590088725330060.Spec : Prop :=
  ∀ n, P5072590088725330060.a n = A373822 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5072590088725330060.correct : P5072590088725330060.Spec := by
  sequence_tactic Tactics.unfold_ring [A373822] [A373822.P5072590088725330060.a, A373822.P12172965673073767459.f1, A373822.P12172965673073767459.a] []

end A373822

/-! ## A373822.P8036760694541295319

`A037201(n+2)*A333254(n+2)`
-/

namespace A373822.P8036760694541295319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037201 (n + 2) * A333254 (n + 2)

end

end A373822.P8036760694541295319

namespace A373822

/-- `A037201(n+2)*A333254(n+2)` -/
def P8036760694541295319.Spec : Prop :=
  ∀ n, P8036760694541295319.a n = A373822 (n + 1)

end A373822

/-! ## A373822.P11038348210511634174

`2*runs[A072680(2*(n+2))]`
-/

namespace A373822.P11038348210511634174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072680 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A373822.P11038348210511634174

namespace A373822

/-- `2*runs[A072680(2*(n+2))]` -/
def P11038348210511634174.Spec : Prop :=
  ∀ n, (P11038348210511634174.a n : ℤ) = A373822 (n + 1)

end A373822

/-! ## A373822.P12030946187875741084

`2*runs[A060267(n+2)]`
-/

namespace A373822.P12030946187875741084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060267 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A373822.P12030946187875741084

namespace A373822

/-- `2*runs[A060267(n+2)]` -/
def P12030946187875741084.Spec : Prop :=
  ∀ n, (P12030946187875741084.a n : ℤ) = A373822 (n + 1)

end A373822

/-! ## A373822.P17505635156354405521

`Δ[p?[A225496(n+3)]]`
-/

namespace A373822.P17505635156354405521
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225496 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373822.P17505635156354405521

namespace A373822

/-- `Δ[p?[A225496(n+3)]]` -/
def P17505635156354405521.Spec : Prop :=
  ∀ n, P17505635156354405521.a n = A373822 (n + 1)

end A373822

/-!
# A373823: Half the sum of the n-th maximal run of first differences of odd primes.

The programs for A373823, the canonical program `A373823.P5726747797304861007` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373823 has offset 1).

The definition of A373823 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9156 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373823.P15741536955784859327

`A373822(n+1)/2`
-/

namespace A373823.P15741536955784859327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A373822 (n + 1) : ℚ) / 2

end

end A373823.P15741536955784859327

namespace A373823

/-- `A373822(n+1)/2` -/
def P15741536955784859327.Spec : Prop :=
  ∀ n, P15741536955784859327.a n = (A373823 (n + 1) : ℚ)

end A373823

/-! ## A373823.P1942514903330601531

`Δ[A178943(2+n)/2]`
-/

namespace A373823.P1942514903330601531
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178943 (2 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373823.P1942514903330601531

namespace A373823

/-- `Δ[A178943(2+n)/2]` -/
def P1942514903330601531.Spec : Prop :=
  ∀ n, P1942514903330601531.a n = (A373823 (n + 1) : ℚ)

end A373823

/-! ## A373823.P5726747797304861007

`runs[A166597(2*(n+2))]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373823

/-- `runs[A166597(2*(n+2))]` -/
def P5726747797304861007.Spec : Prop :=
  ∀ n, (P5726747797304861007.a n : ℤ) = A373823 (n + 1)

theorem P5726747797304861007.correct : P5726747797304861007.Spec := by
  intro n
  simp only [A373823, Nat.add_sub_cancel]

end A373823

/-! ## A373823.P17879979857885354113

`runs[A166597(n+3)]/2`
-/

namespace A373823.P17879979857885354113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℚ) / 2

end

end A373823.P17879979857885354113

namespace A373823

/-- `runs[A166597(n+3)]/2` -/
def P17879979857885354113.Spec : Prop :=
  ∀ n, P17879979857885354113.a n = (A373823 (n + 1) : ℚ)

end A373823

/-! ## A373823.P11032512225514182230

`A001281(A373822(n+1))`
-/

namespace A373823.P11032512225514182230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A373822 (n + 1)).toNat

end

end A373823.P11032512225514182230

namespace A373823

/-- `A001281(A373822(n+1))` -/
def P11032512225514182230.Spec : Prop :=
  ∀ n, P11032512225514182230.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P16033781417968416181

`Δ[A005097(A333214(n+1))]`
-/

namespace A373823.P16033781417968416181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (A333214 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373823.P16033781417968416181

namespace A373823

/-- `Δ[A005097(A333214(n+1))]` -/
def P16033781417968416181.Spec : Prop :=
  ∀ n, P16033781417968416181.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P8321918670099915485

`A123108(Δ[A178943(n+2)])`
-/

namespace A373823.P8321918670099915485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178943 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (f1 (n + 1) - f1 n).toNat

end

end A373823.P8321918670099915485

namespace A373823

/-- `A123108(Δ[A178943(n+2)])` -/
def P8321918670099915485.Spec : Prop :=
  ∀ n, P8321918670099915485.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P9007394588189996913

`A006370(runs[A166597(n+3)])`
-/

namespace A373823.P9007394588189996913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A373823.P9007394588189996913

namespace A373823

/-- `A006370(runs[A166597(n+3)])` -/
def P9007394588189996913.Spec : Prop :=
  ∀ n, P9007394588189996913.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P503451765532117690

`A028242(runs[A166597(n+3)]+1)`
-/

namespace A373823.P503451765532117690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 1)

end

end A373823.P503451765532117690

namespace A373823

/-- `A028242(runs[A166597(n+3)]+1)` -/
def P503451765532117690.Spec : Prop :=
  ∀ n, P503451765532117690.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P10699403153096636953

`A333254(n+2)*A373947(n+1)`
-/

namespace A373823.P10699403153096636953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 2) * A373947 (n + 1)

end

end A373823.P10699403153096636953

namespace A373823

/-- `A333254(n+2)*A373947(n+1)` -/
def P10699403153096636953.Spec : Prop :=
  ∀ n, P10699403153096636953.a n = A373823 (n + 1)

end A373823

/-! ## A373823.P1508094751118569691

`runs[A072680(2*(n+2))]`
-/

namespace A373823.P1508094751118569691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072680 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373823.P1508094751118569691

namespace A373823

/-- `runs[A072680(2*(n+2))]` -/
def P1508094751118569691.Spec : Prop :=
  ∀ n, (P1508094751118569691.a n : ℤ) = A373823 (n + 1)

end A373823

/-! ## A373823.P8608312939916561617

`runs[A060267(2+n)]`
-/

namespace A373823.P8608312939916561617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060267 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A373823.P8608312939916561617

namespace A373823

/-- `runs[A060267(2+n)]` -/
def P8608312939916561617.Spec : Prop :=
  ∀ n, (P8608312939916561617.a n : ℤ) = A373823 (n + 1)

end A373823

/-! ## A373823.P12591547807171463966

`Δ[eq[1, A346399(2*n+3)]]`
-/

namespace A373823.P12591547807171463966
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346399 (2 * n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373823.P12591547807171463966

namespace A373823

/-- `Δ[eq[1, A346399(2*n+3)]]` -/
def P12591547807171463966.Spec : Prop :=
  ∀ n, P12591547807171463966.a n = A373823 (n + 1)

end A373823

/-!
# A373824: Sorted positions of first appearances in the run-lengths (differing by 0) of the run-lengths (differing by 2) of the odd primes.

The programs for A373824, there is no canonical definition to state claims against.
-/

/-! ## A373824.P7152303239275516444

`record[A373825(A373819(n+1))]`
-/

namespace A373824.P7152303239275516444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373825 (A373819 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373824.P7152303239275516444

/-!
# A373825: Position of first appearance of n in the run-lengths (differing by 0) of the run-lengths (differing by 2) of the odd primes.

The programs for A373825, there is no canonical definition to state claims against.
-/

/-! ## A373825.P15077341609139999922

`fo[A373819(n+1)-1]+1`
-/

namespace A373825.P15077341609139999922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373819 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A373825.P15077341609139999922

/-!
# A373826: Sorted positions of first appearances in the run-lengths (differing by 0) of the antirun-lengths (differing by > 2) of the odd primes.

The programs for A373826, there is no canonical definition to state claims against.
-/

/-! ## A373826.P328089508913917909

`record[A373827(A347788(n)+1)]`
-/

namespace A373826.P328089508913917909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373827 (A347788 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373826.P328089508913917909

/-!
# A373827: Position of first appearance of n in the run-lengths (differing by 0) of the antirun-lengths (differing by > 2) of the odd primes.

The programs for A373827, there is no canonical definition to state claims against.
-/

/-! ## A373827.P4535517586823820063

`A373826(Δ[ceil(n²/12)]+or(1, n))`
-/

namespace A373827.P4535517586823820063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 12⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373826 (f1 (n + 1) - f1 n + (Nat.lor 1 n : ℤ)).toNat

end

end A373827.P4535517586823820063

/-!
# A373829: Number of inefficient arrangements in A373182, where inefficient means that the maximum number of persons that a seating arrangement can hold is not achieved.

The programs for A373829, there is no canonical definition to state claims against.
-/

/-! ## A373829.P8097037723768163365

`A373182(n+1)-ceil((n+2)/2)!`
-/

namespace A373829.P8097037723768163365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373182 (n + 1) - (Nat.factorial ⌈(n + 2 : ℚ) / 2⌉.toNat : ℤ)

end

end A373829.P8097037723768163365

/-! ## A373829.P7208557362616926860

`A212598(A373182(n+1))`
-/

namespace A373829.P7208557362616926860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212598 (A373182 (n + 1)).toNat

end

end A373829.P7208557362616926860

/-!
# A373830: a(n) = 1 if the primorial base representation of n has alternating digit sum that is a multiple of 3, otherwise 0.

The programs for A373830, the canonical program `A373830.P15567331108271261023` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373830 has offset 0).

The definition of A373830 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373830.P8924695391917497834

`char[A373831(n+1)]`
-/

namespace A373830.P8924695391917497834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373830.P8924695391917497834

namespace A373830

/-- `char[A373831(n+1)]` -/
def P8924695391917497834.Spec : Prop :=
  ∀ n, (P8924695391917497834.a n : ℤ) = A373830 n

end A373830

/-! ## A373830.P1736384892858639243

`A373604(abs(A373605(n)))`
-/

namespace A373830.P1736384892858639243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373604 |A373605 n|.toNat

end

end A373830.P1736384892858639243

namespace A373830

/-- `A373604(abs(A373605(n)))` -/
def P1736384892858639243.Spec : Prop :=
  ∀ n, P1736384892858639243.a n = A373830 n

end A373830

/-! ## A373830.P15567331108271261023

`A079978(A373605(n)²)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373830

/-- `A079978(A373605(n)²)` -/
def P15567331108271261023.Spec : Prop :=
  ∀ n, P15567331108271261023.a n = A373830 n

theorem P15567331108271261023.correct : P15567331108271261023.Spec := by
  intro n
  simp only [A373830]

end A373830

/-! ## A373830.P17140874516037027921

`A095130(A131640(n))`
-/

namespace A373830.P17140874516037027921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095130 (A131640 n).toNat

end

end A373830.P17140874516037027921

namespace A373830

/-- `A095130(A131640(n))` -/
def P17140874516037027921.Spec : Prop :=
  ∀ n, P17140874516037027921.a n = A373830 n

end A373830

/-! ## A373830.P3100104001290108805

`A267142(A096023(n+1))`
-/

namespace A373830.P3100104001290108805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267142 (A096023 (n + 1)).toNat

end

end A373830.P3100104001290108805

namespace A373830

/-- `A267142(A096023(n+1))` -/
def P3100104001290108805.Spec : Prop :=
  ∀ n, P3100104001290108805.a n = A373830 n

end A373830

/-! ## A373830.P1609744565577430169

`A353350(A276086(n))`
-/

namespace A373830.P1609744565577430169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353350 (A276086 n).toNat

end

end A373830.P1609744565577430169

namespace A373830

/-- `A353350(A276086(n))` -/
def P1609744565577430169.Spec : Prop :=
  ∀ n, P1609744565577430169.a n = A373830 n

end A373830

/-!
# A373831: Numbers whose primorial base representation has alternating digit sum that is a multiple of 3.

The programs for A373831, the canonical program `A373831.P8717618971290599942` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373831 has offset 1).

The definition of A373831 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373831.P8717618971290599942

`lt[0, A373830(n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373831

/-- `lt[0, A373830(n)]` -/
def P8717618971290599942.Spec : Prop :=
  ∀ n, (P8717618971290599942.a n : ℤ) = A373831 (n + 1)

theorem P8717618971290599942.correct : P8717618971290599942.Spec := by
  intro n
  simp only [A373831, Nat.add_sub_cancel]

end A373831

/-! ## A373831.P17562742897619202766

`record[A373830(n+1)*(n+1)]`
-/

namespace A373831.P17562742897619202766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373830 (n + 1) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373831.P17562742897619202766

namespace A373831

/-- `record[A373830(n+1)*(n+1)]` -/
def P17562742897619202766.Spec : Prop :=
  ∀ n, P17562742897619202766.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P17894810753523137517

`filter[gcd(n, floor(n/2)), A373830(#)]`
-/

namespace A373831.P17894810753523137517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j) = 1) n)

end

end A373831.P17894810753523137517

namespace A373831

/-- `filter[gcd(n, floor(n/2)), A373830(#)]` -/
def P17894810753523137517.Spec : Prop :=
  ∀ n, (P17894810753523137517.a n : ℤ) = A373831 (n + 1)

end A373831

/-! ## A373831.P1802530214826641180

`record[n*A079978(A373605(n)²)]`
-/

namespace A373831.P1802530214826641180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A079978 (A373605 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373831.P1802530214826641180

namespace A373831

/-- `record[n*A079978(A373605(n)²)]` -/
def P1802530214826641180.Spec : Prop :=
  ∀ n, P1802530214826641180.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P3113517881336516772

`filter[A004482(n), A373830(#)]`
-/

namespace A373831.P3113517881336516772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P3113517881336516772

namespace A373831

/-- `filter[A004482(n), A373830(#)]` -/
def P3113517881336516772.Spec : Prop :=
  ∀ n, P3113517881336516772.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P5056076305187835598

`filter[A014681(n), A373830(#)]`
-/

namespace A373831.P5056076305187835598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P5056076305187835598

namespace A373831

/-- `filter[A014681(n), A373830(#)]` -/
def P5056076305187835598.Spec : Prop :=
  ∀ n, P5056076305187835598.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P5339815941593914090

`filter[A159958(n), A373830(#)]`
-/

namespace A373831.P5339815941593914090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159958 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P5339815941593914090

namespace A373831

/-- `filter[A159958(n), A373830(#)]` -/
def P5339815941593914090.Spec : Prop :=
  ∀ n, P5339815941593914090.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P15494797230149472947

`filter[A236348(n), A373830(#)]`
-/

namespace A373831.P15494797230149472947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P15494797230149472947

namespace A373831

/-- `filter[A236348(n), A373830(#)]` -/
def P15494797230149472947.Spec : Prop :=
  ∀ n, P15494797230149472947.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P16087729700452750132

`filter[A288119(n), A373830(#)]`
-/

namespace A373831.P16087729700452750132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288119 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P16087729700452750132

namespace A373831

/-- `filter[A288119(n), A373830(#)]` -/
def P16087729700452750132.Spec : Prop :=
  ∀ n, P16087729700452750132.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P9341273889864022778

`filter[A330396(n), A373830(#)]`
-/

namespace A373831.P9341273889864022778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P9341273889864022778

namespace A373831

/-- `filter[A330396(n), A373830(#)]` -/
def P9341273889864022778.Spec : Prop :=
  ∀ n, P9341273889864022778.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P9230515927498273549

`filter[A004442(n), A373830(#)]`
-/

namespace A373831.P9230515927498273549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P9230515927498273549

namespace A373831

/-- `filter[A004442(n), A373830(#)]` -/
def P9230515927498273549.Spec : Prop :=
  ∀ n, P9230515927498273549.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P17942765723141474486

`filter[A004483(n), A373830(#)]`
-/

namespace A373831.P17942765723141474486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P17942765723141474486

namespace A373831

/-- `filter[A004483(n), A373830(#)]` -/
def P17942765723141474486.Spec : Prop :=
  ∀ n, P17942765723141474486.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P3182114145478510630

`filter[A064429(n), A373830(#)]`
-/

namespace A373831.P3182114145478510630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P3182114145478510630

namespace A373831

/-- `filter[A064429(n), A373830(#)]` -/
def P3182114145478510630.Spec : Prop :=
  ∀ n, P3182114145478510630.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P3977636774124310681

`filter[A080412(n), A373830(#)]`
-/

namespace A373831.P3977636774124310681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P3977636774124310681

namespace A373831

/-- `filter[A080412(n), A373830(#)]` -/
def P3977636774124310681.Spec : Prop :=
  ∀ n, P3977636774124310681.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P11193784270530680450

`filter[A143579(n), A373830(#)]`
-/

namespace A373831.P11193784270530680450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P11193784270530680450

namespace A373831

/-- `filter[A143579(n), A373830(#)]` -/
def P11193784270530680450.Spec : Prop :=
  ∀ n, P11193784270530680450.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P2022203033687356037

`filter[A160017(n), A373830(#)]`
-/

namespace A373831.P2022203033687356037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P2022203033687356037

namespace A373831

/-- `filter[A160017(n), A373830(#)]` -/
def P2022203033687356037.Spec : Prop :=
  ∀ n, P2022203033687356037.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P6963005360335964447

`eq[A329684(n), A373830(n)]`
-/

namespace A373831.P6963005360335964447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373830 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373831.P6963005360335964447

namespace A373831

/-- `eq[A329684(n), A373830(n)]` -/
def P6963005360335964447.Spec : Prop :=
  ∀ n, (P6963005360335964447.a n : ℤ) = A373831 (n + 1)

end A373831

/-! ## A373831.P9398900540356383743

`eq[A373565(n), A373830(n)]`
-/

namespace A373831.P9398900540356383743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373830 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373831.P9398900540356383743

namespace A373831

/-- `eq[A373565(n), A373830(n)]` -/
def P9398900540356383743.Spec : Prop :=
  ∀ n, (P9398900540356383743.a n : ℤ) = A373831 (n + 1)

end A373831

/-! ## A373831.P15900566187141463290

`filter[A253074(n+1), A373830(#)]`
-/

namespace A373831.P15900566187141463290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253074 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373830 (f1 j).toNat = 1) n)

end

end A373831.P15900566187141463290

namespace A373831

/-- `filter[A253074(n+1), A373830(#)]` -/
def P15900566187141463290.Spec : Prop :=
  ∀ n, P15900566187141463290.a n = A373831 (n + 1)

end A373831

/-! ## A373831.P3885946091336049196

`eq[A045496(n+1), A373830(n)]`
-/

namespace A373831.P3885946091336049196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373830 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373831.P3885946091336049196

namespace A373831

/-- `eq[A045496(n+1), A373830(n)]` -/
def P3885946091336049196.Spec : Prop :=
  ∀ n, (P3885946091336049196.a n : ℤ) = A373831 (n + 1)

end A373831

/-!
# A373832: a(n) = n mod A276150(n), where A276150 is the digit sum in the primorial base.

The programs for A373832, the canonical program `A373832.P1127002514526717850` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373832 has offset 1).

The definition of A373832 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276150, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373832.P1127002514526717850

`(n+1)%A276150(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373832

/-- `(n+1)%A276150(n+1)` -/
def P1127002514526717850.Spec : Prop :=
  ∀ n, P1127002514526717850.a n = A373832 (n + 1)

theorem P1127002514526717850.correct : P1127002514526717850.Spec := by
  intro n
  simp only [A373832, Nat.add_sub_cancel]

end A373832

/-! ## A373832.P15889762637821556455

`A373850(A276086(n+1))`
-/

namespace A373832.P15889762637821556455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373850 (A276086 (n + 1)).toNat

end

end A373832.P15889762637821556455

namespace A373832

/-- `A373850(A276086(n+1))` -/
def P15889762637821556455.Spec : Prop :=
  ∀ n, P15889762637821556455.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P10403397716633783024

`A000027(n+1)%A328630(A328626(n+1))`
-/

namespace A373832.P10403397716633783024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A328630 (A328626 (n + 1)).toNat)

end

end A373832.P10403397716633783024

namespace A373832

/-- `A000027(n+1)%A328630(A328626(n+1))` -/
def P10403397716633783024.Spec : Prop :=
  ∀ n, P10403397716633783024.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P3222731604386267833

`A026741(2*(n+1))%A056239(A328835(n+1))`
-/

namespace A373832.P3222731604386267833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026741 (2 * (n + 1))) (A056239 (A328835 (n + 1)).toNat)

end

end A373832.P3222731604386267833

namespace A373832

/-- `A026741(2*(n+1))%A056239(A328835(n+1))` -/
def P3222731604386267833.Spec : Prop :=
  ∀ n, P3222731604386267833.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P7955694296498625076

`A056239(A000040(n+1))%A341513(n+1)`
-/

namespace A373832.P7955694296498625076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056239 (A000040 (n + 1)).toNat) (A341513 (n + 1))

end

end A373832.P7955694296498625076

namespace A373832

/-- `A056239(A000040(n+1))%A341513(n+1)` -/
def P7955694296498625076.Spec : Prop :=
  ∀ n, P7955694296498625076.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P16729338840659465342

`A028310(n+1)%A007953(A049345(n+1))`
-/

namespace A373832.P16729338840659465342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 (n + 1)) (A007953 (A049345 (n + 1)).toNat)

end

end A373832.P16729338840659465342

namespace A373832

/-- `A028310(n+1)%A007953(A049345(n+1))` -/
def P16729338840659465342.Spec : Prop :=
  ∀ n, P16729338840659465342.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P2721577428405779173

`A296882(n+1)%A001222(A276086(n+1))`
-/

namespace A373832.P2721577428405779173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296882 (n + 1)) (A001222 (A276086 (n + 1)).toNat)

end

end A373832.P2721577428405779173

namespace A373832

/-- `A296882(n+1)%A001222(A276086(n+1))` -/
def P2721577428405779173.Spec : Prop :=
  ∀ n, P2721577428405779173.a n = A373832 (n + 1)

end A373832

/-! ## A373832.P7270066090894799760

`A008619(2*n+1)%A001222(A276086(n+1))`
-/

namespace A373832.P7270066090894799760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008619 (2 * n + 1)) (A001222 (A276086 (n + 1)).toNat)

end

end A373832.P7270066090894799760

namespace A373832

/-- `A008619(2*n+1)%A001222(A276086(n+1))` -/
def P7270066090894799760.Spec : Prop :=
  ∀ n, P7270066090894799760.a n = A373832 (n + 1)

end A373832

/-!
# A373833: a(n) = gcd(n, A276150(n)), where A276150 is the digit sum in the primorial base.

The programs for A373833, the canonical program `A373833.P1677573499582523216` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373833 has offset 0).

The definition of A373833 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276150, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373833.P1677573499582523216

`gcd(n, A276150(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373833

/-- `gcd(n, A276150(n))` -/
def P1677573499582523216.Spec : Prop :=
  ∀ n, (P1677573499582523216.a n : ℤ) = A373833 n

theorem P1677573499582523216.correct : P1677573499582523216.Spec := by
  intro n
  simp only [A373833]

end A373833

/-! ## A373833.P15672920687075911800

`A373835(A276086(n))`
-/

namespace A373833.P15672920687075911800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373835 (A276086 n).toNat

end

end A373833.P15672920687075911800

namespace A373833

/-- `A373835(A276086(n))` -/
def P15672920687075911800.Spec : Prop :=
  ∀ n, P15672920687075911800.a n = A373833 n

end A373833

/-! ## A373833.P13725259489644992310

`gcd(char[1]+n, A007953(A049345(n)))`
-/

namespace A373833.P13725259489644992310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((if ∃ j, f1 j = n then 1 else 0) + n : ℕ) : ℤ) (A007953 (A049345 n).toNat)

end

end A373833.P13725259489644992310

namespace A373833

/-- `gcd(char[1]+n, A007953(A049345(n)))` -/
def P13725259489644992310.Spec : Prop :=
  ∀ n, (P13725259489644992310.a n : ℤ) = A373833 n

end A373833

/-! ## A373833.P16439105527195588132

`gcd(n*(-1)^n, A001222(A278226(n)))`
-/

namespace A373833.P16439105527195588132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) * (-1) ^ n) (A001222 (A278226 n).toNat)

end

end A373833.P16439105527195588132

namespace A373833

/-- `gcd(n*(-1)^n, A001222(A278226(n)))` -/
def P16439105527195588132.Spec : Prop :=
  ∀ n, (P16439105527195588132.a n : ℤ) = A373833 n

end A373833

/-! ## A373833.P6591701530889081986

`gcd(A000120(A277022(n)), A181983(n))`
-/

namespace A373833.P6591701530889081986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000120 (A277022 n).toNat) (A181983 n)

end

end A373833.P6591701530889081986

namespace A373833

/-- `gcd(A000120(A277022(n)), A181983(n))` -/
def P6591701530889081986.Spec : Prop :=
  ∀ n, (P6591701530889081986.a n : ℤ) = A373833 n

end A373833

/-! ## A373833.P13795540738208353305

`gcd(A000290(n), A001222(A276086(n)))`
-/

namespace A373833.P13795540738208353305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000290 n) (A001222 (A276086 n).toNat)

end

end A373833.P13795540738208353305

namespace A373833

/-- `gcd(A000290(n), A001222(A276086(n)))` -/
def P13795540738208353305.Spec : Prop :=
  ∀ n, (P13795540738208353305.a n : ℤ) = A373833 n

end A373833

/-!
# A373834: a(n) = 1 if n is a multiple of A276150(n), otherwise 0, where A276150 is the digit sum in the primorial base.

The programs for A373834, the canonical program `A373834.P18253367396487661828` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373834 has offset 0).

The definition of A373834 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373851, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373834.P18253367396487661828

`A373851(A276086(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373834

/-- `A373851(A276086(n))` -/
def P18253367396487661828.Spec : Prop :=
  ∀ n, P18253367396487661828.a n = A373834 n

theorem P18253367396487661828.correct : P18253367396487661828.Spec := by
  intro n
  simp only [A373834]

end A373834

/-! ## A373834.P16655189682112823079

`C(char[A333426(n+1)]+1, 2)^n`
-/

namespace A373834.P16655189682112823079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1) 2 ^ n

end

end A373834.P16655189682112823079

namespace A373834

/-- `C(char[A333426(n+1)]+1, 2)^n` -/
def P16655189682112823079.Spec : Prop :=
  ∀ n, (P16655189682112823079.a n : ℤ) = A373834 n

end A373834

/-! ## A373834.P8702571557965328653

`(16^A373832(round(sqrt(n²+1))))%4`
-/

namespace A373834.P8702571557965328653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((16 : ℚ) ^ (A373832 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℤ))) 4

end

end A373834.P8702571557965328653

namespace A373834

/-- `(16^A373832(round(sqrt(n²+1))))%4` -/
def P8702571557965328653.Spec : Prop :=
  ∀ n, P8702571557965328653.a n = A373834 n

end A373834

/-! ## A373834.P14309656065537094070

`A000007(n)+char[A333426(n+1)]`
-/

namespace A373834.P14309656065537094070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333426 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A373834.P14309656065537094070

namespace A373834

/-- `A000007(n)+char[A333426(n+1)]` -/
def P14309656065537094070.Spec : Prop :=
  ∀ n, P14309656065537094070.a n = A373834 n

end A373834

/-! ## A373834.P2165992473472008922

`(char[A333426(n+1)]-A000038(n))^n²`
-/

namespace A373834.P2165992473472008922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333426 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A000038 n) ^ n ^ 2

end

end A373834.P2165992473472008922

namespace A373834

/-- `(char[A333426(n+1)]-A000038(n))^n²` -/
def P2165992473472008922.Spec : Prop :=
  ∀ n, P2165992473472008922.a n = A373834 n

end A373834

/-! ## A373834.P8544382884960421171

`A061007(A098365(n+1))+char[A333426(n+1)]`
-/

namespace A373834.P8544382884960421171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333426 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061007 (A098365 (n + 1)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A373834.P8544382884960421171

namespace A373834

/-- `A061007(A098365(n+1))+char[A333426(n+1)]` -/
def P8544382884960421171.Spec : Prop :=
  ∀ n, P8544382884960421171.a n = A373834 n

end A373834

/-!
# A373835: a(n) = gcd(bigomega(n), A276085(n)), where bigomega (A001222), and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373835, the canonical program `A373835.P5094601012644144841` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373835 has offset 1).

The definition of A373835 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373835.P5094601012644144841

`gcd(A001222(n+1), A276085(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373835

/-- `gcd(A001222(n+1), A276085(n+1))` -/
def P5094601012644144841.Spec : Prop :=
  ∀ n, (P5094601012644144841.a n : ℤ) = A373835 (n + 1)

theorem P5094601012644144841.correct : P5094601012644144841.Spec := by
  intro n
  simp only [A373835, Nat.add_sub_cancel]

end A373835

/-! ## A373835.P5793222050231525118

`gcd(Δ[A022559(n)], A276085(n+1))`
-/

namespace A373835.P5793222050231525118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A276085 (n + 1))

end

end A373835.P5793222050231525118

namespace A373835

/-- `gcd(Δ[A022559(n)], A276085(n+1))` -/
def P5793222050231525118.Spec : Prop :=
  ∀ n, (P5793222050231525118.a n : ℤ) = A373835 (n + 1)

end A373835

/-! ## A373835.P12031680811716439221

`gcd(A073093(n+1)-1, A376413(A372575(n+1)))`
-/

namespace A373835.P12031680811716439221
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073093 (n + 1) - 1) (A376413 (A372575 (n + 1)).toNat)

end

end A373835.P12031680811716439221

namespace A373835

/-- `gcd(A073093(n+1)-1, A376413(A372575(n+1)))` -/
def P12031680811716439221.Spec : Prop :=
  ∀ n, (P12031680811716439221.a n : ℤ) = A373835 (n + 1)

end A373835

/-! ## A373835.P16769313443084147124

`gcd(A255201(n+1)/2, A276085(A014682(2*(n+1))))`
-/

namespace A373835.P16769313443084147124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A255201 (n + 1) : ℚ) / 2)) (A276085 (A014682 (2 * (n + 1))).toNat)

end

end A373835.P16769313443084147124

namespace A373835

/-- `gcd(A255201(n+1)/2, A276085(A014682(2*(n+1))))` -/
def P16769313443084147124.Spec : Prop :=
  ∀ n, (P16769313443084147124.a n : ℤ) = A373835 (n + 1)

end A373835

/-! ## A373835.P11190510805996566152

`gcd(A276075(n+1), A360616(A000982(2*(n+1))))`
-/

namespace A373835.P11190510805996566152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276075 (n + 1)) (A360616 (A000982 (2 * (n + 1))).toNat)

end

end A373835.P11190510805996566152

namespace A373835

/-- `gcd(A276075(n+1), A360616(A000982(2*(n+1))))` -/
def P11190510805996566152.Spec : Prop :=
  ∀ n, (P11190510805996566152.a n : ℤ) = A373835 (n + 1)

end A373835

/-!
# A373836: a(n) = 1 if bigomega(n) and A276085(n) are both multiples of 3, otherwise 0, where bigomega (A001222) and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373836, the canonical program `A373836.P9775404234224644830` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373836 has offset 1).

The definition of A373836 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373835, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373836.P9775404234224644830

`A079978(A373835(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373836

/-- `A079978(A373835(n+1))` -/
def P9775404234224644830.Spec : Prop :=
  ∀ n, P9775404234224644830.a n = A373836 (n + 1)

theorem P9775404234224644830.correct : P9775404234224644830.Spec := by
  intro n
  simp only [A373836, Nat.add_sub_cancel]

end A373836

/-! ## A373836.P9735494197801965894

`Δ[fp[A373837(n+1)]]`
-/

namespace A373836.P9735494197801965894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373837 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373836.P9735494197801965894

namespace A373836

/-- `Δ[fp[A373837(n+1)]]` -/
def P9735494197801965894.Spec : Prop :=
  ∀ n, P9735494197801965894.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P18106585604390204616

`char[A373837(1+n)-1]`
-/

namespace A373836.P18106585604390204616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373837 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373836.P18106585604390204616

namespace A373836

/-- `char[A373837(1+n)-1]` -/
def P18106585604390204616.Spec : Prop :=
  ∀ n, (P18106585604390204616.a n : ℤ) = A373836 (n + 1)

end A373836

/-! ## A373836.P14440893044096693706

`a(A373835(n+1)%3)` with `a(0)=1, a(1)=0`
-/

namespace A373836.P14440893044096693706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (Int.tmod (A373835 (n + 1)) 3).toNat

end

end A373836.P14440893044096693706

namespace A373836

/-- `a(A373835(n+1)%3)` -/
def P14440893044096693706.Spec : Prop :=
  ∀ n, (P14440893044096693706.a n : ℤ) = A373836 (n + 1)

end A373836

/-! ## A373836.P3663007357912684239

`A144604(A373835(n+1)+2)`
-/

namespace A373836.P3663007357912684239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144604 (A373835 (n + 1) + 2).toNat

end

end A373836.P3663007357912684239

namespace A373836

/-- `A144604(A373835(n+1)+2)` -/
def P3663007357912684239.Spec : Prop :=
  ∀ n, P3663007357912684239.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P3704420586554867176

`A286655(A373835(n+1)+2)`
-/

namespace A373836.P3704420586554867176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286655 (A373835 (n + 1) + 2).toNat

end

end A373836.P3704420586554867176

namespace A373836

/-- `A286655(A373835(n+1)+2)` -/
def P3704420586554867176.Spec : Prop :=
  ∀ n, P3704420586554867176.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P14977565913195360682

`A372573(n+1)*A373975(n+1)`
-/

namespace A373836.P14977565913195360682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (n + 1) * A373975 (n + 1)

end

end A373836.P14977565913195360682

namespace A373836

/-- `A372573(n+1)*A373975(n+1)` -/
def P14977565913195360682.Spec : Prop :=
  ∀ n, P14977565913195360682.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P2100006699992982648

`A230427(gcd(A144938(n+1), A373835(n+1)))`
-/

namespace A373836.P2100006699992982648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230427 (Int.gcd (A144938 (n + 1)) (A373835 (n + 1)))

end

end A373836.P2100006699992982648

namespace A373836

/-- `A230427(gcd(A144938(n+1), A373835(n+1)))` -/
def P2100006699992982648.Spec : Prop :=
  ∀ n, P2100006699992982648.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P1519190342298875131

`A121802((A304465(n+1)+1)²)`
-/

namespace A373836.P1519190342298875131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121802 ((A304465 (n + 1) + 1) ^ 2).toNat

end

end A373836.P1519190342298875131

namespace A373836

/-- `A121802((A304465(n+1)+1)²)` -/
def P1519190342298875131.Spec : Prop :=
  ∀ n, P1519190342298875131.a n = A373836 (n + 1)

end A373836

/-! ## A373836.P3572602246843680885

`and(A078555(n), A373975(n+1))`
-/

namespace A373836.P3572602246843680885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A078555 n) (A373975 (n + 1))

end

end A373836.P3572602246843680885

namespace A373836

/-- `and(A078555(n), A373975(n+1))` -/
def P3572602246843680885.Spec : Prop :=
  ∀ n, P3572602246843680885.a n = A373836 (n + 1)

end A373836

/-!
# A373837: Numbers k such that bigomega(k) and A276085(k) are both multiples of 3, where bigomega (A001222) and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373837, the canonical program `A373837.P11600665445971385302` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373837 has offset 1).

The definition of A373837 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373837.P5940759533195201875

`filter[A305810(n+1), A373836(#)]`
-/

namespace A373837.P5940759533195201875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P5940759533195201875

namespace A373837

/-- `filter[A305810(n+1), A373836(#)]` -/
def P5940759533195201875.Spec : Prop :=
  ∀ n, P5940759533195201875.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P5420901196749116883

`filter[A305811(n+1), A373836(#)]`
-/

namespace A373837.P5420901196749116883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P5420901196749116883

namespace A373837

/-- `filter[A305811(n+1), A373836(#)]` -/
def P5420901196749116883.Spec : Prop :=
  ∀ n, P5420901196749116883.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P10841108223345849941

`filter[A305894(n+1), A373836(#)]`
-/

namespace A373837.P10841108223345849941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P10841108223345849941

namespace A373837

/-- `filter[A305894(n+1), A373836(#)]` -/
def P10841108223345849941.Spec : Prop :=
  ∀ n, P10841108223345849941.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P3911215574325928813

`filter[A305903(n+1), A373836(#)]`
-/

namespace A373837.P3911215574325928813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P3911215574325928813

namespace A373837

/-- `filter[A305903(n+1), A373836(#)]` -/
def P3911215574325928813.Spec : Prop :=
  ∀ n, P3911215574325928813.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P3081811949366202044

`filter[A305904(n+1), A373836(#)]`
-/

namespace A373837.P3081811949366202044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P3081811949366202044

namespace A373837

/-- `filter[A305904(n+1), A373836(#)]` -/
def P3081811949366202044.Spec : Prop :=
  ∀ n, P3081811949366202044.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P13979992317458544144

`filter[A376198(n+1), A373836(#)]`
-/

namespace A373837.P13979992317458544144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376198 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P13979992317458544144

namespace A373837

/-- `filter[A376198(n+1), A373836(#)]` -/
def P13979992317458544144.Spec : Prop :=
  ∀ n, P13979992317458544144.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P11600665445971385302

`filter[A305800(n+1), A373836(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373837

/-- `filter[A305800(n+1), A373836(#)]` -/
def P11600665445971385302.Spec : Prop :=
  ∀ n, P11600665445971385302.a n = A373837 (n + 1)

theorem P11600665445971385302.correct : P11600665445971385302.Spec := by
  intro n
  simp only [A373837, Nat.add_sub_cancel]

end A373837

/-! ## A373837.P961544261984390635

`filter[A305801(n+1), A373836(#)]`
-/

namespace A373837.P961544261984390635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P961544261984390635

namespace A373837

/-- `filter[A305801(n+1), A373836(#)]` -/
def P961544261984390635.Spec : Prop :=
  ∀ n, P961544261984390635.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P9504285488654162146

`filter[A305900(n+1), A373836(#)]`
-/

namespace A373837.P9504285488654162146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P9504285488654162146

namespace A373837

/-- `filter[A305900(n+1), A373836(#)]` -/
def P9504285488654162146.Spec : Prop :=
  ∀ n, P9504285488654162146.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P6684192140448497464

`filter[A319704(n+1), A373836(#)]`
-/

namespace A373837.P6684192140448497464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P6684192140448497464

namespace A373837

/-- `filter[A319704(n+1), A373836(#)]` -/
def P6684192140448497464.Spec : Prop :=
  ∀ n, P6684192140448497464.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P12857638104261166928

`filter[A319707(n+1), A373836(#)]`
-/

namespace A373837.P12857638104261166928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P12857638104261166928

namespace A373837

/-- `filter[A319707(n+1), A373836(#)]` -/
def P12857638104261166928.Spec : Prop :=
  ∀ n, P12857638104261166928.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P5426165184678484259

`filter[A331304(n+1), A373836(#)]`
-/

namespace A373837.P5426165184678484259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P5426165184678484259

namespace A373837

/-- `filter[A331304(n+1), A373836(#)]` -/
def P5426165184678484259.Spec : Prop :=
  ∀ n, P5426165184678484259.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P527133131431997656

`filter[A379000(n+1), A373836(#)]`
-/

namespace A373837.P527133131431997656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P527133131431997656

namespace A373837

/-- `filter[A379000(n+1), A373836(#)]` -/
def P527133131431997656.Spec : Prop :=
  ∀ n, P527133131431997656.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P4359266276244729145

`filter[A305890(n+1), A373836(#)]`
-/

namespace A373837.P4359266276244729145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P4359266276244729145

namespace A373837

/-- `filter[A305890(n+1), A373836(#)]` -/
def P4359266276244729145.Spec : Prop :=
  ∀ n, P4359266276244729145.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P3267763616256509672

`filter[A305979(n+1), A373836(#)]`
-/

namespace A373837.P3267763616256509672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P3267763616256509672

namespace A373837

/-- `filter[A305979(n+1), A373836(#)]` -/
def P3267763616256509672.Spec : Prop :=
  ∀ n, P3267763616256509672.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P3554161919816099857

`filter[A305975(n+1), A373836(#)]`
-/

namespace A373837.P3554161919816099857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P3554161919816099857

namespace A373837

/-- `filter[A305975(n+1), A373836(#)]` -/
def P3554161919816099857.Spec : Prop :=
  ∀ n, P3554161919816099857.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P15825131254218684710

`filter[A305976(n+1), A373836(#)]`
-/

namespace A373837.P15825131254218684710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P15825131254218684710

namespace A373837

/-- `filter[A305976(n+1), A373836(#)]` -/
def P15825131254218684710.Spec : Prop :=
  ∀ n, P15825131254218684710.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P15684989960943703539

`filter[A305901(n+1), A373836(#)]`
-/

namespace A373837.P15684989960943703539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P15684989960943703539

namespace A373837

/-- `filter[A305901(n+1), A373836(#)]` -/
def P15684989960943703539.Spec : Prop :=
  ∀ n, P15684989960943703539.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P16566241833173276010

`filter[A379053(n+1), A373836(#)]`
-/

namespace A373837.P16566241833173276010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P16566241833173276010

namespace A373837

/-- `filter[A379053(n+1), A373836(#)]` -/
def P16566241833173276010.Spec : Prop :=
  ∀ n, P16566241833173276010.a n = A373837 (n + 1)

end A373837

/-! ## A373837.P17064736203116120877

`filter[A324400(n+1), A373836(#)]`
-/

namespace A373837.P17064736203116120877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373836 (f1 j).toNat = 1) n)

end

end A373837.P17064736203116120877

namespace A373837

/-- `filter[A324400(n+1), A373836(#)]` -/
def P17064736203116120877.Spec : Prop :=
  ∀ n, P17064736203116120877.a n = A373837 (n + 1)

end A373837

/-!
# A373838: a(n) = 1 if n and A276150(n) are both multiples of 3, otherwise 0, where A276150 is the digit sum in the primorial base.

The programs for A373838, the canonical program `A373838.P492642340660410059` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373838 has offset 0).

The definition of A373838 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373833, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373838.P492642340660410059

`A079978(A373833(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373838

/-- `A079978(A373833(n))` -/
def P492642340660410059.Spec : Prop :=
  ∀ n, P492642340660410059.a n = A373838 n

theorem P492642340660410059.correct : P492642340660410059.Spec := by
  intro n
  simp only [A373838]

end A373838

/-! ## A373838.P1956227519169011078

`A079978(n)*A373840(n)`
-/

namespace A373838.P1956227519169011078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 n * A373840 n

end

end A373838.P1956227519169011078

namespace A373838

/-- `A079978(n)*A373840(n)` -/
def P1956227519169011078.Spec : Prop :=
  ∀ n, P1956227519169011078.a n = A373838 n

end A373838

/-! ## A373838.P15337206600899641047

`A079978(n)*A079978(A276150(n))`
-/

namespace A373838.P15337206600899641047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 n * A079978 (A276150 n).toNat

end

end A373838.P15337206600899641047

namespace A373838

/-- `A079978(n)*A079978(A276150(n))` -/
def P15337206600899641047.Spec : Prop :=
  ∀ n, P15337206600899641047.a n = A373838 n

end A373838

/-! ## A373838.P1774875032924138187

`A373836(A276086(n))`
-/

namespace A373838.P1774875032924138187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373836 (A276086 n).toNat

end

end A373838.P1774875032924138187

namespace A373838

/-- `A373836(A276086(n))` -/
def P1774875032924138187.Spec : Prop :=
  ∀ n, P1774875032924138187.a n = A373838 n

end A373838

/-! ## A373838.P17710249555685701720

`char[A373839(n+1)]`
-/

namespace A373838.P17710249555685701720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373838.P17710249555685701720

namespace A373838

/-- `char[A373839(n+1)]` -/
def P17710249555685701720.Spec : Prop :=
  ∀ n, (P17710249555685701720.a n : ℤ) = A373838 n

end A373838

/-! ## A373838.P16591276286025365636

`A373840(A088439(n))`
-/

namespace A373838.P16591276286025365636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 (A088439 n).toNat

end

end A373838.P16591276286025365636

namespace A373838

/-- `A373840(A088439(n))` -/
def P16591276286025365636.Spec : Prop :=
  ∀ n, P16591276286025365636.a n = A373838 n

end A373838

/-! ## A373838.P14031235122072087755

`A329680(n)*A373840(n)`
-/

namespace A373838.P14031235122072087755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329680 n * A373840 n

end

end A373838.P14031235122072087755

namespace A373838

/-- `A329680(n)*A373840(n)` -/
def P14031235122072087755.Spec : Prop :=
  ∀ n, P14031235122072087755.a n = A373838 n

end A373838

/-! ## A373838.P15626635347951888990

`and(A252310(n+1), A373840(n))`
-/

namespace A373838.P15626635347951888990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A252310 (n + 1)) (A373840 n)

end

end A373838.P15626635347951888990

namespace A373838

/-- `and(A252310(n+1), A373840(n))` -/
def P15626635347951888990.Spec : Prop :=
  ∀ n, P15626635347951888990.a n = A373838 n

end A373838

/-! ## A373838.P10312110906548787086

`and(A173031(n), A373840(n))`
-/

namespace A373838.P10312110906548787086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A173031 n) (A373840 n)

end

end A373838.P10312110906548787086

namespace A373838

/-- `and(A173031(n), A373840(n))` -/
def P10312110906548787086.Spec : Prop :=
  ∀ n, P10312110906548787086.a n = A373838 n

end A373838

/-! ## A373838.P17501204995854734029

`and(A252517(n+1), A373840(n))`
-/

namespace A373838.P17501204995854734029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A252517 (n + 1)) (A373840 n)

end

end A373838.P17501204995854734029

namespace A373838

/-- `and(A252517(n+1), A373840(n))` -/
def P17501204995854734029.Spec : Prop :=
  ∀ n, P17501204995854734029.a n = A373838 n

end A373838

/-! ## A373838.P2237676156032799565

`and(A251839(n+1), A373840(n))`
-/

namespace A373838.P2237676156032799565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A251839 (n + 1)) (A373840 n)

end

end A373838.P2237676156032799565

namespace A373838

/-- `and(A251839(n+1), A373840(n))` -/
def P2237676156032799565.Spec : Prop :=
  ∀ n, P2237676156032799565.a n = A373838 n

end A373838

/-! ## A373838.P14886396648161247529

`and(A335242(n), A373840(n))`
-/

namespace A373838.P14886396648161247529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A335242 n) (A373840 n)

end

end A373838.P14886396648161247529

namespace A373838

/-- `and(A335242(n), A373840(n))` -/
def P14886396648161247529.Spec : Prop :=
  ∀ n, P14886396648161247529.a n = A373838 n

end A373838

/-! ## A373838.P9321594487197912077

`and(A008998(n), A373840(n))`
-/

namespace A373838.P9321594487197912077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008998 n) (A373840 n)

end

end A373838.P9321594487197912077

namespace A373838

/-- `and(A008998(n), A373840(n))` -/
def P9321594487197912077.Spec : Prop :=
  ∀ n, P9321594487197912077.a n = A373838 n

end A373838

/-! ## A373838.P7498785924183034634

`and(A332647(n), A373840(n))`
-/

namespace A373838.P7498785924183034634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A332647 n) (A373840 n)

end

end A373838.P7498785924183034634

namespace A373838

/-- `and(A332647(n), A373840(n))` -/
def P7498785924183034634.Spec : Prop :=
  ∀ n, P7498785924183034634.a n = A373838 n

end A373838

/-! ## A373838.P7468611913680191963

`and(A004646(n), A373840(n))`
-/

namespace A373838.P7468611913680191963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004646 n) (A373840 n)

end

end A373838.P7468611913680191963

namespace A373838

/-- `and(A004646(n), A373840(n))` -/
def P7468611913680191963.Spec : Prop :=
  ∀ n, P7468611913680191963.a n = A373838 n

end A373838

/-! ## A373838.P8999523619095086506

`and(A247125(n), A373840(n))`
-/

namespace A373838.P8999523619095086506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A247125 n) (A373840 n)

end

end A373838.P8999523619095086506

namespace A373838

/-- `and(A247125(n), A373840(n))` -/
def P8999523619095086506.Spec : Prop :=
  ∀ n, P8999523619095086506.a n = A373838 n

end A373838

/-! ## A373838.P1430633687135432905

`and(A278330(n), A373840(n))`
-/

namespace A373838.P1430633687135432905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A278330 n) (A373840 n)

end

end A373838.P1430633687135432905

namespace A373838

/-- `and(A278330(n), A373840(n))` -/
def P1430633687135432905.Spec : Prop :=
  ∀ n, P1430633687135432905.a n = A373838 n

end A373838

/-! ## A373838.P15840291319015732991

`and(A176737(n), A373840(n))`
-/

namespace A373838.P15840291319015732991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A176737 n) (A373840 n)

end

end A373838.P15840291319015732991

namespace A373838

/-- `and(A176737(n), A373840(n))` -/
def P15840291319015732991.Spec : Prop :=
  ∀ n, P15840291319015732991.a n = A373838 n

end A373838

/-! ## A373838.P17370170443933938486

`and(A299447(n+1), A373840(n))`
-/

namespace A373838.P17370170443933938486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A299447 (n + 1)) (A373840 n)

end

end A373838.P17370170443933938486

namespace A373838

/-- `and(A299447(n+1), A373840(n))` -/
def P17370170443933938486.Spec : Prop :=
  ∀ n, P17370170443933938486.a n = A373838 n

end A373838

/-! ## A373838.P11576612436140783551

`and(A276486(n+1), A373840(n))`
-/

namespace A373838.P11576612436140783551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A276486 (n + 1)) (A373840 n)

end

end A373838.P11576612436140783551

namespace A373838

/-- `and(A276486(n+1), A373840(n))` -/
def P11576612436140783551.Spec : Prop :=
  ∀ n, P11576612436140783551.a n = A373838 n

end A373838

/-!
# A373839: Numbers k such that k and A276150(k) are both multiples of 3, where A276150 is the digit sum in the primorial base.

The programs for A373839, the canonical program `A373839.P11373235336172593456` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373839 has offset 1).

The definition of A373839 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373839.P11373235336172593456

`record[n*A373838(n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373839

/-- `record[n*A373838(n)]` -/
def P11373235336172593456.Spec : Prop :=
  ∀ n, P11373235336172593456.a n = A373839 (n + 1)

theorem P11373235336172593456.correct : P11373235336172593456.Spec := by
  intro n
  simp only [A373839, Nat.add_sub_cancel]

end A373839

/-! ## A373839.P15110978696973959204

`filter[3*n, A373838(#)]`
-/

namespace A373839.P15110978696973959204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373838 (f1 j) = 1) n)

end

end A373839.P15110978696973959204

namespace A373839

/-- `filter[3*n, A373838(#)]` -/
def P15110978696973959204.Spec : Prop :=
  ∀ n, (P15110978696973959204.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P6930909367573184807

`filter[3*n, A373840(#)]`
-/

namespace A373839.P6930909367573184807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j) = 1) n)

end

end A373839.P6930909367573184807

namespace A373839

/-- `filter[3*n, A373840(#)]` -/
def P6930909367573184807.Spec : Prop :=
  ∀ n, (P6930909367573184807.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P4159419138335906090

`eq[A293668(n), A373838(n)]`
-/

namespace A373839.P4159419138335906090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293668 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P4159419138335906090

namespace A373839

/-- `eq[A293668(n), A373838(n)]` -/
def P4159419138335906090.Spec : Prop :=
  ∀ n, (P4159419138335906090.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P10095393351107567974

`∩[A373841(n+1), A008585(n)]`
-/

namespace A373839.P10095393351107567974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373841 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373839.P10095393351107567974

namespace A373839

/-- `∩[A373841(n+1), A008585(n)]` -/
def P10095393351107567974.Spec : Prop :=
  ∀ n, (P10095393351107567974.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P7941937177567003217

`∩[A204502(n+1), A373841(n+1)]`
-/

namespace A373839.P7941937177567003217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204502 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373839.P7941937177567003217

namespace A373839

/-- `∩[A204502(n+1), A373841(n+1)]` -/
def P7941937177567003217.Spec : Prop :=
  ∀ n, (P7941937177567003217.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P15786637032312633267

`eq[A058281(n), A373838(n)]`
-/

namespace A373839.P15786637032312633267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P15786637032312633267

namespace A373839

/-- `eq[A058281(n), A373838(n)]` -/
def P15786637032312633267.Spec : Prop :=
  ∀ n, (P15786637032312633267.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P1223732647015248589

`eq[A031178(n), A373838(n)]`
-/

namespace A373839.P1223732647015248589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031178 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P1223732647015248589

namespace A373839

/-- `eq[A031178(n), A373838(n)]` -/
def P1223732647015248589.Spec : Prop :=
  ∀ n, (P1223732647015248589.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P18235618619346796005

`eq[A062557(n), A373838(n)]`
-/

namespace A373839.P18235618619346796005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062557 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P18235618619346796005

namespace A373839

/-- `eq[A062557(n), A373838(n)]` -/
def P18235618619346796005.Spec : Prop :=
  ∀ n, (P18235618619346796005.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P5764208228885620362

`eq[A078688(n), A373838(n)]`
-/

namespace A373839.P5764208228885620362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078688 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P5764208228885620362

namespace A373839

/-- `eq[A078688(n), A373838(n)]` -/
def P5764208228885620362.Spec : Prop :=
  ∀ n, (P5764208228885620362.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P4295006442855097860

`eq[A078689(n), A373838(n)]`
-/

namespace A373839.P4295006442855097860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078689 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P4295006442855097860

namespace A373839

/-- `eq[A078689(n), A373838(n)]` -/
def P4295006442855097860.Spec : Prop :=
  ∀ n, (P4295006442855097860.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P12556950465951071824

`eq[A085068(n), A373838(n)]`
-/

namespace A373839.P12556950465951071824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085068 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P12556950465951071824

namespace A373839

/-- `eq[A085068(n), A373838(n)]` -/
def P12556950465951071824.Spec : Prop :=
  ∀ n, (P12556950465951071824.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P12456398625823335404

`eq[A085068(n), A373840(n)]`
-/

namespace A373839.P12456398625823335404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085068 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P12456398625823335404

namespace A373839

/-- `eq[A085068(n), A373840(n)]` -/
def P12456398625823335404.Spec : Prop :=
  ∀ n, (P12456398625823335404.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P14486434803759293125

`eq[A138189(n), A373838(n)]`
-/

namespace A373839.P14486434803759293125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138189 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P14486434803759293125

namespace A373839

/-- `eq[A138189(n), A373838(n)]` -/
def P14486434803759293125.Spec : Prop :=
  ∀ n, (P14486434803759293125.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P7669116221368972456

`eq[A138189(n), A373840(n)]`
-/

namespace A373839.P7669116221368972456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138189 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P7669116221368972456

namespace A373839

/-- `eq[A138189(n), A373840(n)]` -/
def P7669116221368972456.Spec : Prop :=
  ∀ n, (P7669116221368972456.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P3336346458008007031

`eq[A267318(n), A373838(n)]`
-/

namespace A373839.P3336346458008007031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267318 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P3336346458008007031

namespace A373839

/-- `eq[A267318(n), A373838(n)]` -/
def P3336346458008007031.Spec : Prop :=
  ∀ n, (P3336346458008007031.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P109715676178790599

`eq[A329684(n), A373838(n)]`
-/

namespace A373839.P109715676178790599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P109715676178790599

namespace A373839

/-- `eq[A329684(n), A373838(n)]` -/
def P109715676178790599.Spec : Prop :=
  ∀ n, (P109715676178790599.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P3218656865167747629

`eq[A101685(n), A373838(n)]`
-/

namespace A373839.P3218656865167747629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101685 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P3218656865167747629

namespace A373839

/-- `eq[A101685(n), A373838(n)]` -/
def P3218656865167747629.Spec : Prop :=
  ∀ n, (P3218656865167747629.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P7116276828883477592

`eq[A101685(n), A373840(n)]`
-/

namespace A373839.P7116276828883477592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101685 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P7116276828883477592

namespace A373839

/-- `eq[A101685(n), A373840(n)]` -/
def P7116276828883477592.Spec : Prop :=
  ∀ n, (P7116276828883477592.a n : ℤ) = A373839 (n + 1)

end A373839

/-! ## A373839.P11097465877566450317

`eq[A319990(n+1), A373838(n)]`
-/

namespace A373839.P11097465877566450317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373838 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373839.P11097465877566450317

namespace A373839

/-- `eq[A319990(n+1), A373838(n)]` -/
def P11097465877566450317.Spec : Prop :=
  ∀ n, (P11097465877566450317.a n : ℤ) = A373839 (n + 1)

end A373839

/-!
# A373840: a(n) = 1 if A276150(n) is a multiple of 3, otherwise 0, where A276150 is the digit sum in the primorial base.

The programs for A373840, the canonical program `A373840.P5142814624606687256` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373840 has offset 0).

The definition of A373840 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276150, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373840.P5142814624606687256

`A079978(A276150(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373840

/-- `A079978(A276150(n))` -/
def P5142814624606687256.Spec : Prop :=
  ∀ n, P5142814624606687256.a n = A373840 n

theorem P5142814624606687256.correct : P5142814624606687256.Spec := by
  intro n
  simp only [A373840]

end A373840

/-! ## A373840.P16311317448028579605

`char[A373841(n+1)]`
-/

namespace A373840.P16311317448028579605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373840.P16311317448028579605

namespace A373840

/-- `char[A373841(n+1)]` -/
def P16311317448028579605.Spec : Prop :=
  ∀ n, (P16311317448028579605.a n : ℤ) = A373840 n

end A373840

/-! ## A373840.P3445301804851055222

`A079978(A049345(n))`
-/

namespace A373840.P3445301804851055222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A049345 n).toNat

end

end A373840.P3445301804851055222

namespace A373840

/-- `A079978(A049345(n))` -/
def P3445301804851055222.Spec : Prop :=
  ∀ n, P3445301804851055222.a n = A373840 n

end A373840

/-! ## A373840.P9438211521183193777

`A373975(A276086(n))`
-/

namespace A373840.P9438211521183193777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373975 (A276086 n).toNat

end

end A373840.P9438211521183193777

namespace A373840

/-- `A373975(A276086(n))` -/
def P9438211521183193777.Spec : Prop :=
  ∀ n, P9438211521183193777.a n = A373840 n

end A373840

/-! ## A373840.P11646098232020453043

`A088911(A072001(n+1))`
-/

namespace A373840.P11646098232020453043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088911 (A072001 (n + 1)).toNat

end

end A373840.P11646098232020453043

namespace A373840

/-- `A088911(A072001(n+1))` -/
def P11646098232020453043.Spec : Prop :=
  ∀ n, P11646098232020453043.a n = A373840 n

end A373840

/-!
# A373841: Numbers whose digital sum in the primorial base is a multiple of 3.

The programs for A373841, the canonical program `A373841.P7395299450031379173` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373841 has offset 1).

The definition of A373841 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373841.P7395299450031379173

`record[n*A373840(n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373841

/-- `record[n*A373840(n)]` -/
def P7395299450031379173.Spec : Prop :=
  ∀ n, P7395299450031379173.a n = A373841 (n + 1)

theorem P7395299450031379173.correct : P7395299450031379173.Spec := by
  intro n
  simp only [A373841, Nat.add_sub_cancel]

end A373841

/-! ## A373841.P4441202797549679018

`filter[A004442(n), A373840(#)]`
-/

namespace A373841.P4441202797549679018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P4441202797549679018

namespace A373841

/-- `filter[A004442(n), A373840(#)]` -/
def P4441202797549679018.Spec : Prop :=
  ∀ n, P4441202797549679018.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P14144931600116075442

`fp[∑[A373840(n)]]`
-/

namespace A373841.P14144931600116075442
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A373841.P14144931600116075442

namespace A373841

/-- `fp[∑[A373840(n)]]` -/
def P14144931600116075442.Spec : Prop :=
  ∀ n, (P14144931600116075442.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P17466872837170254976

`filter[A143579(n), A373840(#)]`
-/

namespace A373841.P17466872837170254976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P17466872837170254976

namespace A373841

/-- `filter[A143579(n), A373840(#)]` -/
def P17466872837170254976.Spec : Prop :=
  ∀ n, P17466872837170254976.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P3931718034697048597

`filter[A160017(n), A373840(#)]`
-/

namespace A373841.P3931718034697048597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P3931718034697048597

namespace A373841

/-- `filter[A160017(n), A373840(#)]` -/
def P3931718034697048597.Spec : Prop :=
  ∀ n, P3931718034697048597.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P16149733835220850876

`eq[A329684(n), A373840(n)]`
-/

namespace A373841.P16149733835220850876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373841.P16149733835220850876

namespace A373841

/-- `eq[A329684(n), A373840(n)]` -/
def P16149733835220850876.Spec : Prop :=
  ∀ n, (P16149733835220850876.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P10939604570135290325

`eq[A373565(n), A373840(n)]`
-/

namespace A373841.P10939604570135290325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373841.P10939604570135290325

namespace A373841

/-- `eq[A373565(n), A373840(n)]` -/
def P10939604570135290325.Spec : Prop :=
  ∀ n, (P10939604570135290325.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P11025433544916833630

`filter[A115659(n+1), A373840(#)]`
-/

namespace A373841.P11025433544916833630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115659 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P11025433544916833630

namespace A373841

/-- `filter[A115659(n+1), A373840(#)]` -/
def P11025433544916833630.Spec : Prop :=
  ∀ n, P11025433544916833630.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P11333208447558691523

`eq[A121273(n+1), A373840(n)]`
-/

namespace A373841.P11333208447558691523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373841.P11333208447558691523

namespace A373841

/-- `eq[A121273(n+1), A373840(n)]` -/
def P11333208447558691523.Spec : Prop :=
  ∀ n, (P11333208447558691523.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P6814749654024147330

`eq[A171624(n+1), A373840(n)]`
-/

namespace A373841.P6814749654024147330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373840 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A373841.P6814749654024147330

namespace A373841

/-- `eq[A171624(n+1), A373840(n)]` -/
def P6814749654024147330.Spec : Prop :=
  ∀ n, (P6814749654024147330.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P3639821556256149030

`filter[A305820(n), A373840(#)]`
-/

namespace A373841.P3639821556256149030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305820 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P3639821556256149030

namespace A373841

/-- `filter[A305820(n), A373840(#)]` -/
def P3639821556256149030.Spec : Prop :=
  ∀ n, P3639821556256149030.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P3809774662391199438

`filter[A092942(n), A373840(#)]`
-/

namespace A373841.P3809774662391199438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P3809774662391199438

namespace A373841

/-- `filter[A092942(n), A373840(#)]` -/
def P3809774662391199438.Spec : Prop :=
  ∀ n, P3809774662391199438.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P12159321214078910099

`filter[A179820(n), A373840(#)]`
-/

namespace A373841.P12159321214078910099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179820 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P12159321214078910099

namespace A373841

/-- `filter[A179820(n), A373840(#)]` -/
def P12159321214078910099.Spec : Prop :=
  ∀ n, P12159321214078910099.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P16115157560040825128

`filter[A057979(n), A373840(#)]`
-/

namespace A373841.P16115157560040825128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P16115157560040825128

namespace A373841

/-- `filter[A057979(n), A373840(#)]` -/
def P16115157560040825128.Spec : Prop :=
  ∀ n, P16115157560040825128.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P10949972865343134346

`filter[A106450(2*n), A373840(#)]`
-/

namespace A373841.P10949972865343134346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106450 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P10949972865343134346

namespace A373841

/-- `filter[A106450(2*n), A373840(#)]` -/
def P10949972865343134346.Spec : Prop :=
  ∀ n, P10949972865343134346.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P10968126952198269438

`filter[A174571(n), A373840(#)]`
-/

namespace A373841.P10968126952198269438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P10968126952198269438

namespace A373841

/-- `filter[A174571(n), A373840(#)]` -/
def P10968126952198269438.Spec : Prop :=
  ∀ n, P10968126952198269438.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P13986331364484456200

`filter[A006085(2*n), A373840(#)]`
-/

namespace A373841.P13986331364484456200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006085 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P13986331364484456200

namespace A373841

/-- `filter[A006085(2*n), A373840(#)]` -/
def P13986331364484456200.Spec : Prop :=
  ∀ n, P13986331364484456200.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P17108654673299812733

`lt[1, gcd(27, A049345(n))]`
-/

namespace A373841.P17108654673299812733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 27 (A049345 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373841.P17108654673299812733

namespace A373841

/-- `lt[1, gcd(27, A049345(n))]` -/
def P17108654673299812733.Spec : Prop :=
  ∀ n, (P17108654673299812733.a n : ℤ) = A373841 (n + 1)

end A373841

/-! ## A373841.P17480054981584101791

`filter[A238401(n+1), A373840(#)]`
-/

namespace A373841.P17480054981584101791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P17480054981584101791

namespace A373841

/-- `filter[A238401(n+1), A373840(#)]` -/
def P17480054981584101791.Spec : Prop :=
  ∀ n, P17480054981584101791.a n = A373841 (n + 1)

end A373841

/-! ## A373841.P1554256340600739899

`filter[A065682(n+1), A373840(#)]`
-/

namespace A373841.P1554256340600739899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065682 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373840 (f1 j).toNat = 1) n)

end

end A373841.P1554256340600739899

namespace A373841

/-- `filter[A065682(n+1), A373840(#)]` -/
def P1554256340600739899.Spec : Prop :=
  ∀ n, P1554256340600739899.a n = A373841 (n + 1)

end A373841

/-!
# A373842: a(n) = A003415(A276085(n)), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A373842, the canonical program `A373842.P10561834911187279729` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373842 has offset 1).

The definition of A373842 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373842.P10561834911187279729

`A003415(A276085(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373842

/-- `A003415(A276085(n+1))` -/
def P10561834911187279729.Spec : Prop :=
  ∀ n, P10561834911187279729.a n = A373842 (n + 1)

theorem P10561834911187279729.correct : P10561834911187279729.Spec := by
  intro n
  simp only [A373842, Nat.add_sub_cancel]

end A373842

/-! ## A373842.P9015669310819548245

`∑{d}[A276085(n+1), A300251(#)]`
-/

namespace A373842.P9015669310819548245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A373842.P9015669310819548245

namespace A373842

/-- `∑{d}[A276085(n+1), A300251(#)]` -/
def P9015669310819548245.Spec : Prop :=
  ∀ n, P9015669310819548245.a n = A373842 (n + 1)

end A373842

/-! ## A373842.P6279795944673682140

`∑{d}[A328769(n+1)/(n+1), A300251(#)]`
-/

namespace A373842.P6279795944673682140
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328769 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A300251 d

end

end A373842.P6279795944673682140

namespace A373842

/-- `∑{d}[A328769(n+1)/(n+1), A300251(#)]` -/
def P6279795944673682140.Spec : Prop :=
  ∀ n, P6279795944673682140.a n = A373842 (n + 1)

end A373842

/-!
# A373843: a(n) = gcd(n, A003415(A276085(n))), where A003415 is the arithmetic derivative and A276085 is the primorial base log-function.

The programs for A373843, the canonical program `A373843.P4252622682383088569` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373843 has offset 1).

The definition of A373843 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373842, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373843.P4252622682383088569

`gcd(n+1, A373842(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373843

/-- `gcd(n+1, A373842(n+1))` -/
def P4252622682383088569.Spec : Prop :=
  ∀ n, (P4252622682383088569.a n : ℤ) = A373843 (n + 1)

theorem P4252622682383088569.correct : P4252622682383088569.Spec := by
  intro n
  simp only [A373843, Nat.add_sub_cancel]

end A373843

/-! ## A373843.P16389222123719906826

`gcd(A000027(n+1), A004956(A121205(2*n+7)))`
-/

namespace A373843.P16389222123719906826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A004956 (A121205 (2 * n + 7)).toNat)

end

end A373843.P16389222123719906826

namespace A373843

/-- `gcd(A000027(n+1), A004956(A121205(2*n+7)))` -/
def P16389222123719906826.Spec : Prop :=
  ∀ n, (P16389222123719906826.a n : ℤ) = A373843 (n + 1)

end A373843

/-!
# A373844: Triangle read by rows: T(n,k) = A276086(1 + A002110(n) + A002110(k)), 1 <= k <= n, where A276086 is the primorial base exp-function.

The programs for A373844, the canonical program `A373844.P12610855575797094746` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373844 has offset 1).

The definition of A373844 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276086(1+A002110(row(n)+1)+A002110(col(n)+1))` (program `A373844.P12610855575797094746`, by `A373844.P12610855575797094746.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373844.P12358068986321381677

`2*A087112(C(row(n)+2, 2)+col(n)+2)`
-/

namespace A373844.P12358068986321381677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087112 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 2))

end

end A373844.P12358068986321381677

namespace A373844

/-- `2*A087112(C(row(n)+2, 2)+col(n)+2)` -/
def P12358068986321381677.Spec : Prop :=
  ∀ n, P12358068986321381677.a n = A373844 (n + 1)

end A373844

/-! ## A373844.P2020622994947997394

`A276086(1+A370121(C(row(n)+2, 2)+col(n)+1))`
-/

namespace A373844.P2020622994947997394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (1 + A370121 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 1))).toNat

end

end A373844.P2020622994947997394

namespace A373844

/-- `A276086(1+A370121(C(row(n)+2, 2)+col(n)+1))` -/
def P2020622994947997394.Spec : Prop :=
  ∀ n, P2020622994947997394.a n = A373844 (n + 1)

end A373844

/-! ## A373844.P12610855575797094746

`A276086(1+A002110(row(n)+1)+A002110(col(n)+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373844

/-- `A276086(1+A002110(row(n)+1)+A002110(col(n)+1))` -/
def P12610855575797094746.Spec : Prop :=
  ∀ n, P12610855575797094746.a n = A373844 (n + 1)

theorem P12610855575797094746.correct : P12610855575797094746.Spec := by
  intro n
  simp only [A373844, Nat.add_sub_cancel]

end A373844

/-! ## A373844.P17122979438263369272

`2*A087112(comp[∑[n]]+1)`
-/

namespace A373844.P17122979438263369272
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087112 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A373844.P17122979438263369272

namespace A373844

/-- `2*A087112(comp[∑[n]]+1)` -/
def P17122979438263369272.Spec : Prop :=
  ∀ n, P17122979438263369272.a n = A373844 (n + 1)

end A373844

/-! ## A373844.P6566266950594312272

`2*A003961(A087112(n+1))`
-/

namespace A373844.P6566266950594312272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003961 (A087112 (n + 1)).toNat

end

end A373844.P6566266950594312272

namespace A373844

/-- `2*A003961(A087112(n+1))` -/
def P6566266950594312272.Spec : Prop :=
  ∀ n, P6566266950594312272.a n = A373844 (n + 1)

end A373844

/-! ## A373844.P8887740185455131552

`2*A005940(A084468(n+1))`
-/

namespace A373844.P8887740185455131552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005940 (A084468 (n + 1)).toNat

end

end A373844.P8887740185455131552

namespace A373844

/-- `2*A005940(A084468(n+1))` -/
def P8887740185455131552.Spec : Prop :=
  ∀ n, P8887740185455131552.a n = A373844 (n + 1)

end A373844

/-! ## A373844.P13144889392066782275

`A005940(2*A084468(n+1))`
-/

namespace A373844.P13144889392066782275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (2 * A084468 (n + 1)).toNat

end

end A373844.P13144889392066782275

namespace A373844

/-- `A005940(2*A084468(n+1))` -/
def P13144889392066782275.Spec : Prop :=
  ∀ n, P13144889392066782275.a n = A373844 (n + 1)

end A373844

/-!
# A373845: Triangle read by rows: T(n,k) = arithmetic derivative of (1 + A002110(n) + A002110(k)), 1 <= k <= n, where A002110(n) is the n-th primorial number.

The programs for A373845, the canonical program `A373845.P12208924988060939389` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373845 has offset 1).

The definition of A373845 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373845.P12208924988060939389

`A003415(1+A370121(C(row(n)+2, 2)+col(n)+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373845

/-- `A003415(1+A370121(C(row(n)+2, 2)+col(n)+1))` -/
def P12208924988060939389.Spec : Prop :=
  ∀ n, P12208924988060939389.a n = A373845 (n + 1)

theorem P12208924988060939389.correct : P12208924988060939389.Spec := by
  intro n
  simp only [A373845, Nat.add_sub_cancel]

end A373845

/-! ## A373845.P3890571793719280073

`A003415(A370134(n+1)+1)`
-/

namespace A373845.P3890571793719280073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A370134 (n + 1) + 1).toNat

end

end A373845.P3890571793719280073

namespace A373845

/-- `A003415(A370134(n+1)+1)` -/
def P3890571793719280073.Spec : Prop :=
  ∀ n, P3890571793719280073.a n = A373845 (n + 1)

end A373845

/-!
# A373846: Numbers k for which A276085(k) is a prime, where A276085 is the primorial base log-function.

The programs for A373846, there is no canonical definition to state claims against.
-/

/-! ## A373846.P3582709392499156295

`eq[1, A373842(n+1)]+1`
-/

namespace A373846.P3582709392499156295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373842 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373846.P3582709392499156295

/-! ## A373846.P1205626553262081278

`filter[A158416(n), A373842(#)]`
-/

namespace A373846.P1205626553262081278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373842 (f1 j).toNat = 1) n)

end

end A373846.P1205626553262081278

/-! ## A373846.P5224888571368489702

`filter[A401068(n+1), A373842(#)]`
-/

namespace A373846.P5224888571368489702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373842 (f1 j).toNat = 1) n)

end

end A373846.P5224888571368489702

/-! ## A373846.P2132496237041474050

`filter[A092942(n+2), A373842(#)]`
-/

namespace A373846.P2132496237041474050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373842 (f1 j).toNat = 1) n)

end

end A373846.P2132496237041474050

/-! ## A373846.P3121651839097333860

`eq[1, A373842(A257174(n))]`
-/

namespace A373846.P3121651839097333860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373842 (A257174 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A373846.P3121651839097333860

/-!
# A373847: Numbers k for which A373842(k) <= k, where A373842 is the arithmetic derivative of the primorial base log-function.

The programs for A373847, there is no canonical definition to state claims against.
-/

/-! ## A373847.P8334605597005822115

`lt[A373842(n+1), n+2]+1`
-/

namespace A373847.P8334605597005822115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373842 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A373847.P8334605597005822115

/-!
# A373849: Difference between the primorial base exp-function and the arithmetic derivative.

The programs for A373849, the canonical program `A373849.P17528066615720663613` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373849 has offset 0).

The definition of A373849 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373849.P17528066615720663613

`A276086(n)-A003415(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373849

/-- `A276086(n)-A003415(n)` -/
def P17528066615720663613.Spec : Prop :=
  ∀ n, P17528066615720663613.a n = A373849 n

theorem P17528066615720663613.correct : P17528066615720663613.Spec := by
  intro n
  simp only [A373849]

end A373849

/-! ## A373849.P16869669538334918574

`A351225(n)-A168036(n)`
-/

namespace A373849.P16869669538334918574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n - A168036 n

end

end A373849.P16869669538334918574

namespace A373849

/-- `A351225(n)-A168036(n)` -/
def P16869669538334918574.Spec : Prop :=
  ∀ n, P16869669538334918574.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P16869669538334918574.correct : P16869669538334918574.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P16869669538334918574.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A168036, A168036.P2098310487666722677.a, A276086, A276086.P2628529171982043184.a, A351225, A351225.P10708990294611385540.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P17098017562184431934

`A351225(n)+n-A003415(n)`
-/

namespace A373849.P17098017562184431934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n + ((n : ℤ) - A003415 n)

end

end A373849.P17098017562184431934

namespace A373849

/-- `A351225(n)+n-A003415(n)` -/
def P17098017562184431934.Spec : Prop :=
  ∀ n, P17098017562184431934.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P17098017562184431934.correct : P17098017562184431934.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P17098017562184431934.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A351225, A351225.P10708990294611385540.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P6253027331853779724

`A276086(n)+n-A129283(n)`
-/

namespace A373849.P6253027331853779724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n + ((n : ℤ) - A129283 n)

end

end A373849.P6253027331853779724

namespace A373849

/-- `A276086(n)+n-A129283(n)` -/
def P6253027331853779724.Spec : Prop :=
  ∀ n, P6253027331853779724.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P6253027331853779724.correct : P6253027331853779724.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P6253027331853779724.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P4398100619554514364

`A276086(n)-(n+A168036(n))`
-/

namespace A373849.P4398100619554514364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - ((n : ℤ) + A168036 n)

end

end A373849.P4398100619554514364

namespace A373849

/-- `A276086(n)-(n+A168036(n))` -/
def P4398100619554514364.Spec : Prop :=
  ∀ n, P4398100619554514364.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P4398100619554514364.correct : P4398100619554514364.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P4398100619554514364.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A168036, A168036.P2098310487666722677.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P2660011120391505151

`A327860(n)-(A342016(n)+A003415(n))`
-/

namespace A373849.P2660011120391505151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - (A342016 n + A003415 n)

end

end A373849.P2660011120391505151

namespace A373849

/-- `A327860(n)-(A342016(n)+A003415(n))` -/
def P2660011120391505151.Spec : Prop :=
  ∀ n, P2660011120391505151.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P2660011120391505151.correct : P2660011120391505151.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P2660011120391505151.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A276086, A276086.P2628529171982043184.a, A327860, A327860.P17353592019895401045.a, A342016, A342016.P8270086867659533894.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P6129919128799644286

`A348949(n)-(A348950(n)+A003415(n))`
-/

namespace A373849.P6129919128799644286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - (A348950 n + A003415 n)

end

end A373849.P6129919128799644286

namespace A373849

/-- `A348949(n)-(A348950(n)+A003415(n))` -/
def P6129919128799644286.Spec : Prop :=
  ∀ n, P6129919128799644286.a n = A373849 n

end A373849

/-! ## A373849.P2753279388117903252

`A276086(n)-(A368921(n)+A068346(n))`
-/

namespace A373849.P2753279388117903252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - (A368921 n + A068346 n)

end

end A373849.P2753279388117903252

namespace A373849

/-- `A276086(n)-(A368921(n)+A068346(n))` -/
def P2753279388117903252.Spec : Prop :=
  ∀ n, P2753279388117903252.a n = A373849 n

/-- Found by the tactic `unfold_references`. -/
theorem P2753279388117903252.correct : P2753279388117903252.Spec := by
  sequence_tactic Tactics.unfold_references [A373849] [A373849.P2753279388117903252.a, A373849.P17528066615720663613.a] [A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068346, A068346.P16736836852944168196.a, A276086, A276086.P2628529171982043184.a, A368921, A368921.P16218200472489161701.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A349394, A349394.P210516795435731064.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := ["zpow", "choose"]}

end A373849

/-! ## A373849.P741111075261482700

`A328571(n)*A328572(n)-A003415(n)`
-/

namespace A373849.P741111075261482700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 n * A328572 n - A003415 n

end

end A373849.P741111075261482700

namespace A373849

/-- `A328571(n)*A328572(n)-A003415(n)` -/
def P741111075261482700.Spec : Prop :=
  ∀ n, P741111075261482700.a n = A373849 n

end A373849

/-! ## A373849.P6236503468798934933

`A324198(n)*A351251(n)-A003415(n)`
-/

namespace A373849.P6236503468798934933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 n * A351251 n - A003415 n

end

end A373849.P6236503468798934933

namespace A373849

/-- `A324198(n)*A351251(n)-A003415(n)` -/
def P6236503468798934933.Spec : Prop :=
  ∀ n, P6236503468798934933.a n = A373849 n

end A373849

/-! ## A373849.P16514169703210215643

`A327858(n)*A351231(n)-A003415(n)`
-/

namespace A373849.P16514169703210215643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327858 n * A351231 n - A003415 n

end

end A373849.P16514169703210215643

namespace A373849

/-- `A327858(n)*A351231(n)-A003415(n)` -/
def P16514169703210215643.Spec : Prop :=
  ∀ n, P16514169703210215643.a n = A373849 n

end A373849

/-! ## A373849.P2042035501177164017

`A276086(n)-A327858(n)*A351230(n)`
-/

namespace A373849.P2042035501177164017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - A327858 n * A351230 n

end

end A373849.P2042035501177164017

namespace A373849

/-- `A276086(n)-A327858(n)*A351230(n)` -/
def P2042035501177164017.Spec : Prop :=
  ∀ n, P2042035501177164017.a n = A373849 n

end A373849

/-! ## A373849.P3486236535788772676

`(A351231(n)-A351230(n))*A327858(n)`
-/

namespace A373849.P3486236535788772676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351231 n - A351230 n) * A327858 n

end

end A373849.P3486236535788772676

namespace A373849

/-- `(A351231(n)-A351230(n))*A327858(n)` -/
def P3486236535788772676.Spec : Prop :=
  ∀ n, P3486236535788772676.a n = A373849 n

end A373849

/-! ## A373849.P16311115377328976185

`A276086(n)-A358669(n)/A276086(n)`
-/

namespace A373849.P16311115377328976185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) - (A358669 n : ℚ) / (A276086 n : ℚ)

end

end A373849.P16311115377328976185

namespace A373849

/-- `A276086(n)-A358669(n)/A276086(n)` -/
def P16311115377328976185.Spec : Prop :=
  ∀ n, P16311115377328976185.a n = (A373849 n : ℚ)

end A373849

/-! ## A373849.P15246351165141938031

`A276086(n)-A359423(n)/A351231(n)`
-/

namespace A373849.P15246351165141938031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) - (A359423 n : ℚ) / (A351231 n : ℚ)

end

end A373849.P15246351165141938031

namespace A373849

/-- `A276086(n)-A359423(n)/A351231(n)` -/
def P15246351165141938031.Spec : Prop :=
  ∀ n, P15246351165141938031.a n = (A373849 n : ℚ)

end A373849

/-! ## A373849.P9093161022835366010

`A346101(A289234(n))-A003415(n)`
-/

namespace A373849.P9093161022835366010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 (A289234 n).toNat - A003415 n

end

end A373849.P9093161022835366010

namespace A373849

/-- `A346101(A289234(n))-A003415(n)` -/
def P9093161022835366010.Spec : Prop :=
  ∀ n, P9093161022835366010.a n = A373849 n

end A373849

/-! ## A373849.P13835331912360449357

`A328624(A328626(n))-A003415(n)`
-/

namespace A373849.P13835331912360449357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328624 (A328626 n).toNat - A003415 n

end

end A373849.P13835331912360449357

namespace A373849

/-- `A328624(A328626(n))-A003415(n)` -/
def P13835331912360449357.Spec : Prop :=
  ∀ n, P13835331912360449357.a n = A373849 n

end A373849

/-! ## A373849.P10693317625578665855

`A328627(A328625(n))-A003415(n)`
-/

namespace A373849.P10693317625578665855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328627 (A328625 n).toNat - A003415 n

end

end A373849.P10693317625578665855

namespace A373849

/-- `A328627(A328625(n))-A003415(n)` -/
def P10693317625578665855.Spec : Prop :=
  ∀ n, P10693317625578665855.a n = A373849 n

end A373849

/-!
# A373850: a(n) = A276085(n) mod bigomega(n), where bigomega (A001222) and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373850, the canonical program `A373850.P7662047302507533988` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373850 has offset 2).

The definition of A373850 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373850.P7662047302507533988

`A276085(n+2)%A001222(n+2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373850

/-- `A276085(n+2)%A001222(n+2)` -/
def P7662047302507533988.Spec : Prop :=
  ∀ n, P7662047302507533988.a n = A373850 (n + 2)

theorem P7662047302507533988.correct : P7662047302507533988.Spec := by
  intro n
  simp only [A373850, Nat.add_sub_cancel]

end A373850

/-! ## A373850.P295010899371943483

`A345554(A222986(n+2))%A038548(3*n+2)`
-/

namespace A373850.P295010899371943483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345554 (A222986 (n + 2)).toNat) (A038548 (3 * n + 2))

end

end A373850.P295010899371943483

namespace A373850

/-- `A345554(A222986(n+2))%A038548(3*n+2)` -/
def P295010899371943483.Spec : Prop :=
  ∀ n, P295010899371943483.a n = A373850 (n + 2)

end A373850

/-! ## A373850.P6570104260844067428

`A287150(A395300(n+2))`
-/

namespace A373850.P6570104260844067428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287150 (A395300 (n + 2)).toNat

end

end A373850.P6570104260844067428

namespace A373850

/-- `A287150(A395300(n+2))` -/
def P6570104260844067428.Spec : Prop :=
  ∀ n, P6570104260844067428.a n = A373850 (n + 2)

end A373850

/-! ## A373850.P6118391259403659200

`A031666(n+1)%A073408(n+2)`
-/

namespace A373850.P6118391259403659200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031666 (n + 1)) (A073408 (n + 2))

end

end A373850.P6118391259403659200

namespace A373850

/-- `A031666(n+1)%A073408(n+2)` -/
def P6118391259403659200.Spec : Prop :=
  ∀ n, P6118391259403659200.a n = A373850 (n + 2)

end A373850

/-! ## A373850.P2201222265412684288

`A319227(A325828(n+1))`
-/

namespace A373850.P2201222265412684288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319227 (A325828 (n + 1)).toNat

end

end A373850.P2201222265412684288

namespace A373850

/-- `A319227(A325828(n+1))` -/
def P2201222265412684288.Spec : Prop :=
  ∀ n, P2201222265412684288.a n = A373850 (n + 2)

end A373850

/-!
# A373851: a(n) = 1 if A276085(n) is a multiple of bigomega(n), otherwise 0, where bigomega (A001222) and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373851, the canonical program `A373851.P6816487822836138479` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373851 has offset 1).

The definition of A373851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373851.P16517684624787428133

`Δ[fp[A373852(n+1)]]`
-/

namespace A373851.P16517684624787428133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373852 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373851.P16517684624787428133

namespace A373851

/-- `Δ[fp[A373852(n+1)]]` -/
def P16517684624787428133.Spec : Prop :=
  ∀ n, P16517684624787428133.a n = A373851 (n + 1)

end A373851

/-! ## A373851.P11608107918809886288

`char[A373852(1+n)-1]`
-/

namespace A373851.P11608107918809886288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373852 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373851.P11608107918809886288

namespace A373851

/-- `char[A373852(1+n)-1]` -/
def P11608107918809886288.Spec : Prop :=
  ∀ n, (P11608107918809886288.a n : ℤ) = A373851 (n + 1)

end A373851

/-! ## A373851.P6816487822836138479

`C(A373835(n+1), ∑{e}[n+1, #])`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373851

/-- `C(A373835(n+1), ∑{e}[n+1, #])` -/
def P6816487822836138479.Spec : Prop :=
  ∀ n, (P6816487822836138479.a n : ℤ) = A373851 (n + 1)

theorem P6816487822836138479.correct : P6816487822836138479.Spec := by
  intro n
  simp only [A373851, Nat.add_sub_cancel]

end A373851

/-! ## A373851.P12335156182564860843

`C(A373835(n+1), A001222(n+1))`
-/

namespace A373851.P12335156182564860843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A373835 (n + 1)).toNat (A001222 (n + 1)).toNat

end

end A373851.P12335156182564860843

namespace A373851

/-- `C(A373835(n+1), A001222(n+1))` -/
def P12335156182564860843.Spec : Prop :=
  ∀ n, (P12335156182564860843.a n : ℤ) = A373851 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12335156182564860843.correct : P12335156182564860843.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373851] [A373851.P12335156182564860843.a, A373851.P6816487822836138479.f1, A373851.P6816487822836138479.a] []

end A373851

/-! ## A373851.P10125661072078995124

`C(A373835(n+1), A073093(n+1)-1)`
-/

namespace A373851.P10125661072078995124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A373835 (n + 1)).toNat (A073093 (n + 1) - 1).toNat

end

end A373851.P10125661072078995124

namespace A373851

/-- `C(A373835(n+1), A073093(n+1)-1)` -/
def P10125661072078995124.Spec : Prop :=
  ∀ n, (P10125661072078995124.a n : ℤ) = A373851 (n + 1)

end A373851

/-! ## A373851.P5564804243933450374

`C(A373835(n+1), val(A124508(n+1), 2))`
-/

namespace A373851.P5564804243933450374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A373835 (n + 1)).toNat (SequenceMachineLib.valuation (A124508 (n + 1)).toNat 2)

end

end A373851.P5564804243933450374

namespace A373851

/-- `C(A373835(n+1), val(A124508(n+1), 2))` -/
def P5564804243933450374.Spec : Prop :=
  ∀ n, (P5564804243933450374.a n : ℤ) = A373851 (n + 1)

end A373851

/-! ## A373851.P8395239108242238085

`C(A373835(n+1), val(A165839(n+1), 2))`
-/

namespace A373851.P8395239108242238085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A373835 (n + 1)).toNat (SequenceMachineLib.valuation (A165839 (n + 1)).toNat 2)

end

end A373851.P8395239108242238085

namespace A373851

/-- `C(A373835(n+1), val(A165839(n+1), 2))` -/
def P8395239108242238085.Spec : Prop :=
  ∀ n, (P8395239108242238085.a n : ℤ) = A373851 (n + 1)

end A373851

/-! ## A373851.P13473878821000268128

`A000007(A001222(n+1)-A373835(n+1))`
-/

namespace A373851.P13473878821000268128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A001222 (n + 1) - A373835 (n + 1)).toNat

end

end A373851.P13473878821000268128

namespace A373851

/-- `A000007(A001222(n+1)-A373835(n+1))` -/
def P13473878821000268128.Spec : Prop :=
  ∀ n, P13473878821000268128.a n = A373851 (n + 1)

end A373851

/-! ## A373851.P15146678059652046085

`A266070(A035321(n+1)²)`
-/

namespace A373851.P15146678059652046085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266070 (A035321 (n + 1) ^ 2).toNat

end

end A373851.P15146678059652046085

namespace A373851

/-- `A266070(A035321(n+1)²)` -/
def P15146678059652046085.Spec : Prop :=
  ∀ n, P15146678059652046085.a n = A373851 (n + 1)

end A373851

/-! ## A373851.P16854750579318279300

`A135528(A178637(n+1)²)`
-/

namespace A373851.P16854750579318279300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (A178637 (n + 1) ^ 2).toNat

end

end A373851.P16854750579318279300

namespace A373851

/-- `A135528(A178637(n+1)²)` -/
def P16854750579318279300.Spec : Prop :=
  ∀ n, P16854750579318279300.a n = A373851 (n + 1)

end A373851

/-!
# A373852: Numbers k such that A276085(k) is a multiple of bigomega(k), where bigomega (A001222) and A276085 are fully additive with a(p) = 1 and a(p) = p#/p respectively.

The programs for A373852, the canonical program `A373852.P1180649417601384956` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373852 has offset 1).

The definition of A373852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373852.P1180649417601384956

`eq[1, A373851(1+n)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373852

/-- `eq[1, A373851(1+n)]+1` -/
def P1180649417601384956.Spec : Prop :=
  ∀ n, (P1180649417601384956.a n : ℤ) = A373852 (n + 1)

theorem P1180649417601384956.correct : P1180649417601384956.Spec := by
  intro n
  simp only [A373852, Nat.add_sub_cancel]

end A373852

/-! ## A373852.P1359307556257905831

`record[(n+1)*A373851(n+1)]`
-/

namespace A373852.P1359307556257905831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A373851 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373852.P1359307556257905831

namespace A373852

/-- `record[(n+1)*A373851(n+1)]` -/
def P1359307556257905831.Spec : Prop :=
  ∀ n, P1359307556257905831.a n = A373852 (n + 1)

end A373852

/-! ## A373852.P16878472931922347070

`eq[A001222(n+1), A373835(n+1)]+1`
-/

namespace A373852.P16878472931922347070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373835 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373852.P16878472931922347070

namespace A373852

/-- `eq[A001222(n+1), A373835(n+1)]+1` -/
def P16878472931922347070.Spec : Prop :=
  ∀ n, (P16878472931922347070.a n : ℤ) = A373852 (n + 1)

end A373852

/-! ## A373852.P6004889204820024351

`filter[A132999(n+1), A373851(#)]`
-/

namespace A373852.P6004889204820024351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373851 (f1 j).toNat = 1) n)

end

end A373852.P6004889204820024351

namespace A373852

/-- `filter[A132999(n+1), A373851(#)]` -/
def P6004889204820024351.Spec : Prop :=
  ∀ n, P6004889204820024351.a n = A373852 (n + 1)

end A373852

/-! ## A373852.P9043216362965932930

`filter[A038459(n+1), A373851(#)]`
-/

namespace A373852.P9043216362965932930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373851 (f1 j).toNat = 1) n)

end

end A373852.P9043216362965932930

namespace A373852

/-- `filter[A038459(n+1), A373851(#)]` -/
def P9043216362965932930.Spec : Prop :=
  ∀ n, P9043216362965932930.a n = A373852 (n + 1)

end A373852

/-! ## A373852.P17556520762718995800

`filter[A085736(n+1), A373851(#)]`
-/

namespace A373852.P17556520762718995800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373851 (f1 j).toNat = 1) n)

end

end A373852.P17556520762718995800

namespace A373852

/-- `filter[A085736(n+1), A373851(#)]` -/
def P17556520762718995800.Spec : Prop :=
  ∀ n, P17556520762718995800.a n = A373852 (n + 1)

end A373852

/-!
# A373853: Row sums of A373557.

The programs for A373853, there is no canonical definition to state claims against.
-/

/-! ## A373853.P8827265060577312289

`A373346(n+1)+A007895(n+1)`
-/

namespace A373853.P8827265060577312289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373346 (n + 1) + A007895 (n + 1)

end

end A373853.P8827265060577312289

/-! ## A373853.P2389255379938454315

`A373346(A022342(n+2))`
-/

namespace A373853.P2389255379938454315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373346 (A022342 (n + 2)).toNat

end

end A373853.P2389255379938454315

/-! ## A373853.P16054021892753713580

`A373346(n+1)+A000120(A003714(n+1))`
-/

namespace A373853.P16054021892753713580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373346 (n + 1) + A000120 (A003714 (n + 1)).toNat

end

end A373853.P16054021892753713580

/-! ## A373853.P8981370657190520237

`A373346(n+1)+A000120(A371176(n+1))`
-/

namespace A373853.P8981370657190520237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373346 (n + 1) + A000120 (A371176 (n + 1)).toNat

end

end A373853.P8981370657190520237

/-! ## A373853.P14082280315520470804

`A029931(2*A371176(n+1))`
-/

namespace A373853.P14082280315520470804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (2 * A371176 (n + 1)).toNat

end

end A373853.P14082280315520470804

/-! ## A373853.P2743080631330373790

`A073642(4*A371176(n+1))`
-/

namespace A373853.P2743080631330373790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (4 * A371176 (n + 1)).toNat

end

end A373853.P2743080631330373790

/-!
# A373854: Row sums of A373556.

The programs for A373854, there is no canonical definition to state claims against.
-/

/-! ## A373854.P15526539297050359895

`A373346(A003622(1+n))`
-/

namespace A373854.P15526539297050359895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373346 (A003622 (1 + n)).toNat

end

end A373854.P15526539297050359895

/-! ## A373854.P16919568816681473090

`A029931(A389923(n+1))`
-/

namespace A373854.P16919568816681473090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A389923 (n + 1)).toNat

end

end A373854.P16919568816681473090

/-!
# A373855: a(n) = Sum_{k=1..n} k! * k^(n-1) * |Stirling1(n,k)|.

The programs for A373855, there is no canonical definition to state claims against.
-/

/-! ## A373855.P14239705864760108484

`A377414(A010790(n)-A363546(n))`
-/

namespace A373855.P14239705864760108484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377414 (A010790 n - A363546 n).toNat

end

end A373855.P14239705864760108484

/-!
# A373864: Reduced Collatz function R applied to the numbers 6n+5: a(n) = R(6n+5), where R(k) = (3k+1)/2^r, with r as large as possible.

The programs for A373864, the canonical program `A373864.P16710253182946225644` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373864 has offset 0).

The definition of A373864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373864.P16710253182946225644

`A000265(A017257(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373864

/-- `A000265(A017257(n))` -/
def P16710253182946225644.Spec : Prop :=
  ∀ n, P16710253182946225644.a n = A373864 n

theorem P16710253182946225644.correct : P16710253182946225644.Spec := by
  intro n
  simp only [A373864]

end A373864

/-! ## A373864.P17991980248947324733

`A171435(A239129(n+1)-1)`
-/

namespace A373864.P17991980248947324733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A239129 (n + 1) - 1).toNat

end

end A373864.P17991980248947324733

namespace A373864

/-- `A171435(A239129(n+1)-1)` -/
def P17991980248947324733.Spec : Prop :=
  ∀ n, P17991980248947324733.a n = A373864 n

end A373864

/-! ## A373864.P10740976390405260657

`A093411(A017233(n)+2)`
-/

namespace A373864.P10740976390405260657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093411 (A017233 n + 2).toNat

end

end A373864.P10740976390405260657

namespace A373864

/-- `A093411(A017233(n)+2)` -/
def P10740976390405260657.Spec : Prop :=
  ∀ n, P10740976390405260657.a n = A373864 n

end A373864

/-! ## A373864.P7917006490557433900

`A075677(3*(n+1))`
-/

namespace A373864.P7917006490557433900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075677 (3 * (n + 1))

end

end A373864.P7917006490557433900

namespace A373864

/-- `A075677(3*(n+1))` -/
def P7917006490557433900.Spec : Prop :=
  ∀ n, P7917006490557433900.a n = A373864 n

end A373864

/-! ## A373864.P12479388708761092415

`A102421(3+4*n)`
-/

namespace A373864.P12479388708761092415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102421 (3 + 4 * n)

end

end A373864.P12479388708761092415

namespace A373864

/-- `A102421(3+4*n)` -/
def P12479388708761092415.Spec : Prop :=
  ∀ n, P12479388708761092415.a n = A373864 n

end A373864

/-! ## A373864.P12095231011710060056

`A067745(6*(n+1))`
-/

namespace A373864.P12095231011710060056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067745 (6 * (n + 1))

end

end A373864.P12095231011710060056

namespace A373864

/-- `A067745(6*(n+1))` -/
def P12095231011710060056.Spec : Prop :=
  ∀ n, P12095231011710060056.a n = A373864 n

end A373864

/-! ## A373864.P11882718831535767636

`A139391(5+6*n)`
-/

namespace A373864.P11882718831535767636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (5 + 6 * n)

end

end A373864.P11882718831535767636

namespace A373864

/-- `A139391(5+6*n)` -/
def P11882718831535767636.Spec : Prop :=
  ∀ n, P11882718831535767636.a n = A373864 n

end A373864

/-! ## A373864.P1252494145454302640

`A337349(A004771(n))`
-/

namespace A373864.P1252494145454302640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337349 (A004771 n).toNat

end

end A373864.P1252494145454302640

namespace A373864

/-- `A337349(A004771(n))` -/
def P1252494145454302640.Spec : Prop :=
  ∀ n, P1252494145454302640.a n = A373864 n

end A373864

/-! ## A373864.P5017061074562308123

`A004396(A016777(A173732(A173732(2*n+1))))`
-/

namespace A373864.P5017061074562308123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A016777 (A173732 (A173732 (2 * n + 1)).toNat).toNat).toNat

end

end A373864.P5017061074562308123

namespace A373864

/-- `A004396(A016777(A173732(A173732(2*n+1))))` -/
def P5017061074562308123.Spec : Prop :=
  ∀ n, P5017061074562308123.a n = A373864 n

end A373864

/-! ## A373864.P13108995239261851075

`A028234(A350522(n))`
-/

namespace A373864.P13108995239261851075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A350522 n).toNat

end

end A373864.P13108995239261851075

namespace A373864

/-- `A028234(A350522(n))` -/
def P13108995239261851075.Spec : Prop :=
  ∀ n, P13108995239261851075.a n = A373864 n

end A373864

/-! ## A373864.P9596679656606815415

`A351565(A209876(n+1))`
-/

namespace A373864.P9596679656606815415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351565 (A209876 (n + 1)).toNat

end

end A373864.P9596679656606815415

namespace A373864

/-- `A351565(A209876(n+1))` -/
def P9596679656606815415.Spec : Prop :=
  ∀ n, P9596679656606815415.a n = A373864 n

end A373864

/-! ## A373864.P2259214780680257821

`A363270(A102603(n))`
-/

namespace A373864.P2259214780680257821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363270 (A102603 n).toNat

end

end A373864.P2259214780680257821

namespace A373864

/-- `A363270(A102603(n))` -/
def P2259214780680257821.Spec : Prop :=
  ∀ n, P2259214780680257821.a n = A373864 n

end A373864

/-! ## A373864.P7421506558483921708

`A380088(A008590(A008590(n+1)+n))`
-/

namespace A373864.P7421506558483921708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380088 (A008590 (A008590 (n + 1) + (n : ℤ)).toNat).toNat

end

end A373864.P7421506558483921708

namespace A373864

/-- `A380088(A008590(A008590(n+1)+n))` -/
def P7421506558483921708.Spec : Prop :=
  ∀ n, P7421506558483921708.a n = A373864 n

end A373864

/-! ## A373864.P13274251687175008639

`A127197(A031375(n+1))`
-/

namespace A373864.P13274251687175008639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127197 (A031375 (n + 1)).toNat

end

end A373864.P13274251687175008639

namespace A373864

/-- `A127197(A031375(n+1))` -/
def P13274251687175008639.Spec : Prop :=
  ∀ n, P13274251687175008639.a n = A373864 n

end A373864

/-!
# A373865: Sum over all compositions of 2n into n parts of the least common multiple of the parts.

The programs for A373865, there is no canonical definition to state claims against.
-/

/-! ## A373865.P14479793983189086482

`A181851(A004277(n²))`
-/

namespace A373865.P14479793983189086482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181851 (A004277 (n ^ 2)).toNat

end

end A373865.P14479793983189086482

/-!
# A373867: Perfect powers of the form x^y + y^x, where x > 1 and y > 1.

The programs for A373867, there is no canonical definition to state claims against.
-/

/-! ## A373867.P2822843866762248491

`∩[A076980(n+1), A326037(n+1)]`
-/

namespace A373867.P2822843866762248491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373867.P2822843866762248491

/-!
# A373868: Integers that are not perfect fifth powers.

The programs for A373868, the canonical program `A373868.P14192389812358382433` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373868 has offset 1).

The definition of A373868 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373868.P14192389812358382433

`comp[n^5]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373868

/-- `comp[n^5]` -/
def P14192389812358382433.Spec : Prop :=
  ∀ n, (P14192389812358382433.a n : ℤ) = A373868 (n + 1)

theorem P14192389812358382433.correct : P14192389812358382433.Spec := by
  intro n
  simp only [A373868, Nat.add_sub_cancel]

end A373868

/-! ## A373868.P9031816308288236998

`fp[n-root(n, 5)]`
-/

namespace A373868.P9031816308288236998
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - (n : ℝ) ^ (1 / (5 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A373868.P9031816308288236998

namespace A373868

/-- `fp[n-root(n, 5)]` -/
def P9031816308288236998.Spec : Prop :=
  ∀ n, (P9031816308288236998.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P5682513220361874479

`and(comp[n*n²²], -1)`
-/

namespace A373868.P5682513220361874479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) (-1)

end

end A373868.P5682513220361874479

namespace A373868

/-- `and(comp[n*n²²], -1)` -/
def P5682513220361874479.Spec : Prop :=
  ∀ n, P5682513220361874479.a n = A373868 (n + 1)

end A373868

/-! ## A373868.P16466708865490577125

`comp[n*n²²]%(n+9)`
-/

namespace A373868.P16466708865490577125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n ^ 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 9)

end

end A373868.P16466708865490577125

namespace A373868

/-- `comp[n*n²²]%(n+9)` -/
def P16466708865490577125.Spec : Prop :=
  ∀ n, (P16466708865490577125.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P3559911249292124798

`comp[n²²*or(n, n)-1]+1`
-/

namespace A373868.P3559911249292124798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 * Nat.lor n n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373868.P3559911249292124798

namespace A373868

/-- `comp[n²²*or(n, n)-1]+1` -/
def P3559911249292124798.Spec : Prop :=
  ∀ n, (P3559911249292124798.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P12093382869938458415

`comp[A258807(1+n)]+1`
-/

namespace A373868.P12093382869938458415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258807 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373868.P12093382869938458415

namespace A373868

/-- `comp[A258807(1+n)]+1` -/
def P12093382869938458415.Spec : Prop :=
  ∀ n, (P12093382869938458415.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P7518532878610945060

`comp[A000584(n)-1]+1`
-/

namespace A373868.P7518532878610945060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373868.P7518532878610945060

namespace A373868

/-- `comp[A000584(n)-1]+1` -/
def P7518532878610945060.Spec : Prop :=
  ∀ n, (P7518532878610945060.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P9487182632530706093

`comp[Δ[A000539(n)]-1]+1`
-/

namespace A373868.P9487182632530706093
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000539 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373868.P9487182632530706093

namespace A373868

/-- `comp[Δ[A000539(n)]-1]+1` -/
def P9487182632530706093.Spec : Prop :=
  ∀ n, (P9487182632530706093.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P3817231073964687861

`comp[n*A000583(n)-1]+1`
-/

namespace A373868.P3817231073964687861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000583 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373868.P3817231073964687861

namespace A373868

/-- `comp[n*A000583(n)-1]+1` -/
def P3817231073964687861.Spec : Prop :=
  ∀ n, (P3817231073964687861.a n : ℤ) = A373868 (n + 1)

end A373868

/-! ## A373868.P327771126043783218

`record[Δ[A132336(n+1)]]`
-/

namespace A373868.P327771126043783218
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132336 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373868.P327771126043783218

namespace A373868

/-- `record[Δ[A132336(n+1)]]` -/
def P327771126043783218.Spec : Prop :=
  ∀ n, P327771126043783218.a n = A373868 (n + 1)

end A373868

/-! ## A373868.P14359193052256806048

`∪[A099649(n+1), A116451(n)]`
-/

namespace A373868.P14359193052256806048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099649 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116451 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373868.P14359193052256806048

namespace A373868

/-- `∪[A099649(n+1), A116451(n)]` -/
def P14359193052256806048.Spec : Prop :=
  ∀ n, (P14359193052256806048.a n : ℤ) = A373868 (n + 1)

end A373868

/-!
# A373869: a(n) = Sum_{k=1..n} k! * k^(n-3) * Stirling1(n,k).

The programs for A373869, there is no canonical definition to state claims against.
-/

/-! ## A373869.P5973684790648417903

`A355642(1+A306993(n+1)*a(n-1))` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A373869.P5973684790648417903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n a =>
  A355642 (1 + A306993 (n + 1) * a (n - 1)).toNat

end

end A373869.P5973684790648417903

/-! ## A373869.P6716583723079291124

`A110769(A326361(n))-A347609(n)`
-/

namespace A373869.P6716583723079291124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110769 (A326361 n).toNat - A347609 n

end

end A373869.P6716583723079291124

/-!
# A373870: a(n) = Sum_{k=1..n} k! * k^(n-3) * |Stirling1(n,k)|.

The programs for A373870, there is no canonical definition to state claims against.
-/

/-! ## A373870.P8326124390938585215

`A209860(A003683(n))`
-/

namespace A373870.P8326124390938585215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209860 (A003683 n).toNat

end

end A373870.P8326124390938585215

/-!
# A373871: a(n) = Sum_{k=1..n} k! * k^(n-3) * Stirling2(n,k).

The programs for A373871, there is no canonical definition to state claims against.
-/

/-! ## A373871.P9529035105580056892

`A158759(a(n-1))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A373871.P9529035105580056892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A158759 (a (n - 1)).toNat

end

end A373871.P9529035105580056892

/-!
# A373872: a(n) = Sum_{k=1..n} (-1)^(n-k) * k! * k^(n-3) * Stirling2(n,k).

The programs for A373872, there is no canonical definition to state claims against.
-/

/-! ## A373872.P13277541169939155309

`A344616(A278492(n)*A326573(n))`
-/

namespace A373872.P13277541169939155309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344616 (A278492 n * A326573 n).toNat

end

end A373872.P13277541169939155309

/-!
# A373873: a(n) = Sum_{k=1..n} k! * k^(n-2) * Stirling2(n,k).

The programs for A373873, there is no canonical definition to state claims against.
-/

/-! ## A373873.P3583469006136093429

`A004186(A092552(n))`
-/

namespace A373873.P3583469006136093429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004186 (A092552 n).toNat

end

end A373873.P3583469006136093429

/-!
# A373874: a(n) = Sum_{k=1..n} k! * k^(n-2) * Stirling1(n,k).

The programs for A373874, there is no canonical definition to state claims against.
-/

/-! ## A373874.P15644612310926195179

`8+col(a(n-1)!)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A373874.P15644612310926195179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  8 + SequenceMachineLib.triCol (Nat.factorial (a (n - 1)))

end

end A373874.P15644612310926195179

/-!
# A373875: a(n) = Sum_{k=1..n} k! * k^(n-2) * |Stirling1(n,k)|.

The programs for A373875, there is no canonical definition to state claims against.
-/

/-! ## A373875.P4082688268705405764

`A039104(∑[A201511(n)])`
-/

namespace A373875.P4082688268705405764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201511 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039104 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A373875.P4082688268705405764

/-!
# A373881: Number of lattice points inside the ball x^2 + y^2 + z^2 <= 10^n.

The programs for A373881, there is no canonical definition to state claims against.
-/

/-! ## A373881.P13254177165378605072

`A117609(10^n)`
-/

namespace A373881.P13254177165378605072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117609 (10 ^ n)

end

end A373881.P13254177165378605072

/-!
# A373882: Number of lattice points inside or on the 4-dimensional hypersphere x^2 + y^2 + z^2 + u^2 = 10^n.

The programs for A373882, there is no canonical definition to state claims against.
-/

/-! ## A373882.P15482199494715190252

`A046895(10^n)`
-/

namespace A373882.P15482199494715190252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046895 (10 ^ n)

end

end A373882.P15482199494715190252

/-!
# A373883: Number of lattice points inside or on the 5-dimensional hypersphere x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2 = 10^n.

The programs for A373883, there is no canonical definition to state claims against.
-/

/-! ## A373883.P13984312477897860238

`A175360(10^n)`
-/

namespace A373883.P13984312477897860238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175360 (10 ^ n)

end

end A373883.P13984312477897860238

/-!
# A373884: Number of lattice points inside or on the 6-dimensional hypersphere x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2 + x_6^2 = 10^n.

The programs for A373884, there is no canonical definition to state claims against.
-/

/-! ## A373884.P8890533257389651361

`A175361(10^n)`
-/

namespace A373884.P8890533257389651361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175361 (10 ^ n)

end

end A373884.P8890533257389651361

/-!
# A373885: Number of lattice points inside or on the 7-dimensional hypersphere x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2 + x_6^2 + x_7^2 = 10^n.

The programs for A373885, there is no canonical definition to state claims against.
-/

/-! ## A373885.P11994424917733800150

`A341396(10^n)`
-/

namespace A373885.P11994424917733800150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341396 (10 ^ n)

end

end A373885.P11994424917733800150

/-!
# A373886: a(n) is the least number whose binary expansion can be obtained by reversing one or more consecutive bits in the binary expansion of n.

The programs for A373886, there is no canonical definition to state claims against.
-/

/-! ## A373886.P13635403589651375614

`A369054(A078157(n+1))+A331856(n)`
-/

namespace A373886.P13635403589651375614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369054 (A078157 (n + 1)).toNat + A331856 n

end

end A373886.P13635403589651375614

/-! ## A373886.P13605440667878727180

`A331856(n)+A185284(A064664(n+1))`
-/

namespace A373886.P13605440667878727180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331856 n + A185284 (A064664 (n + 1)).toNat

end

end A373886.P13605440667878727180

/-! ## A373886.P12230876007738120602

`A331856(n)+A185706(A214679(n+1))`
-/

namespace A373886.P12230876007738120602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331856 n + A185706 (A214679 (n + 1)).toNat

end

end A373886.P12230876007738120602

/-! ## A373886.P5102039406455255751

`A331856(n)+A185284(2*n+1)`
-/

namespace A373886.P5102039406455255751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331856 n + A185284 (2 * n + 1)

end

end A373886.P5102039406455255751

/-!
# A373887: a(n) is the length of the longest arithmetic progression of semiprimes ending in the n-th semiprime.

The programs for A373887, there is no canonical definition to state claims against.
-/

/-! ## A373887.P11444028732721714673

`A376109(A001358(1+n))`
-/

namespace A373887.P11444028732721714673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376109 (A001358 (1 + n)).toNat

end

end A373887.P11444028732721714673

/-! ## A373887.P5128855901333875602

`A064547(7*A068791(n+1))`
-/

namespace A373887.P5128855901333875602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (7 * A068791 (n + 1)).toNat

end

end A373887.P5128855901333875602

/-! ## A373887.P6625295712316621911

`A109301(A072039(n+1)*A072056(2*n+1))`
-/

namespace A373887.P6625295712316621911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109301 (A072039 (n + 1) * A072056 (2 * n + 1)).toNat

end

end A373887.P6625295712316621911

/-!
# A373888: a(n) is the length of the longest arithmetic progression of primes ending with prime(n).

The programs for A373888, there is no canonical definition to state claims against.
-/

/-! ## A373888.P3148212323053209514

`A376109(Δ[A007504(n)])`
-/

namespace A373888.P3148212323053209514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376109 (f1 (n + 1) - f1 n).toNat

end

end A373888.P3148212323053209514

/-! ## A373888.P333484210516400156

`A110764(∑[n+1])`
-/

namespace A373888.P333484210516400156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110764 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373888.P333484210516400156

/-!
# A373889: Square array read by ascending antidiagonals: T(k,n) is the cardinality of {(E is a proper finite subset of the natural numbers) such that E = {} or w_k(E) < min(E) <= max(E) <= n}, where w_k(E) = Sum_{i in E, i <> k} 1, with n, k >= 1.

The programs for A373889, there is no canonical definition to state claims against.
-/

/-! ## A373889.P8208992957438588899

`A322348(A079520(n))-A010060(A025621(n+3))`
-/

namespace A373889.P8208992957438588899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322348 (A079520 n).toNat - A010060 (A025621 (n + 3)).toNat

end

end A373889.P8208992957438588899

/-! ## A373889.P9878961457814562211

`A353557(A213291(n))+A081532(n+1)`
-/

namespace A373889.P9878961457814562211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353557 (A213291 n).toNat + A081532 (n + 1)

end

end A373889.P9878961457814562211

/-! ## A373889.P11775850874169630817

`A034684(A136205(n))+A000007(A133457(n+1))`
-/

namespace A373889.P11775850874169630817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034684 (A136205 n).toNat + A000007 (A133457 (n + 1)).toNat

end

end A373889.P11775850874169630817

/-! ## A373889.P11706138738019358650

`A092621(A002260(n+1))-A005171(A227263(3*n+2))`
-/

namespace A373889.P11706138738019358650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092621 (A002260 (n + 1)).toNat - A005171 (A227263 (3 * n + 2)).toNat

end

end A373889.P11706138738019358650

/-!
# A373890: Number of compositions of 8*n into parts 1 and 8.

The programs for A373890, the canonical program `A373890.P3933045878343609463` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373890 has offset 0).

The definition of A373890 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373890.P3933045878343609463

`A005710(8*n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373890

/-- `A005710(8*n)` -/
def P3933045878343609463.Spec : Prop :=
  ∀ n, P3933045878343609463.a n = A373890 n

theorem P3933045878343609463.correct : P3933045878343609463.Spec := by
  intro n
  simp only [A373890]

end A373890

/-! ## A373890.P11150431706541359229

`ogf((1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7)/(1-9x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A373890.P11150431706541359229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 21, -35, 35, -21, 7, -1] [1, -9, 28, -56, 70, -56, 28, -8, 1] n

end

end A373890.P11150431706541359229

namespace A373890

/-- `ogf((1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7)/(1-9x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P11150431706541359229.Spec : Prop :=
  ∀ n, P11150431706541359229.a n = A373890 n

end A373890

/-! ## A373890.P4162240261839671393

`∑{#}[n, C(n+7*#, n-#)]`
-/

namespace A373890.P4162240261839671393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 7 * k) ((n : ℤ) - (k : ℤ)).toNat

end

end A373890.P4162240261839671393

namespace A373890

/-- `∑{#}[n, C(n+7*#, n-#)]` -/
def P4162240261839671393.Spec : Prop :=
  ∀ n, (P4162240261839671393.a n : ℤ) = A373890 n

end A373890

/-! ## A373890.P12192506166684979905

`A373644(4*n)`
-/

namespace A373890.P12192506166684979905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373644 (4 * n)

end

end A373890.P12192506166684979905

namespace A373890

/-- `A373644(4*n)` -/
def P12192506166684979905.Spec : Prop :=
  ∀ n, P12192506166684979905.a n = A373890 n

end A373890

/-! ## A373890.P11075318107841923611

`A017902(8*(n+1))`
-/

namespace A373890.P11075318107841923611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017902 (8 * (n + 1))

end

end A373890.P11075318107841923611

namespace A373890

/-- `A017902(8*(n+1))` -/
def P11075318107841923611.Spec : Prop :=
  ∀ n, P11075318107841923611.a n = A373890 n

end A373890

/-! ## A373890.P9833264880808741534

`record[A373644(Δ[A373662(n+1)])]`
-/

namespace A373890.P9833264880808741534
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373662 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373644 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373890.P9833264880808741534

namespace A373890

/-- `record[A373644(Δ[A373662(n+1)])]` -/
def P9833264880808741534.Spec : Prop :=
  ∀ n, P9833264880808741534.a n = A373890 n

end A373890

/-! ## A373890.P9662376063949768913

`record[A017902(Δ[A211422(n)])]`
-/

namespace A373890.P9662376063949768913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211422 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017902 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373890.P9662376063949768913

namespace A373890

/-- `record[A017902(Δ[A211422(n)])]` -/
def P9662376063949768913.Spec : Prop :=
  ∀ n, P9662376063949768913.a n = A373890 n

end A373890

/-!
# A373891: Number of primes less than prime(n) having the same difference between consecutive primes as prime(n).

The programs for A373891, there is no canonical definition to state claims against.
-/

/-! ## A373891.P13785284073610911355

`A274121(n+1)-1`
-/

namespace A373891.P13785284073610911355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274121 (n + 1) - 1

end

end A373891.P13785284073610911355

/-! ## A373891.P10966336272599701652

`A023443(A274121(1+n))`
-/

namespace A373891.P10966336272599701652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A274121 (1 + n)).toNat

end

end A373891.P10966336272599701652

/-! ## A373891.P12017199865936099913

`A003056(C(A274121(n+1), 2))`
-/

namespace A373891.P12017199865936099913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Nat.choose (A274121 (n + 1)).toNat 2)

end

end A373891.P12017199865936099913

/-! ## A373891.P297068409375230595

`A003987(C(A274121(n+1), 2))`
-/

namespace A373891.P297068409375230595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (Nat.choose (A274121 (n + 1)).toNat 2)

end

end A373891.P297068409375230595

/-! ## A373891.P9806999287222827623

`A104156(A274121(n+1)²)`
-/

namespace A373891.P9806999287222827623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104156 (A274121 (n + 1) ^ 2).toNat

end

end A373891.P9806999287222827623

/-! ## A373891.P1941824724022716101

`A083800(n+1)%A274121(n+1)`
-/

namespace A373891.P1941824724022716101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083800 (n + 1)) (A274121 (n + 1))

end

end A373891.P1941824724022716101

/-! ## A373891.P5163617297190455015

`A070198(n)%A274121(n+1)`
-/

namespace A373891.P5163617297190455015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A274121 (n + 1))

end

end A373891.P5163617297190455015

/-! ## A373891.P10770060785994740484

`A079782(n+1)%A274121(n+1)`
-/

namespace A373891.P10770060785994740484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A274121 (n + 1))

end

end A373891.P10770060785994740484

/-! ## A373891.P7760999842967913582

`A083685(n+1)%A274121(n+1)`
-/

namespace A373891.P7760999842967913582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A274121 (n + 1))

end

end A373891.P7760999842967913582

/-! ## A373891.P18059752459556148533

`A121934(n+1)%A274121(n+1)`
-/

namespace A373891.P18059752459556148533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A274121 (n + 1))

end

end A373891.P18059752459556148533

/-! ## A373891.P13035902787373239211

`A030494(n+1)%A274121(n+1)`
-/

namespace A373891.P13035902787373239211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A274121 (n + 1))

end

end A373891.P13035902787373239211

/-! ## A373891.P16162773226764469479

`A072828(n+1)%A274121(n+1)`
-/

namespace A373891.P16162773226764469479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A274121 (n + 1))

end

end A373891.P16162773226764469479

/-!
# A373894: Number of self-dual lattices on n unlabeled nodes.

The programs for A373894, there is no canonical definition to state claims against.
-/

/-! ## A373894.P13313081066441981840

`2*A373922(n)-A006966(n)`
-/

namespace A373894.P13313081066441981840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A373922 n - A006966 n

end

end A373894.P13313081066441981840

/-! ## A373894.P7763972729413754601

`A353086(n*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A373894.P7763972729413754601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A353086 ((n : ℤ) * a (n - 2)).toNat

end

end A373894.P7763972729413754601

/-! ## A373894.P12339374407126856058

`A114886(A007827(n))`
-/

namespace A373894.P12339374407126856058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114886 (A007827 n).toNat

end

end A373894.P12339374407126856058

/-! ## A373894.P9910353604819289780

`A076596(A210540(n))`
-/

namespace A373894.P9910353604819289780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076596 (A210540 n).toNat

end

end A373894.P9910353604819289780

/-! ## A373894.P3676803909548720956

`A118765(A221547(n))`
-/

namespace A373894.P3676803909548720956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118765 (A221547 n).toNat

end

end A373894.P3676803909548720956

/-!
# A373895: a(n) = ceiling((2^n+n-1)/n).

The programs for A373895, the canonical program `A373895.P15782120535202742486` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373895 has offset 1).

The definition of A373895 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((2^(n+1)+n+1-1)/(n+1))` (program `A373895.P15782120535202742486`, by `A373895.P15782120535202742486.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373895.P15782120535202742486

`ceil((2^(n+1)+n+1-1)/(n+1))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373895

/-- `ceil((2^(n+1)+n+1-1)/(n+1))` -/
def P15782120535202742486.Spec : Prop :=
  ∀ n, P15782120535202742486.a n = A373895 (n + 1)

theorem P15782120535202742486.correct : P15782120535202742486.Spec := by
  intro n
  simp only [A373895, Nat.add_sub_cancel]

end A373895

/-! ## A373895.P17122071774307116723

`A053638(n+1)+ceil(∑{d}[n, round(1/#)]/9)`
-/

namespace A373895.P17122071774307116723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053638 (n + 1) + ⌈((∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (1 / (d : ℚ)) : ℤ) : ℚ) / 9⌉

end

end A373895.P17122071774307116723

namespace A373895

/-- `A053638(n+1)+ceil(∑{d}[n, round(1/#)]/9)` -/
def P17122071774307116723.Spec : Prop :=
  ∀ n, P17122071774307116723.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P6850903185290765109

`A057427(n)+A053638(n+1)`
-/

namespace A373895.P6850903185290765109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A053638 (n + 1)

end

end A373895.P6850903185290765109

namespace A373895

/-- `A057427(n)+A053638(n+1)` -/
def P6850903185290765109.Spec : Prop :=
  ∀ n, P6850903185290765109.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P6148545551518333044

`A082482(n+1)+A040000(n)`
-/

namespace A373895.P6148545551518333044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082482 (n + 1) + A040000 n

end

end A373895.P6148545551518333044

namespace A373895

/-- `A082482(n+1)+A040000(n)` -/
def P6148545551518333044.Spec : Prop :=
  ∀ n, P6148545551518333044.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P2411128652957080924

`A053638(n+1)-A057428(n)`
-/

namespace A373895.P2411128652957080924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053638 (n + 1) - A057428 n

end

end A373895.P2411128652957080924

namespace A373895

/-- `A053638(n+1)-A057428(n)` -/
def P2411128652957080924.Spec : Prop :=
  ∀ n, P2411128652957080924.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P7884288159886189589

`A082482(n+1)+A036453(n+1)`
-/

namespace A373895.P7884288159886189589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082482 (n + 1) + A036453 (n + 1)

end

end A373895.P7884288159886189589

namespace A373895

/-- `A082482(n+1)+A036453(n+1)` -/
def P7884288159886189589.Spec : Prop :=
  ∀ n, P7884288159886189589.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P1529255220398129810

`A201219(n+1)+A000799(n+1)`
-/

namespace A373895.P1529255220398129810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201219 (n + 1) + A000799 (n + 1)

end

end A373895.P1529255220398129810

namespace A373895

/-- `A201219(n+1)+A000799(n+1)` -/
def P1529255220398129810.Spec : Prop :=
  ∀ n, P1529255220398129810.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P14587002761941509176

`floor(or(2*n, 2^(n+1))/(n+1))`
-/

namespace A373895.P14587002761941509176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor (2 * n) (2 ^ (n + 1)) : ℚ) / (n + 1 : ℚ)⌋

end

end A373895.P14587002761941509176

namespace A373895

/-- `floor(or(2*n, 2^(n+1))/(n+1))` -/
def P14587002761941509176.Spec : Prop :=
  ∀ n, P14587002761941509176.a n = A373895 (n + 1)

end A373895

/-! ## A373895.P8500764228162737209

`floor(xor(2*n, 2^(n+1))/(n+1))`
-/

namespace A373895.P8500764228162737209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor (2 * n) (2 ^ (n + 1)) : ℚ) / (n + 1 : ℚ)⌋

end

end A373895.P8500764228162737209

namespace A373895

/-- `floor(xor(2*n, 2^(n+1))/(n+1))` -/
def P8500764228162737209.Spec : Prop :=
  ∀ n, P8500764228162737209.a n = A373895 (n + 1)

end A373895

/-!
# A373898: Number of divisors d of n such that (n/d)^d == d (mod (n/d + d)).

The programs for A373898, there is no canonical definition to state claims against.
-/

/-! ## A373898.P6022311146205888524

`A086073(A352135(n+1)+A123208(n))`
-/

namespace A373898.P6022311146205888524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086073 (A352135 (n + 1) + A123208 n).toNat

end

end A373898.P6022311146205888524

/-! ## A373898.P9067170890871735819

`A373978(n+1)+A320656(A376598(3*(n+1)))`
-/

namespace A373898.P9067170890871735819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373978 (n + 1) + A320656 (A376598 (3 * (n + 1))).toNat

end

end A373898.P9067170890871735819

/-! ## A373898.P12045980056325869188

`A162641(∑[A002236(n+1)]+3)`
-/

namespace A373898.P12045980056325869188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162641 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A373898.P12045980056325869188

/-!
# A373899: Semiprimes q*p such that q^p == p (mod (q - p)), where q > p.

The programs for A373899, there is no canonical definition to state claims against.
-/

/-! ## A373899.P2706491990857926561

`∩[A063078(n+1), A246046(n+1)]`
-/

namespace A373899.P2706491990857926561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373899.P2706491990857926561

/-! ## A373899.P1892738652962982454

`∩[A328226(n+1), A362622(n+1)]`
-/

namespace A373899.P1892738652962982454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328226 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373899.P1892738652962982454

/-! ## A373899.P483916151875590449

`∩[A325369(n+1), A328226(n+1)]`
-/

namespace A373899.P483916151875590449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373899.P483916151875590449

