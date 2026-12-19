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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A076400: Number of divisors of n-th perfect power.

The programs for A076400, there is no canonical definition to state claims against.
-/

/-! ## A076400.P2860758302721566525

`A000005(A001597(n+1))`
-/

namespace A076400.P2860758302721566525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A001597 (n + 1)).toNat

end

end A076400.P2860758302721566525

/-! ## A076400.P14999362370653892531

`A363194(A399523(1+n))`
-/

namespace A076400.P14999362370653892531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363194 (A399523 (1 + n)).toNat

end

end A076400.P14999362370653892531

/-! ## A076400.P15036894069323448042

`∏{e}[∑[A076412(n)], #+1]`
-/

namespace A076400.P15036894069323448042
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A076400.P15036894069323448042

/-! ## A076400.P10508559515205991127

`∏{e}[A001597(1+n), #+1]`
-/

namespace A076400.P10508559515205991127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A076400.P10508559515205991127

/-! ## A076400.P9740484024567768104

`∏{e}[sqrt(A340588(n+1)), #+1]`
-/

namespace A076400.P9740484024567768104
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A340588 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A076400.P9740484024567768104

/-! ## A076400.P5113448055893881844

`∏{e}[∪[(n+1)², A070265(n+1)], #+1]`
-/

namespace A076400.P5113448055893881844
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A076400.P5113448055893881844

/-! ## A076400.P10185783139486002265

`A000005(∑[A076412(n)])`
-/

namespace A076400.P10185783139486002265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A076400.P10185783139486002265

/-! ## A076400.P14055528231004356286

`∑{d}[A001597(n+1), A050336(A107286(#))]`
-/

namespace A076400.P14055528231004356286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A050336 (A107286 d).toNat

end

end A076400.P14055528231004356286

/-!
# A076401: Sum of divisors of n-th perfect power.

The programs for A076401, there is no canonical definition to state claims against.
-/

/-! ## A076401.P15632091891784523131

`A000203(A001597(n+1))`
-/

namespace A076401.P15632091891784523131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A001597 (n + 1)).toNat

end

end A076401.P15632091891784523131

/-! ## A076401.P4083920671461518077

`A180114(A399523(n+1))`
-/

namespace A076401.P4083920671461518077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180114 (A399523 (n + 1)).toNat

end

end A076401.P4083920671461518077

/-! ## A076401.P18379645840389203896

`∑{d}[∑[A076412(n)], #]`
-/

namespace A076401.P18379645840389203896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A076401.P18379645840389203896

/-! ## A076401.P14721513788124058966

`∑{d}[A001597(1+n), #]`
-/

namespace A076401.P14721513788124058966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A076401.P14721513788124058966

/-! ## A076401.P12408958736889767452

`∑{d}[A157985(n+1), #]`
-/

namespace A076401.P12408958736889767452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157985 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A076401.P12408958736889767452

/-! ## A076401.P11682095611969936115

`∑{d}[sqrt(A340588(n+1)), #]`
-/

namespace A076401.P11682095611969936115
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A340588 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A076401.P11682095611969936115

/-! ## A076401.P5815576800472974732

`∑{d}[A053289(n)+a(n-1), #]` with `a(0)=1`
-/

namespace A076401.P5815576800472974732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A053289 n + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A076401.P5815576800472974732

/-! ## A076401.P12827504801358965131

`A000203(∑[A076412(n)])`
-/

namespace A076401.P12827504801358965131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A076401.P12827504801358965131

/-!
# A076402: Euler's totient of n-th perfect power.

The programs for A076402, there is no canonical definition to state claims against.
-/

/-! ## A076402.P8343748011284847530

`A000010(A001597(n+1))`
-/

namespace A076402.P8343748011284847530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A001597 (n + 1)).toNat

end

end A076402.P8343748011284847530

/-! ## A076402.P10232010997879572261

`A323333(A399523(1+n))`
-/

namespace A076402.P10232010997879572261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323333 (A399523 (1 + n)).toNat

end

end A076402.P10232010997879572261

/-! ## A076402.P6909980422508360341

`A000010(∑[A076412(n)])`
-/

namespace A076402.P6909980422508360341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A076402.P6909980422508360341

/-! ## A076402.P577889666187378700

`A057828(A340588(n+1))`
-/

namespace A076402.P577889666187378700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057828 (A340588 (n + 1)).toNat

end

end A076402.P577889666187378700

/-!
# A076403: Squarefree kernel of n-th perfect power.

The programs for A076403, there is no canonical definition to state claims against.
-/

/-! ## A076403.P6702128948796874200

`A007947(A025478(n+1))`
-/

namespace A076403.P6702128948796874200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A025478 (n + 1)).toNat

end

end A076403.P6702128948796874200

/-! ## A076403.P1834176038585524880

`∏{p}[A025478(n+1), #]`
-/

namespace A076403.P1834176038585524880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025478 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P1834176038585524880

/-! ## A076403.P14380544914094330266

`∏{p}[A072813(1+n), #]`
-/

namespace A076403.P14380544914094330266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072813 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P14380544914094330266

/-! ## A076403.P11477499813467020669

`∏{p}[A157987(n+1), #]`
-/

namespace A076403.P11477499813467020669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157987 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P11477499813467020669

/-! ## A076403.P7732069776830454117

`A084371(A399523(n+1))`
-/

namespace A076403.P7732069776830454117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084371 (A399523 (n + 1)).toNat

end

end A076403.P7732069776830454117

/-! ## A076403.P7598548844224789643

`∏{p}[∑[A076412(n)], #]`
-/

namespace A076403.P7598548844224789643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P7598548844224789643

/-! ## A076403.P11358111626656294139

`∏{p}[A001597(1+n), #]`
-/

namespace A076403.P11358111626656294139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P11358111626656294139

/-! ## A076403.P5255435007461826611

`∏{p}[A157985(n+1), #]`
-/

namespace A076403.P5255435007461826611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157985 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P5255435007461826611

/-! ## A076403.P2856273699981399987

`∏{p}[A053289(n)+a(n-1), #]` with `a(0)=1`
-/

namespace A076403.P2856273699981399987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A053289 n + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P2856273699981399987

/-! ## A076403.P10141356281689209446

`∏{p}[A392621(n+1), #]`
-/

namespace A076403.P10141356281689209446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392621 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P10141356281689209446

/-! ## A076403.P10981072348523407871

`A007947(A001597(n+1))`
-/

namespace A076403.P10981072348523407871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A001597 (n + 1)).toNat

end

end A076403.P10981072348523407871

/-! ## A076403.P17826084621796702075

`gcd(A025478(n+1), A068510(A025478(n+1)+2))`
-/

namespace A076403.P17826084621796702075
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025478 (n + 1)) (A068510 (A025478 (n + 1) + 2).toNat)

end

end A076403.P17826084621796702075

/-! ## A076403.P1475075199207961206

`gcd(A001597(n+1), A186944(n+1))`
-/

namespace A076403.P1475075199207961206
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001597 (n + 1)) (A186944 (n + 1))

end

end A076403.P1475075199207961206

/-! ## A076403.P4102918769235098464

`gcd(A025478(n+1), A068510(n+1))`
-/

namespace A076403.P4102918769235098464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025478 (n + 1)) (A068510 (n + 1))

end

end A076403.P4102918769235098464

/-! ## A076403.P5648482479408091694

`gcd(A001597(n+1), A128040(n+1))`
-/

namespace A076403.P5648482479408091694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001597 (n + 1)) (A128040 (n + 1))

end

end A076403.P5648482479408091694

/-! ## A076403.P5004732741475966411

`∏{p}[A076405(n+1), #]`
-/

namespace A076403.P5004732741475966411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076405 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A076403.P5004732741475966411

/-!
# A076404: Odd/even-parity of n-th perfect power.

The programs for A076404, there is no canonical definition to state claims against.
-/

/-! ## A076404.P4129661089634753771

`A001597(n+1)%2`
-/

namespace A076404.P4129661089634753771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001597 (n + 1)) 2

end

end A076404.P4129661089634753771

/-! ## A076404.P12085199755777834688

`∑[A076412(n)]%2`
-/

namespace A076404.P12085199755777834688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A076404.P12085199755777834688

/-! ## A076404.P13886902823305501275

`A025478(1+n)%2`
-/

namespace A076404.P13886902823305501275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025478 (1 + n)) 2

end

end A076404.P13886902823305501275

/-! ## A076404.P2921642033150447169

`A072813(n+1)%2`
-/

namespace A076404.P2921642033150447169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072813 (n + 1)) 2

end

end A076404.P2921642033150447169

/-! ## A076404.P18395119291104318915

`A076396(n+1)%2`
-/

namespace A076404.P18395119291104318915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076396 (n + 1)) 2

end

end A076404.P18395119291104318915

/-! ## A076404.P4719509233751501083

`A076403(n+1)%2`
-/

namespace A076404.P4719509233751501083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076403 (n + 1)) 2

end

end A076404.P4719509233751501083

/-! ## A076404.P16868751495807497230

`A076405(n+1)%2`
-/

namespace A076404.P16868751495807497230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076405 (n + 1)) 2

end

end A076404.P16868751495807497230

/-! ## A076404.P13978942416577314779

`A340588(n+1)%2`
-/

namespace A076404.P13978942416577314779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340588 (n + 1)) 2

end

end A076404.P13978942416577314779

/-! ## A076404.P1001514693375436647

`A392621(n+1)%2`
-/

namespace A076404.P1001514693375436647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A392621 (n + 1)) 2

end

end A076404.P1001514693375436647

/-! ## A076404.P1314006904384271041

`and(1, A157985(n+1))`
-/

namespace A076404.P1314006904384271041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A157985 (n + 1))

end

end A076404.P1314006904384271041

/-! ## A076404.P8957797145752102869

`and(1, A157987(n+1))`
-/

namespace A076404.P8957797145752102869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A157987 (n + 1))

end

end A076404.P8957797145752102869

/-! ## A076404.P2019941172003529573

`(A053289(n)+a(n-1))%2` with `a(0)=1`
-/

namespace A076404.P2019941172003529573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A053289 n + a (n - 1)) 2

end

end A076404.P2019941172003529573

/-! ## A076404.P1483454936712127428

`A000035(A025478(n+1))`
-/

namespace A076404.P1483454936712127428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A025478 (n + 1)).toNat

end

end A076404.P1483454936712127428

/-! ## A076404.P7431572541254763851

`A034178(A076396(n+1))`
-/

namespace A076404.P7431572541254763851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034178 (A076396 (n + 1)).toNat

end

end A076404.P7431572541254763851

/-! ## A076404.P9859752930913816111

`A035263(A076403(n+1))`
-/

namespace A076404.P9859752930913816111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (A076403 (n + 1)).toNat

end

end A076404.P9859752930913816111

/-! ## A076404.P8998633138694424876

`A060576(A076396(n+1)-1)`
-/

namespace A076404.P8998633138694424876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A076396 (n + 1) - 1).toNat

end

end A076404.P8998633138694424876

/-! ## A076404.P6611567572500570256

`and(1, A001597(A000027(n+1)))`
-/

namespace A076404.P6611567572500570256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A001597 (A000027 (n + 1)).toNat)

end

end A076404.P6611567572500570256

/-! ## A076404.P11017975632138929302

`A048993(C(2, A076396(n+1)))`
-/

namespace A076404.P11017975632138929302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (Nat.choose 2 (A076396 (n + 1)).toNat)

end

end A076404.P11017975632138929302

/-! ## A076404.P1367116908566330727

`and(A001597(n+1), A060576(n))`
-/

namespace A076404.P1367116908566330727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001597 (n + 1)) (A060576 n)

end

end A076404.P1367116908566330727

/-! ## A076404.P8234765001834470817

`and(A025478(n+1), A060576(n))`
-/

namespace A076404.P8234765001834470817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025478 (n + 1)) (A060576 n)

end

end A076404.P8234765001834470817

/-!
# A076405: Next perfect power having the same least root of n-th perfect power, A001597.

The programs for A076405, there is no canonical definition to state claims against.
-/

/-! ## A076405.P5234494988621094947

`∑[A076412(n)]*A025478(n+1)`
-/

namespace A076405.P5234494988621094947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A025478 (n + 1)

end

end A076405.P5234494988621094947

/-! ## A076405.P17616822187338084289

`A001597(1+n)*A025478(n+1)`
-/

namespace A076405.P17616822187338084289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n) * A025478 (n + 1)

end

end A076405.P17616822187338084289

/-! ## A076405.P10343952853744946325

`A157985(n+1)*A157987(n+1)`
-/

namespace A076405.P10343952853744946325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157985 (n + 1) * A157987 (n + 1)

end

end A076405.P10343952853744946325

/-! ## A076405.P4799657599000198467

`abs(A157987(n+1))*∑[A076412(n)]`
-/

namespace A076405.P4799657599000198467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157987 (n + 1)| * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A076405.P4799657599000198467

/-! ## A076405.P14784886316499674996

`abs(A001597(n+1)*A157987(n+1))`
-/

namespace A076405.P14784886316499674996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001597 (n + 1) * A157987 (n + 1)|

end

end A076405.P14784886316499674996

/-! ## A076405.P490773716471098507

`abs(A025478(n+1)*A157985(n+1))`
-/

namespace A076405.P490773716471098507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A025478 (n + 1) * A157985 (n + 1)|

end

end A076405.P490773716471098507

/-! ## A076405.P9833410303299357589

`sqrt(A340588(n+1))*A025478(n+1)`
-/

namespace A076405.P9833410303299357589
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A340588 (n + 1) : ℝ) * (A025478 (n + 1) : ℝ)

end

end A076405.P9833410303299357589

/-! ## A076405.P6701994630106403322

`A025478(n+1)^(A025479(n+1)+1)`
-/

namespace A076405.P6701994630106403322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025478 (n + 1) : ℚ) ^ (A025479 (n + 1) + 1 : ℤ)

end

end A076405.P6701994630106403322

/-! ## A076405.P4322734880140867623

`(A075146(n+1)+A000040(n+1))*A025478(n+1)`
-/

namespace A076405.P4322734880140867623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A075146 (n + 1) + A000040 (n + 1)) * A025478 (n + 1)

end

end A076405.P4322734880140867623

/-! ## A076405.P795070288209113368

`root(A001597(n+1), A025479(n+1))*A001597(n+1)`
-/

namespace A076405.P795070288209113368
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A001597 (n + 1) : ℝ) ^ (1 / (A025479 (n + 1) : ℝ)) * (A001597 (n + 1) : ℝ)

end

end A076405.P795070288209113368

/-!
# A076406: Numbers whose digital sum is equal to the sum of primes from their smallest to largest prime factor.

The programs for A076406, there is no canonical definition to state claims against.
-/

/-! ## A076406.P5976158813819059807

`A174669(A000051(n))+A006093(n+1)`
-/

namespace A076406.P5976158813819059807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174669 (A000051 n).toNat + A006093 (n + 1)

end

end A076406.P5976158813819059807

/-! ## A076406.P12249528200339744702

`A325248(A001710(n))+A000549(n+1)`
-/

namespace A076406.P12249528200339744702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325248 (A001710 n).toNat + A000549 (n + 1)

end

end A076406.P12249528200339744702

/-!
# A076407: Sum of perfect powers <= n.

The programs for A076407, the canonical program `A076407.P2859205276228458881` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076407 has offset 1).

The definition of A076407 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076407.P11207293049402500718

`∑[(1+n)*A075802(1+n)]`
-/

namespace A076407.P11207293049402500718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A075802 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076407.P11207293049402500718

namespace A076407

/-- `∑[(1+n)*A075802(1+n)]` -/
def P11207293049402500718.Spec : Prop :=
  ∀ n, P11207293049402500718.a n = A076407 (n + 1)

end A076407

/-! ## A076407.P2859205276228458881

`∑[(n+1)%A175068(n+1)]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A076407

/-- `∑[(n+1)%A175068(n+1)]+1` -/
def P2859205276228458881.Spec : Prop :=
  ∀ n, P2859205276228458881.a n = A076407 (n + 1)

theorem P2859205276228458881.correct : P2859205276228458881.Spec := by
  intro n
  simp only [A076407, Nat.add_sub_cancel]

end A076407

/-! ## A076407.P883025276737002764

`∑[(n+1)*char[∑[A076412(n)]-1]]`
-/

namespace A076407.P883025276737002764
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076407.P883025276737002764

namespace A076407

/-- `∑[(n+1)*char[∑[A076412(n)]-1]]` -/
def P883025276737002764.Spec : Prop :=
  ∀ n, (P883025276737002764.a n : ℤ) = A076407 (n + 1)

end A076407

/-! ## A076407.P14602461837298727507

`A076408(A069623(n+1))`
-/

namespace A076407.P14602461837298727507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076408 (A069623 (n + 1)).toNat

end

end A076407.P14602461837298727507

namespace A076407

/-- `A076408(A069623(n+1))` -/
def P14602461837298727507.Spec : Prop :=
  ∀ n, P14602461837298727507.a n = A076407 (n + 1)

end A076407

/-! ## A076407.P2207667145129054833

`∑[(n+1)%A378358(n+1)]`
-/

namespace A076407.P2207667145129054833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A378358 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076407.P2207667145129054833

namespace A076407

/-- `∑[(n+1)%A378358(n+1)]` -/
def P2207667145129054833.Spec : Prop :=
  ∀ n, P2207667145129054833.a n = A076407 (n + 1)

end A076407

/-!
# A076408: Sum of first n perfect powers.

The programs for A076408, there is no canonical definition to state claims against.
-/

/-! ## A076408.P15776357909187321706

`∑[∑[A076412(n)]]`
-/

namespace A076408.P15776357909187321706
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P15776357909187321706

/-! ## A076408.P6802295774752033009

`∑[A001597(1+n)]`
-/

namespace A076408.P6802295774752033009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P6802295774752033009

/-! ## A076408.P2424777008762091538

`∑[abs(A157985(1+n))]`
-/

namespace A076408.P2424777008762091538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P2424777008762091538

/-! ## A076408.P14204041369667475513

`∑[sqrt(A340588(1+n))]`
-/

namespace A076408.P14204041369667475513
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A340588 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P14204041369667475513

/-! ## A076408.P3610423551321686193

`∑[root(A157985(n+1)², 2)]`
-/

namespace A076408.P3610423551321686193
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A157985 (n + 1) ^ 2 : ℝ) ^ (1 / (2 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P3610423551321686193

/-! ## A076408.P8685107590610246635

`∑[A053289(n)+a(n-1)]` with `a(0)=1`
-/

namespace A076408.P8685107590610246635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A053289 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P8685107590610246635

/-! ## A076408.P10444528726144764485

`∑[A076405(n+1)/A025478(n+1)]`
-/

namespace A076408.P10444528726144764485
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076405 (n + 1) : ℚ) / (A025478 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P10444528726144764485

/-! ## A076408.P14463807429166081300

`∑[A025478(n+1)^A025479(n+1)]`
-/

namespace A076408.P14463807429166081300
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025478 (n + 1) : ℚ) ^ (A025479 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P14463807429166081300

/-! ## A076408.P6937269419066687443

`∑[lcm(A008836(n+1), A157985(n+1))]`
-/

namespace A076408.P6937269419066687443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008836 (n + 1)) (A157985 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P6937269419066687443

/-! ## A076408.P1167166141731592402

`A001597(A000027(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A076408.P1167166141731592402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001597 (A000027 (n + 1)).toNat + a (n - 1)

end

end A076408.P1167166141731592402

/-! ## A076408.P11679103177566624418

`∑[abs(A076405(n+1)/A157987(n+1))]`
-/

namespace A076408.P11679103177566624418
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A076405 (n + 1) : ℚ) / (A157987 (n + 1) : ℚ)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P11679103177566624418

/-! ## A076408.P716134343740088451

`∑[A045542(n+1)+1]-A045542(n+1)`
-/

namespace A076408.P716134343740088451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045542 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A045542 (n + 1)

end

end A076408.P716134343740088451

/-! ## A076408.P16448654806419966837

`∑[A216765(n+1)-(A053289(n+1)+1)]`
-/

namespace A076408.P16448654806419966837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216765 (n + 1) - (A053289 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P16448654806419966837

/-! ## A076408.P6477713749088521996

`∑[record[(n+1)*A075802(n+1)]]`
-/

namespace A076408.P6477713749088521996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A075802 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P6477713749088521996

/-! ## A076408.P14833304198296629967

`A076407(A001597(n+1))`
-/

namespace A076408.P14833304198296629967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076407 (A001597 (n + 1)).toNat

end

end A076408.P14833304198296629967

/-! ## A076408.P1803089055964488892

`∑[fp[A076411(n+1)]]`
-/

namespace A076408.P1803089055964488892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076411 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P1803089055964488892

/-! ## A076408.P5153747287210704480

`∑[A081676(∑[A053289(n+1)])]`
-/

namespace A076408.P5153747287210704480
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053289 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076408.P5153747287210704480

/-!
# A076409: Sum of the quadratic residues of prime(n).

The programs for A076409, there is no canonical definition to state claims against.
-/

/-! ## A076409.P8499819501222826339

`A166100(A102781(1+n))`
-/

namespace A076409.P8499819501222826339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166100 (A102781 (1 + n)).toNat

end

end A076409.P8499819501222826339

/-! ## A076409.P17224416513015705912

`A008837(n+1)-A125615(n+1)`
-/

namespace A076409.P17224416513015705912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1) - A125615 (n + 1)

end

end A076409.P17224416513015705912

/-! ## A076409.P3063698277390465240

`A125615(n+1)-A282038(n+1)`
-/

namespace A076409.P3063698277390465240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125615 (n + 1) - A282038 (n + 1)

end

end A076409.P3063698277390465240

/-! ## A076409.P12548846663854391139

`A125615(n+1)-A166406(A102781(n+1))`
-/

namespace A076409.P12548846663854391139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125615 (n + 1) - A166406 (A102781 (n + 1)).toNat

end

end A076409.P12548846663854391139

/-! ## A076409.P9721924466853631403

`A165909(p?[comp[n²]])`
-/

namespace A076409.P9721924466853631403
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165909 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A076409.P9721924466853631403

/-! ## A076409.P17620985725804020493

`A230366(Δ[A007504(n)])`
-/

namespace A076409.P17620985725804020493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230366 (f1 (n + 1) - f1 n).toNat

end

end A076409.P17620985725804020493

/-! ## A076409.P1243542364199773084

`A228131(A000040(n+1))+A125615(n+1)`
-/

namespace A076409.P1243542364199773084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228131 (A000040 (n + 1)).toNat + A125615 (n + 1)

end

end A076409.P1243542364199773084

/-!
# A076410: (Sum of the quadratic residues of prime(n)) / prime(n).

The programs for A076410, there is no canonical definition to state claims against.
-/

/-! ## A076410.P3524448147986097967

`A076409(n+3)/A000040(n+3)`
-/

namespace A076410.P3524448147986097967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076409 (n + 3) : ℚ) / (A000040 (n + 3) : ℚ)

end

end A076410.P3524448147986097967

/-! ## A076410.P1752705268383543628

`A125616(n+3)-A165951(n+3)`
-/

namespace A076410.P1752705268383543628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125616 (n + 3) - A165951 (n + 3)

end

end A076410.P1752705268383543628

/-! ## A076410.P2368310112375173409

`A005097(n+2)-A125616(n+3)`
-/

namespace A076410.P2368310112375173409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 2) - A125616 (n + 3)

end

end A076410.P2368310112375173409

/-! ## A076410.P2849436575900312463

`A178152(n+3)+A178151(n+3)-A125616(n+3)`
-/

namespace A076410.P2849436575900312463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178152 (n + 3) + A178151 (n + 3) - A125616 (n + 3)

end

end A076410.P2849436575900312463

/-! ## A076410.P15493684393958967639

`A102781(n+3)-A125616(n+3)`
-/

namespace A076410.P15493684393958967639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 3) - A125616 (n + 3)

end

end A076410.P15493684393958967639

/-! ## A076410.P3858756973242996550

`A130290(n+3)-A125616(n+3)`
-/

namespace A076410.P3858756973242996550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 3) - A125616 (n + 3)

end

end A076410.P3858756973242996550

/-! ## A076410.P13518035272834762238

`A076409(n+3)/A045344(n+2)`
-/

namespace A076410.P13518035272834762238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076409 (n + 3) : ℚ) / (A045344 (n + 2) : ℚ)

end

end A076410.P13518035272834762238

/-! ## A076410.P11597614476441354439

`A076409(n+3)%A005097(n+2)`
-/

namespace A076410.P11597614476441354439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076409 (n + 3)) (A005097 (n + 2))

end

end A076410.P11597614476441354439

/-! ## A076410.P12185587571290743567

`A076409(n+3)/A008578(n+4)`
-/

namespace A076410.P12185587571290743567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076409 (n + 3) : ℚ) / (A008578 (n + 4) : ℚ)

end

end A076410.P12185587571290743567

/-! ## A076410.P1654371903955831887

`A076409(n+3)/record[A020639(2*n+5)]`
-/

namespace A076410.P1654371903955831887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * n + 5)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076409 (n + 3) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A076410.P1654371903955831887

/-! ## A076410.P757243575613262314

`A199117(A181709(n+1))/2`
-/

namespace A076410.P757243575613262314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199117 (A181709 (n + 1)).toNat : ℚ) / 2

end

end A076410.P757243575613262314

/-!
# A076411: Number of perfect powers < n.

The programs for A076411, the canonical program `A076411.P17634982879801196163` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076411 has offset 1).

The definition of A076411 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076411.P13392004820693664656

`fp[∑[A076412(n)]]`
-/

namespace A076411.P13392004820693664656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076411.P13392004820693664656

namespace A076411

/-- `fp[∑[A076412(n)]]` -/
def P13392004820693664656.Spec : Prop :=
  ∀ n, (P13392004820693664656.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P8685479606688421312

`fp[A001597(n+1)]`
-/

namespace A076411.P8685479606688421312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076411.P8685479606688421312

namespace A076411

/-- `fp[A001597(n+1)]` -/
def P8685479606688421312.Spec : Prop :=
  ∀ n, (P8685479606688421312.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P10861051320223649505

`∑[char[A001597(1+n)]]`
-/

namespace A076411.P10861051320223649505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P10861051320223649505

namespace A076411

/-- `∑[char[A001597(1+n)]]` -/
def P10861051320223649505.Spec : Prop :=
  ∀ n, (P10861051320223649505.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P6111540200270355216

`∑[char[A081676(1+n)]]`
-/

namespace A076411.P6111540200270355216
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P6111540200270355216

namespace A076411

/-- `∑[char[A081676(1+n)]]` -/
def P6111540200270355216.Spec : Prop :=
  ∀ n, (P6111540200270355216.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P5424874822034513597

`A075802(n)+a(n-1)` with `a(0)=0`
-/

namespace A076411.P5424874822034513597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A075802 n + a (n - 1)

end

end A076411.P5424874822034513597

namespace A076411

/-- `A075802(n)+a(n-1)` -/
def P5424874822034513597.Spec : Prop :=
  ∀ n, P5424874822034513597.a n = A076411 (n + 1)

end A076411

/-! ## A076411.P12961403328352273786

`∑[A075802(abs(1-n)+1)]`
-/

namespace A076411.P12961403328352273786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075802 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P12961403328352273786

namespace A076411

/-- `∑[A075802(abs(1-n)+1)]` -/
def P12961403328352273786.Spec : Prop :=
  ∀ n, P12961403328352273786.a n = A076411 (n + 1)

end A076411

/-! ## A076411.P17634982879801196163

`n-∑[char[A007916(n+1)]]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A076411

/-- `n-∑[char[A007916(n+1)]]` -/
def P17634982879801196163.Spec : Prop :=
  ∀ n, P17634982879801196163.a n = A076411 (n + 1)

theorem P17634982879801196163.correct : P17634982879801196163.Spec := by
  intro n
  simp only [A076411, Nat.add_sub_cancel]

end A076411

/-! ## A076411.P15562714232290149179

`n-∑[char[A052410(n+2)]]`
-/

namespace A076411.P15562714232290149179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A076411.P15562714232290149179

namespace A076411

/-- `n-∑[char[A052410(n+2)]]` -/
def P15562714232290149179.Spec : Prop :=
  ∀ n, P15562714232290149179.a n = A076411 (n + 1)

end A076411

/-! ## A076411.P11502939266262636575

`∑[A301573(A301573(n)²)]`
-/

namespace A076411.P11502939266262636575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301573 (A301573 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P11502939266262636575

namespace A076411

/-- `∑[A301573(A301573(n)²)]` -/
def P11502939266262636575.Spec : Prop :=
  ∀ n, P11502939266262636575.a n = A076411 (n + 1)

end A076411

/-! ## A076411.P115875656440074643

`A069623(n+1)-A075802(n+1)`
-/

namespace A076411.P115875656440074643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069623 (n + 1) - A075802 (n + 1)

end

end A076411.P115875656440074643

namespace A076411

/-- `A069623(n+1)-A075802(n+1)` -/
def P115875656440074643.Spec : Prop :=
  ∀ n, P115875656440074643.a n = A076411 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P115875656440074643.correct : P115875656440074643.Spec := by
  intro n
  simp only [A076411, Nat.add_sub_cancel, A076411.P115875656440074643.a, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a, A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A075802, A075802.P15418155707765850726.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A253641, A253641.P14128375645506887075.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A052409, A052409.P6239454430129886752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A076411

/-! ## A076411.P14436961066193356026

`1+A072292(n+1)-A075802(n+1)`
-/

namespace A076411.P14436961066193356026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (A072292 (n + 1) - A075802 (n + 1))

end

end A076411.P14436961066193356026

namespace A076411

/-- `1+A072292(n+1)-A075802(n+1)` -/
def P14436961066193356026.Spec : Prop :=
  ∀ n, P14436961066193356026.a n = A076411 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14436961066193356026.correct : P14436961066193356026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076411] [A076411.P14436961066193356026.a, A076411.P17634982879801196163.f2, A076411.P17634982879801196163.f1, A076411.P17634982879801196163.a] [A007916, A007916.P1021710988916154839.f1, A007916.P1021710988916154839.a, A072292, A072292.P6884395350453884812.a, A075802, A075802.P15418155707765850726.a, A069623, A069623.P8726476016285291526.f3, A069623.P8726476016285291526.f4, A069623.P8726476016285291526.f2, A069623.P8726476016285291526.f1, A069623.P8726476016285291526.a, A295931, A295931.P15567185849400187992.f1, A295931.P15567185849400187992.a, A000005, A000005.P16091521709108585461.a, A253641, A253641.P14128375645506887075.a]

end A076411

/-! ## A076411.P5385334353484746867

`∑[char[A087320(n+1)]]`
-/

namespace A076411.P5385334353484746867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087320 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P5385334353484746867

namespace A076411

/-- `∑[char[A087320(n+1)]]` -/
def P5385334353484746867.Spec : Prop :=
  ∀ n, (P5385334353484746867.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P12904572105081791559

`fp[ratio[A380318(n)]]`
-/

namespace A076411.P12904572105081791559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380318 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A076411.P12904572105081791559

namespace A076411

/-- `fp[ratio[A380318(n)]]` -/
def P12904572105081791559.Spec : Prop :=
  ∀ n, (P12904572105081791559.a n : ℤ) = A076411 (n + 1)

end A076411

/-! ## A076411.P12861004025598917624

`∑[char[A240981(n+1)]]`
-/

namespace A076411.P12861004025598917624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240981 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076411.P12861004025598917624

namespace A076411

/-- `∑[char[A240981(n+1)]]` -/
def P12861004025598917624.Spec : Prop :=
  ∀ n, (P12861004025598917624.a n : ℤ) = A076411 (n + 1)

end A076411

/-!
# A076412: Number of n's in A076411.

The programs for A076412, there is no canonical definition to state claims against.
-/

/-! ## A076412.P17278157933772068280

`Δ[∪[A001597(1+n), n²]]`
-/

namespace A076412.P17278157933772068280
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076412.P17278157933772068280

/-! ## A076412.P14468884801850397862

`Δ[∪[A076467(1+n), n²]]`
-/

namespace A076412.P14468884801850397862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076412.P14468884801850397862

/-! ## A076412.P5445071622754502512

`Δ[∪[A097054(1+n), n²]]`
-/

namespace A076412.P5445071622754502512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076412.P5445071622754502512

/-! ## A076412.P16759802054101246155

`Δ[∪[A000290(n), A001597(n+1)]]`
-/

namespace A076412.P16759802054101246155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076412.P16759802054101246155

/-! ## A076412.P11936567160162251537

`A053289(A028310(n))%A374047(n+1)`
-/

namespace A076412.P11936567160162251537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053289 (A028310 n).toNat) (A374047 (n + 1))

end

end A076412.P11936567160162251537

/-! ## A076412.P4089775786851129627

`a(A008683(A001694(n+1)))*A053289(n)` with `a(0)=1`
-/

namespace A076412.P4089775786851129627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A008683 (A001694 (n + 1)).toNat).toNat * A053289 n

end

end A076412.P4089775786851129627

/-! ## A076412.P7392875850696037163

`a(A008683((n+1)²))*A053289(n)` with `a(0)=1`
-/

namespace A076412.P7392875850696037163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A008683 ((n + 1) ^ 2)).toNat * A053289 n

end

end A076412.P7392875850696037163

/-! ## A076412.P2960395112809088858

`Δ[record[(n+1)^(1-A301573(n))]]`
-/

namespace A076412.P2960395112809088858
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (1 - A301573 n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076412.P2960395112809088858

/-! ## A076412.P16767946919521872084

`runs[A076411(n+1)]`
-/

namespace A076412.P16767946919521872084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076411 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A076412.P16767946919521872084

/-! ## A076412.P5459416952840611999

`runs[A074984(n+1)+n]`
-/

namespace A076412.P5459416952840611999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074984 (n + 1) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A076412.P5459416952840611999

/-!
# A076413: Number of ways n is expressible as the least common multiple of a nonempty set of positive integers not containing either 1 or n.

The programs for A076413, the canonical program `A076413.P1846709335750729345` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076413 has offset 1).

The definition of A076413 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A076078, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A076413.P1846709335750729345

`A076078(n+1)/2-2^(A000005(n+1)-2)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A076413

/-- `A076078(n+1)/2-2^(A000005(n+1)-2)` -/
def P1846709335750729345.Spec : Prop :=
  ∀ n, P1846709335750729345.a n = (A076413 (n + 1) : ℚ)

end A076413

/-! ## A076413.P2289701350471685461

`(A076078(n+1)-A100577(n+1))/2`
-/

namespace A076413.P2289701350471685461
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076078 (n + 1) - A100577 (n + 1) : ℚ) / 2

end

end A076413.P2289701350471685461

namespace A076413

/-- `(A076078(n+1)-A100577(n+1))/2` -/
def P2289701350471685461.Spec : Prop :=
  ∀ n, P2289701350471685461.a n = (A076413 (n + 1) : ℚ)

end A076413

/-! ## A076413.P15081349839863249453

`A069626(1+n)-A011782(A032741(n+1))`
-/

namespace A076413.P15081349839863249453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069626 (1 + n) - A011782 (A032741 (n + 1)).toNat

end

end A076413.P15081349839863249453

namespace A076413

/-- `A069626(1+n)-A011782(A032741(n+1))` -/
def P15081349839863249453.Spec : Prop :=
  ∀ n, P15081349839863249453.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P16565937672700426499

`A069626(n+1)-A000079(A070824(n+1))`
-/

namespace A076413.P16565937672700426499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069626 (n + 1) - A000079 (A070824 (n + 1)).toNat

end

end A076413.P16565937672700426499

namespace A076413

/-- `A069626(n+1)-A000079(A070824(n+1))` -/
def P16565937672700426499.Spec : Prop :=
  ∀ n, P16565937672700426499.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P3474586511575946785

`A069626(n+1)-A166444(A000005(n+1))`
-/

namespace A076413.P3474586511575946785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069626 (n + 1) - A166444 (A000005 (n + 1)).toNat

end

end A076413.P3474586511575946785

namespace A076413

/-- `A069626(n+1)-A166444(A000005(n+1))` -/
def P3474586511575946785.Spec : Prop :=
  ∀ n, P3474586511575946785.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P13308339245738241974

`A069626(n+1)-A100577(n+1)/A040000(n)`
-/

namespace A076413.P13308339245738241974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069626 (n + 1) : ℚ) - (A100577 (n + 1) : ℚ) / (A040000 n : ℚ)

end

end A076413.P13308339245738241974

namespace A076413

/-- `A069626(n+1)-A100577(n+1)/A040000(n)` -/
def P13308339245738241974.Spec : Prop :=
  ∀ n, P13308339245738241974.a n = (A076413 (n + 1) : ℚ)

end A076413

/-! ## A076413.P8370201480054400717

`A076078(n+1)%A100577(n+1)/A040000(n)`
-/

namespace A076413.P8370201480054400717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A076078 (n + 1)) (A100577 (n + 1)) : ℚ) / (A040000 n : ℚ)

end

end A076413.P8370201480054400717

namespace A076413

/-- `A076078(n+1)%A100577(n+1)/A040000(n)` -/
def P8370201480054400717.Spec : Prop :=
  ∀ n, P8370201480054400717.a n = (A076413 (n + 1) : ℚ)

end A076413

/-! ## A076413.P2791308406674629508

`∑{d}[A069626(n+1), A300725(#)]`
-/

namespace A076413.P2791308406674629508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069626 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300725 d

end

end A076413.P2791308406674629508

namespace A076413

/-- `∑{d}[A069626(n+1), A300725(#)]` -/
def P2791308406674629508.Spec : Prop :=
  ∀ n, P2791308406674629508.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P5600253497770360328

`A069626(n+1)-A000010(A100577(n+1))`
-/

namespace A076413.P5600253497770360328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069626 (n + 1) - A000010 (A100577 (n + 1)).toNat

end

end A076413.P5600253497770360328

namespace A076413

/-- `A069626(n+1)-A000010(A100577(n+1))` -/
def P5600253497770360328.Spec : Prop :=
  ∀ n, P5600253497770360328.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P9510622683471379762

`A053645(A069626(n+1))`
-/

namespace A076413.P9510622683471379762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A069626 (n + 1)).toNat

end

end A076413.P9510622683471379762

namespace A076413

/-- `A053645(A069626(n+1))` -/
def P9510622683471379762.Spec : Prop :=
  ∀ n, P9510622683471379762.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P16533380123656397282

`A164089(A076078(n+1))`
-/

namespace A076413.P16533380123656397282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164089 (A076078 (n + 1)).toNat

end

end A076413.P16533380123656397282

namespace A076413

/-- `A164089(A076078(n+1))` -/
def P16533380123656397282.Spec : Prop :=
  ∀ n, P16533380123656397282.a n = A076413 (n + 1)

end A076413

/-! ## A076413.P9916972628991687661

`A318670(A064988(n+1))-1`
-/

namespace A076413.P9916972628991687661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318670 (A064988 (n + 1)).toNat - 1

end

end A076413.P9916972628991687661

namespace A076413

/-- `A318670(A064988(n+1))-1` -/
def P9916972628991687661.Spec : Prop :=
  ∀ n, P9916972628991687661.a n = A076413 (n + 1)

end A076413

/-!
# A076423: Number of iterations of the mapping k -> abs(reverse(lpd(k))-reverse(gpf(k))) to reach zero, or -1 if zero is never reached. lpd(k) is the largest proper divisor and gpf(k) is the greatest prime factor of k.

The programs for A076423, there is no canonical definition to state claims against.
-/

/-! ## A076423.P13847938281631814121

`A075660(A075660(n+1)^A141248(n+1))`
-/

namespace A076423.P13847938281631814121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075660 (SequenceMachineLib.roundAway ((A075660 (n + 1) : ℚ) ^ (A141248 (n + 1) : ℤ))).toNat

end

end A076423.P13847938281631814121

/-! ## A076423.P9033520332474781663

`A075660((n+1)^A333901(n))`
-/

namespace A076423.P9033520332474781663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075660 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A333901 n : ℤ))).toNat

end

end A076423.P9033520332474781663

/-! ## A076423.P17407035090789176884

`A075660(n+1)-A086016(A204978(n+1))`
-/

namespace A076423.P17407035090789176884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075660 (n + 1) - A086016 (A204978 (n + 1)).toNat

end

end A076423.P17407035090789176884

/-! ## A076423.P7194642097217897693

`A330061(A075660(n+1)%A271269(2*(n+1)))`
-/

namespace A076423.P7194642097217897693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330061 (Int.tmod (A075660 (n + 1)) (A271269 (2 * (n + 1)))).toNat

end

end A076423.P7194642097217897693

/-! ## A076423.P17559679733566312025

`A075660((n+1)^A331461(n))`
-/

namespace A076423.P17559679733566312025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075660 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A331461 n : ℤ))).toNat

end

end A076423.P17559679733566312025

/-!
# A076429: Sum of numbers that cannot be written as t*p(n) + u*p(n+1) for nonnegative integers t, u, where p(n) is the n-th prime.

The programs for A076429, there is no canonical definition to state claims against.
-/

/-! ## A076429.P11027782785277262277

`A398557(A006094(n+1))/A220338(3*n+1)`
-/

namespace A076429.P11027782785277262277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A398557 (A006094 (n + 1)).toNat : ℚ) / (A220338 (3 * n + 1) : ℚ)

end

end A076429.P11027782785277262277

/-!
# A076431: Perfect powers for which the two closest perfect powers are smaller.

The programs for A076431, there is no canonical definition to state claims against.
-/

/-! ## A076431.P4021776099598485

`filter[A355062(n+3), A075897(#)]`
-/

namespace A076431.P4021776099598485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355062 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075897 (f1 j).toNat = 1) n)

end

end A076431.P4021776099598485

/-! ## A076431.P5366546035610823598

`A081676(A190339(n)+A052221(n+1))`
-/

namespace A076431.P5366546035610823598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (A190339 n + A052221 (n + 1)).toNat

end

end A076431.P5366546035610823598

/-!
# A076432: Perfect powers for which the three closest perfect powers are smaller.

The programs for A076432, there is no canonical definition to state claims against.
-/

/-! ## A076432.P16367855243674140803

`(1+A097056(n+1))²`
-/

namespace A076432.P16367855243674140803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A097056 (n + 1)) ^ 2

end

end A076432.P16367855243674140803

/-! ## A076432.P6127668050277725945

`ceil(sqrt(A117934(2*n+1)))²`
-/

namespace A076432.P6127668050277725945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A117934 (2 * n + 1) : ℝ)⌉ ^ 2

end

end A076432.P6127668050277725945

/-! ## A076432.P6913255013997241699

`(A124625(2*(n+3))+floor(sqrt(A117934(2*n+1))))²`
-/

namespace A076432.P6913255013997241699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A124625 (2 * (n + 3)) + Int.sqrt (A117934 (2 * n + 1))) ^ 2

end

end A076432.P6913255013997241699

/-! ## A076432.P5405287923907130097

`(A339748(3*n+5)+floor(sqrt(A117934(2*n+1))))²`
-/

namespace A076432.P5405287923907130097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A339748 (3 * n + 5) + Int.sqrt (A117934 (2 * n + 1))) ^ 2

end

end A076432.P5405287923907130097

/-!
# A076434: Number of weakly regular simple graphs on n nodes.

The programs for A076434, there is no canonical definition to state claims against.
-/

/-! ## A076434.P6182521658967524225

`A005176(n+1)-A076435(n+1)`
-/

namespace A076434.P6182521658967524225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005176 (n + 1) - A076435 (n + 1)

end

end A076434.P6182521658967524225

/-! ## A076434.P14004782145754705507

`A005176(n+1)-(A372917(n+1)+A337566(n+1))`
-/

namespace A076434.P14004782145754705507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005176 (n + 1) - (A372917 (n + 1) + A337566 (n + 1))

end

end A076434.P14004782145754705507

/-!
# A076435: Number of strongly regular simple graphs on n nodes.

The programs for A076435, there is no canonical definition to state claims against.
-/

/-! ## A076435.P11700424556149914085

`A088741(n+1)+A000005(n+1)-1`
-/

namespace A076435.P11700424556149914085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088741 (n + 1) + A000005 (n + 1) - 1

end

end A076435.P11700424556149914085

/-! ## A076435.P1540343819164285450

`A000005(n+1)+A088741(n+1)-1`
-/

namespace A076435.P1540343819164285450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A088741 (n + 1) - 1)

end

end A076435.P1540343819164285450

/-! ## A076435.P10693993731154911110

`A088741(n+1)+A023443(A000005(n+1))`
-/

namespace A076435.P10693993731154911110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088741 (n + 1) + A023443 (A000005 (n + 1)).toNat

end

end A076435.P10693993731154911110

/-! ## A076435.P13986411100268995736

`A023443(A088741(n+1)+A000005(n+1))`
-/

namespace A076435.P13986411100268995736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A088741 (n + 1) + A000005 (n + 1)).toNat

end

end A076435.P13986411100268995736

/-! ## A076435.P5604591643802915243

`A005176(n+1)-A076434(n+1)`
-/

namespace A076435.P5604591643802915243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005176 (n + 1) - A076434 (n + 1)

end

end A076435.P5604591643802915243

/-!
# A076436: Square board sizes for which the lights-out problem has a unique solution (counting solutions differing only by rotation and reflection as distinct).

The programs for A076436, there is no canonical definition to state claims against.
-/

/-! ## A076436.P8443661262751585246

`eq[0, A159257(n+1)]+1`
-/

namespace A076436.P8443661262751585246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A076436.P8443661262751585246

/-! ## A076436.P11170741287614524567

`lt[A159257(1+n), 1]+1`
-/

namespace A076436.P11170741287614524567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A076436.P11170741287614524567

/-! ## A076436.P66252213110906788

`comp[A117870(n+1)-1]+1`
-/

namespace A076436.P66252213110906788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117870 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A076436.P66252213110906788

/-! ## A076436.P17210599751948351188

`comp[A093614(1+n)-2]+1`
-/

namespace A076436.P17210599751948351188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093614 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A076436.P17210599751948351188

/-! ## A076436.P15906632253869345234

`record[(n+1)/A003188(A159257(n+1)+1)]`
-/

namespace A076436.P15906632253869345234
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A003188 (A159257 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076436.P15906632253869345234

/-! ## A076436.P4698877482112767345

`record[(n+1)/A000124(A159257(n+1)/2)]`
-/

namespace A076436.P4698877482112767345
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000124 (SequenceMachineLib.roundAway ((A159257 (n + 1) : ℚ) / 2)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076436.P4698877482112767345

/-! ## A076436.P18023183337314007035

`record[(n+1)/A179340(∑{digits}[A159257(n+1), #]+1)]`
-/

namespace A076436.P18023183337314007035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A179340 (((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076436.P18023183337314007035

/-! ## A076436.P16402628046807525606

`record[(n+1)/∑{digits}[A159257(n+1), A214238(#+1)]]`
-/

namespace A076436.P16402628046807525606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => A214238 (x + 1)).sum : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076436.P16402628046807525606

/-! ## A076436.P11514185023836782746

`record[(n+1)/A000213(A159257(n+1)+1)]`
-/

namespace A076436.P11514185023836782746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000213 (A159257 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076436.P11514185023836782746

/-! ## A076436.P12658038488752888781

`eq[1, A075462(n+1)]+1`
-/

namespace A076436.P12658038488752888781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075462 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A076436.P12658038488752888781

/-!
# A076437: Square board sizes for which the lights out problem has a unique solution (counting solutions differing only by rotation and reflection as equivalent).

The programs for A076437, there is no canonical definition to state claims against.
-/

/-! ## A076437.P7398047531324980781

`eq[1, A075463(n+1)]+1`
-/

namespace A076437.P7398047531324980781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075463 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A076437.P7398047531324980781

/-! ## A076437.P1254741570868658896

`lt[A159257(1+n), 3]+1`
-/

namespace A076437.P1254741570868658896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159257 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A076437.P1254741570868658896

/-! ## A076437.P12843909704805409515

`eq[n, lcm(n, A075462(n+1))]+1`
-/

namespace A076437.P12843909704805409515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A075462 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A076437.P12843909704805409515

/-! ## A076437.P17865540629825650619

`record[A000027(n+1)/A075463(n+1)]`
-/

namespace A076437.P17865540629825650619
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A075463 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076437.P17865540629825650619

/-! ## A076437.P13852138584927113799

`eq[1, A046073(A159257(n+1)+1)]+1`
-/

namespace A076437.P13852138584927113799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046073 (A159257 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A076437.P13852138584927113799

/-! ## A076437.P9459045635282946934

`record[(n+1)/A328301(A159257(n+1)+1)]`
-/

namespace A076437.P9459045635282946934
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A328301 (A159257 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076437.P9459045635282946934

/-! ## A076437.P17274161116300593190

`record[(n+1)/A214238(A159257(n+1)/2+1)]`
-/

namespace A076437.P17274161116300593190
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A214238 (SequenceMachineLib.roundAway ((A159257 (n + 1) : ℚ) / 2 + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076437.P17274161116300593190

/-!
# A076438: Numbers k which appear to have a unique representation as the difference of two perfect powers; that is, there is only one solution to Pillai's equation a^x - b^y = k, with a > 0, b > 0, x > 1, y > 1.

The programs for A076438, there is no canonical definition to state claims against.
-/

/-! ## A076438.P7937581713172864718

`∪[A076439(n+1), A076440(n+1)]`
-/

namespace A076438.P7937581713172864718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076439 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076440 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076438.P7937581713172864718

/-! ## A076438.P16107064066773367838

`eq[1, A076427(n+1)]+1`
-/

namespace A076438.P16107064066773367838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076427 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A076438.P16107064066773367838

/-! ## A076438.P2126958671888103607

`eq[A054977(n), A076427(A028310(n))]`
-/

namespace A076438.P2126958671888103607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076427 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A076438.P2126958671888103607

/-! ## A076438.P10077974629443346570

`eq[A057427(n), A076427(A028310(n))]`
-/

namespace A076438.P10077974629443346570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076427 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A076438.P10077974629443346570

/-!
# A076439: Numbers k which appear to have a unique representation as the difference of two perfect powers where those powers are both 2; that is, there is only one solution to Pillai's equation a^x - b^y = k, with a > 0, b > 0, x > 1, y > 1 and that solution has x = y = 2.

The programs for A076439, there is no canonical definition to state claims against.
-/

/-! ## A076439.P6365240823911568805

`filter[A076438(n+2), A035263(#)]`
-/

namespace A076439.P6365240823911568805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A076439.P6365240823911568805

/-! ## A076439.P5510297477968235262

`filter[A076438(n+2), A104106(#)]`
-/

namespace A076439.P5510297477968235262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A104106 (f1 j).toNat = 1) n)

end

end A076439.P5510297477968235262

/-! ## A076439.P16929205925310548072

`filter[A076438(n+2), A152822(#)]`
-/

namespace A076439.P16929205925310548072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A076439.P16929205925310548072

/-! ## A076439.P5943859463906407194

`filter[A076438(n+2), A187074(#)]`
-/

namespace A076439.P5943859463906407194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A187074 (f1 j).toNat = 1) n)

end

end A076439.P5943859463906407194

/-! ## A076439.P1394924870471386912

`filter[A076438(n+2), A209198(#)]`
-/

namespace A076439.P1394924870471386912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209198 (f1 j).toNat = 1) n)

end

end A076439.P1394924870471386912

/-!
# A076440: Numbers k which appear to have a unique representation as the difference of two perfect powers where one of those powers is odd; that is, there is only one solution to Pillai's equation a^x - b^y = k, with a > 0, b > 0, x > 1, y > 1 and that solution has odd x or odd y (or both odd).

The programs for A076440, there is no canonical definition to state claims against.
-/

/-! ## A076440.P2477195400404385133

`filter[A076438(n+1), A391844(#)]`
-/

namespace A076440.P2477195400404385133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391844 (f1 j).toNat = 1) n)

end

end A076440.P2477195400404385133

/-! ## A076440.P12458755129094845531

`∩[A076438(n+1), A111284(n+1)]`
-/

namespace A076440.P12458755129094845531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076440.P12458755129094845531

/-! ## A076440.P11064219924471206273

`∩[A076438(n+1), A139544(n+1)]`
-/

namespace A076440.P11064219924471206273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076440.P11064219924471206273

/-! ## A076440.P15930020112195397060

`∩[A076438(n+1), A391845(n+1)]`
-/

namespace A076440.P15930020112195397060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391845 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076440.P15930020112195397060

/-! ## A076440.P9810685901429260301

`∩[A076438(n+1), A399378(n+1)]`
-/

namespace A076440.P9810685901429260301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399378 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076440.P9810685901429260301

/-!
# A076441: Let u(1) = u(2) = u(3) = 1; u(n) = sign(u(n-1)-u(n-2))*u(n-3), then a(n) = 1+u(n).

The programs for A076441, the canonical program `A076441.P10633455028419172154` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076441 has offset 1).

The definition of A076441 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076441.P10633455028419172154

`(dr(2*n)!+2*n+1)%3`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076441

/-- `(dr(2*n)!+2*n+1)%3` -/
def P10633455028419172154.Spec : Prop :=
  ∀ n, (P10633455028419172154.a n : ℤ) = A076441 (n + 1)

theorem P10633455028419172154.correct : P10633455028419172154.Spec := by
  intro n
  simp only [A076441, Nat.add_sub_cancel]

end A076441

/-!
# A076442: Odd-digit perfect powers.

The programs for A076442, there is no canonical definition to state claims against.
-/

/-! ## A076442.P8285161758328116877

`A110449(2*n+1)^A020639(A110430(n))`
-/

namespace A076442.P8285161758328116877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110449 (2 * n + 1) : ℚ) ^ (A020639 (A110430 n).toNat : ℤ)

end

end A076442.P8285161758328116877

/-!
# A076444: Smallest powerful number (definition 1) such that a(n)+n is also powerful.

The programs for A076444, there is no canonical definition to state claims against.
-/

/-! ## A076444.P7123757670807394334

`A103952(n+1)-(1+n)`
-/

namespace A076444.P7123757670807394334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103952 (n + 1) - (1 + n : ℤ)

end

end A076444.P7123757670807394334

/-! ## A076444.P14461001534268249130

`abs(2*n-(n-1)-A103952(2*n-(n-1)))`
-/

namespace A076444.P14461001534268249130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - ((n : ℤ) - 1) - A103952 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat|

end

end A076444.P14461001534268249130

/-! ## A076444.P3319658278509680606

`A103952(A029579(2*n))-1-n`
-/

namespace A076444.P3319658278509680606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103952 (A029579 (2 * n)).toNat - 1 - (n : ℤ)

end

end A076444.P3319658278509680606

/-! ## A076444.P1067687741589878667

`(A103954(n+1)+A103952(n+1))%A103955(n+1)`
-/

namespace A076444.P1067687741589878667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103954 (n + 1) + A103952 (n + 1)) (A103955 (n + 1))

end

end A076444.P1067687741589878667

/-! ## A076444.P17084291440955023605

`A196838(A091823(n+1))+A103952(n+1)`
-/

namespace A076444.P17084291440955023605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196838 (A091823 (n + 1)).toNat + A103952 (n + 1)

end

end A076444.P17084291440955023605

/-!
# A076445: The smaller of a pair of powerful numbers (A001694) that differ by 2.

The programs for A076445, there is no canonical definition to state claims against.
-/

/-! ## A076445.P10402526481980312652

`A365983(n+1)-1`
-/

namespace A076445.P10402526481980312652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365983 (n + 1) - 1

end

end A076445.P10402526481980312652

/-!
# A076446: Differences of consecutive powerful numbers (definition 1).

The programs for A076446, there is no canonical definition to state claims against.
-/

/-! ## A076446.P4826332651307604426

`A001694(n+2)-A001694(n+1)`
-/

namespace A076446.P4826332651307604426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 2) - A001694 (n + 1)

end

end A076446.P4826332651307604426

/-! ## A076446.P7669266067120519026

`Δ[∪[A001597(n+1), A216426(n+1)]]`
-/

namespace A076446.P7669266067120519026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216426 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P7669266067120519026

/-! ## A076446.P8029769992879585248

`Δ[∪[A001597(n+1), A216427(n+1)]]`
-/

namespace A076446.P8029769992879585248
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216427 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P8029769992879585248

/-! ## A076446.P6567416500364826929

`Δ[A001694(1+n)]`
-/

namespace A076446.P6567416500364826929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P6567416500364826929

/-! ## A076446.P2062695803571148462

`Δ[A224866(1+n)]`
-/

namespace A076446.P2062695803571148462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224866 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P2062695803571148462

/-! ## A076446.P16444452215373156673

`Δ[sqrt(A374291(1+n))]`
-/

namespace A076446.P16444452215373156673
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A374291 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P16444452215373156673

/-! ## A076446.P4818533083374906358

`A224866(n+2)-A224866(n+1)`
-/

namespace A076446.P4818533083374906358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224866 (n + 2) - A224866 (n + 1)

end

end A076446.P4818533083374906358

/-! ## A076446.P7686093598081472299

`Δ[A084371(n+1)*A306458(n+1)]`
-/

namespace A076446.P7686093598081472299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084371 (n + 1) * A306458 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P7686093598081472299

/-! ## A076446.P15971438499960548391

`Δ[A064549(A306458(n+1))]`
-/

namespace A076446.P15971438499960548391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064549 (A306458 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P15971438499960548391

/-! ## A076446.P16948473293207358328

`Δ[eq[1, A055231(n+1)]]`
-/

namespace A076446.P16948473293207358328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P16948473293207358328

/-! ## A076446.P5953997904951804005

`Δ[lt[n, A183097(n+1)]]`
-/

namespace A076446.P5953997904951804005
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183097 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P5953997904951804005

/-! ## A076446.P7616785336472583474

`Δ[record[A057521(n+1)]]`
-/

namespace A076446.P7616785336472583474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P7616785336472583474

/-! ## A076446.P6820136315769505126

`Δ[eq[0, A056169(n+1)]]`
-/

namespace A076446.P6820136315769505126
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056169 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P6820136315769505126

/-! ## A076446.P14740570947503407248

`Δ[eq[1, A134193(n+1)]]`
-/

namespace A076446.P14740570947503407248
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134193 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P14740570947503407248

/-! ## A076446.P6466677685156882312

`Δ[lt[0, A188585(n+1)]]`
-/

namespace A076446.P6466677685156882312
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188585 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P6466677685156882312

/-! ## A076446.P13097410039328675155

`Δ[lt[0, A332712(n+1)]]`
-/

namespace A076446.P13097410039328675155
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332712 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P13097410039328675155

/-! ## A076446.P5711017359742197609

`runs[A217038(n+2)]`
-/

namespace A076446.P5711017359742197609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217038 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A076446.P5711017359742197609

/-! ## A076446.P5246193346938952338

`Δ[fp[A217038(n+1)]]`
-/

namespace A076446.P5246193346938952338
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217038 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076446.P5246193346938952338

/-! ## A076446.P16213873612958449005

`Δ[record[A379545(n+1)]]`
-/

namespace A076446.P16213873612958449005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379545 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A076446.P16213873612958449005

/-!
# A076447: Let v(1)=v(2)=v(3)=1, v(n)=(-1)^n*sign(v(n-1)-v(n-2))*v(n-3), then a(n) =1+v(n).

The programs for A076447, there is no canonical definition to state claims against.
-/

/-! ## A076447.P6622953617938987809

`A076451(A004482(n)+n)`
-/

namespace A076447.P6622953617938987809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076451 (A004482 n + (n : ℤ)).toNat

end

end A076447.P6622953617938987809

/-!
# A076448: Numbers one more than a power of 2 which are the sum of n consecutive numbers one more than a power of 2.

The programs for A076448, the canonical program `A076448.P10962156617657268878` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076448 has offset 2).

The definition of A076448 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076448.P10962156617657268878

`2^(2^n+n+2-1)+1`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076448

/-- `2^(2^n+n+2-1)+1` -/
def P10962156617657268878.Spec : Prop :=
  ∀ n, P10962156617657268878.a n = (A076448 (n + 2) : ℚ)

end A076448

/-! ## A076448.P8625748913619243727

`or(1, 2^∑[a(n-1)-(1-a(n-1))])` with `a(0)=2, a(1)=2`
-/

namespace A076448.P8625748913619243727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)))

end

end A076448.P8625748913619243727

namespace A076448

/-- `or(1, 2^∑[a(n-1)-(1-a(n-1))])` -/
def P8625748913619243727.Spec : Prop :=
  ∀ n, P8625748913619243727.a n = A076448 (n + 2)

end A076448

/-! ## A076448.P15582289484019517973

`xor(1, 2^∑[a(n-1)-(1-a(n-1))])` with `a(0)=2, a(1)=2`
-/

namespace A076448.P15582289484019517973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)))

end

end A076448.P15582289484019517973

namespace A076448

/-- `xor(1, 2^∑[a(n-1)-(1-a(n-1))])` -/
def P15582289484019517973.Spec : Prop :=
  ∀ n, P15582289484019517973.a n = A076448 (n + 2)

end A076448

/-! ## A076448.P8919716672149253593

`A000337(2^n+1)`
-/

namespace A076448.P8919716672149253593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 (2 ^ n + 1)

end

end A076448.P8919716672149253593

namespace A076448

/-- `A000337(2^n+1)` -/
def P8919716672149253593.Spec : Prop :=
  ∀ n, P8919716672149253593.a n = A076448 (n + 2)

end A076448

/-! ## A076448.P12521671601274369980

`A000051(A005126(n))`
-/

namespace A076448.P12521671601274369980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (A005126 n).toNat

end

end A076448.P12521671601274369980

namespace A076448

/-- `A000051(A005126(n))` -/
def P12521671601274369980.Spec : Prop :=
  ∀ n, P12521671601274369980.a n = A076448 (n + 2)

end A076448

/-!
# A076449: Least number whose digits can be used to form exactly n different primes (not necessarily using all digits).

The programs for A076449, there is no canonical definition to state claims against.
-/

/-! ## A076449.P16330840474351799945

`fo[A039993(n+1)]+1`
-/

namespace A076449.P16330840474351799945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039993 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A076449.P16330840474351799945

/-! ## A076449.P11269062957877950597

`A025673(A303861(n+4))+A007598(n)`
-/

namespace A076449.P11269062957877950597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025673 (A303861 (n + 4)).toNat + A007598 n

end

end A076449.P11269062957877950597

/-!
# A076450: Natural sculptures.

The programs for A076450, there is no canonical definition to state claims against.
-/

/-! ## A076450.P6501220764959685528

`∑[A076500(floor(acot(n)+n))]`
-/

namespace A076450.P6501220764959685528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076500 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076450.P6501220764959685528

/-! ## A076450.P11800279716087168546

`∑[A076500(n^floor(atan(n)))]`
-/

namespace A076450.P11800279716087168546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076500 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076450.P11800279716087168546

/-! ## A076450.P15382752907240236790

`A076500(n)+a(n-1)` with `a(0)=1`
-/

namespace A076450.P15382752907240236790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076500 n + a (n - 1)

end

end A076450.P15382752907240236790

/-! ## A076450.P3295665653914800466

`∑[A076500(round(sqrt(n²+1)))]`
-/

namespace A076450.P3295665653914800466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076500 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076450.P3295665653914800466

/-! ## A076450.P13569867636066134682

`∑[A076500(n+1)]+1-A076500(n+1)`
-/

namespace A076450.P13569867636066134682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A076500 (n + 1))

end

end A076450.P13569867636066134682

/-!
# A076451: Let w(1)=w(2)=w(3)=1, w(n) = (-1)^floor(n/2)*sign(w(n-1)-w(n-2))*w(n-3), then a(n) = 1+w(n).

The programs for A076451, there is no canonical definition to state claims against.
-/

/-! ## A076451.P10729431717128784081

`A284620(7*A299259(n))`
-/

namespace A076451.P10729431717128784081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284620 (7 * A299259 n).toNat

end

end A076451.P10729431717128784081

/-!
# A076452: a(n+2) = abs(a(n+1)) - a(n), a(0)=0, a(1)=1.

The programs for A076452, the canonical program `A076452.P10690128447989856146` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076452 has offset 0).

The definition of A076452 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076452.P10690128447989856146

`abs(a(n-1))-a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076452

/-- `abs(a(n-1))-a(n-2)` -/
def P10690128447989856146.Spec : Prop :=
  ∀ n, P10690128447989856146.a n = A076452 n

theorem P10690128447989856146.correct : P10690128447989856146.Spec := by
  intro n
  simp only [A076452]

end A076452

/-!
# A076453: a(n+2) = abs(a(n+1)) - a(n), a(0)=1, a(1)=0.

The programs for A076453, the canonical program `A076453.P9006249133682495268` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076453 has offset 0).

The definition of A076453 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076453.P9006249133682495268

`ogf((1-x^2+x^3+2x^4+x^5-x^6+x^8)/(1-x^9))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076453

/-- `ogf((1-x^2+x^3+2x^4+x^5-x^6+x^8)/(1-x^9))` -/
def P9006249133682495268.Spec : Prop :=
  ∀ n, P9006249133682495268.a n = A076453 n

theorem P9006249133682495268.correct : P9006249133682495268.Spec := by
  intro n
  simp only [A076453]

end A076453

/-!
# A076454: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly one way.

The programs for A076454, the canonical program `A076454.P16844295546395959144` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076454 has offset 1).

The definition of A076454 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076454.P7302317801324523885

`ogf((1+16x+7x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A076454.P7302317801324523885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 16, 7] [1, -5, 10, -10, 5, -1] n

end

end A076454.P7302317801324523885

namespace A076454

/-- `ogf((1+16x+7x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7302317801324523885.Spec : Prop :=
  ∀ n, P7302317801324523885.a n = A076454 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7302317801324523885.correct : P7302317801324523885.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076454, Nat.add_sub_cancel, A076454.P7302317801324523885.a, A076454.P16844295546395959144.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A076454

/-! ## A076454.P17184906874826895348

`(n+1)*(n+2)*(2*(n+1)²-1)/2`
-/

namespace A076454.P17184906874826895348
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((2 * (n + 1) ^ 2 : ℤ) - 1) : ℚ) / 2

end

end A076454.P17184906874826895348

namespace A076454

/-- `(n+1)*(n+2)*(2*(n+1)²-1)/2` -/
def P17184906874826895348.Spec : Prop :=
  ∀ n, P17184906874826895348.a n = (A076454 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17184906874826895348.correct : P17184906874826895348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A076454, Nat.add_sub_cancel, A076454.P17184906874826895348.a, A076454.P16844295546395959144.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A076454, Nat.add_sub_cancel, A076454.P17184906874826895348.a, A076454.P16844295546395959144.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A076454

/-! ## A076454.P16844295546395959144

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=21, a(2)=102, a(3)=310, a(4)=735`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076454

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P16844295546395959144.Spec : Prop :=
  ∀ n, P16844295546395959144.a n = A076454 (n + 1)

theorem P16844295546395959144.correct : P16844295546395959144.Spec := by
  intro n
  simp only [A076454, Nat.add_sub_cancel]

end A076454

/-! ## A076454.P3249879116144708440

`∑[∑[∑[a(n-1)+24]]]` with `a(0)=1, a(1)=18`
-/

namespace A076454.P3249879116144708440
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 18] fun n f3 =>
  f3 (n - 1) + 24

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P3249879116144708440

namespace A076454

/-- `∑[∑[∑[a(n-1)+24]]]` -/
def P3249879116144708440.Spec : Prop :=
  ∀ n, (P3249879116144708440.a n : ℤ) = A076454 (n + 1)

end A076454

/-! ## A076454.P18178601155604201815

`∑[or(1, 4*n)*(n+1)²]`
-/

namespace A076454.P18178601155604201815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * n) * (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P18178601155604201815

namespace A076454

/-- `∑[or(1, 4*n)*(n+1)²]` -/
def P18178601155604201815.Spec : Prop :=
  ∀ n, (P18178601155604201815.a n : ℤ) = A076454 (n + 1)

end A076454

/-! ## A076454.P11041852940392364892

`∑[xor(1, 4*n)*(n+1)²]`
-/

namespace A076454.P11041852940392364892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * n) * (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P11041852940392364892

namespace A076454

/-- `∑[xor(1, 4*n)*(n+1)²]` -/
def P11041852940392364892.Spec : Prop :=
  ∀ n, (P11041852940392364892.a n : ℤ) = A076454 (n + 1)

end A076454

/-! ## A076454.P14618440994011367551

`∑[record[(1-n)²]*(4*n+1)]`
-/

namespace A076454.P14618440994011367551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * (4 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P14618440994011367551

namespace A076454

/-- `∑[record[(1-n)²]*(4*n+1)]` -/
def P14618440994011367551.Spec : Prop :=
  ∀ n, P14618440994011367551.a n = A076454 (n + 1)

end A076454

/-! ## A076454.P3528509716773816461

`lcm(1-∑[4*n+2], ∑[n+1])`
-/

namespace A076454.P3528509716773816461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A076454.P3528509716773816461

namespace A076454

/-- `lcm(1-∑[4*n+2], ∑[n+1])` -/
def P3528509716773816461.Spec : Prop :=
  ∀ n, (P3528509716773816461.a n : ℤ) = A076454 (n + 1)

end A076454

/-! ## A076454.P8767329489267814433

`(n+2)*Δ[C(∑[2*n], 2)]/2`
-/

namespace A076454.P8767329489267814433
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 2

end

end A076454.P8767329489267814433

namespace A076454

/-- `(n+2)*Δ[C(∑[2*n], 2)]/2` -/
def P8767329489267814433.Spec : Prop :=
  ∀ n, P8767329489267814433.a n = (A076454 (n + 1) : ℚ)

end A076454

/-! ## A076454.P5443247521770616041

`lcm(n+2, (n+1)^3)-∑[n+1]`
-/

namespace A076454.P5443247521770616041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 2) ((n + 1) ^ 3) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A076454.P5443247521770616041

namespace A076454

/-- `lcm(n+2, (n+1)^3)-∑[n+1]` -/
def P5443247521770616041.Spec : Prop :=
  ∀ n, P5443247521770616041.a n = A076454 (n + 1)

end A076454

/-! ## A076454.P503515102466903220

`((n+2)*2*n+1)*C(n+2, 2)`
-/

namespace A076454.P503515102466903220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (2 * n) + 1) * Nat.choose (n + 2) 2

end

end A076454.P503515102466903220

namespace A076454

/-- `((n+2)*2*n+1)*C(n+2, 2)` -/
def P503515102466903220.Spec : Prop :=
  ∀ n, (P503515102466903220.a n : ℤ) = A076454 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P503515102466903220.correct : P503515102466903220.Spec := by
  sequence_tactic Tactics.keepers_merged [A076454] [A076454.P503515102466903220.a, A076454.P16844295546395959144.a] []

end A076454

/-! ## A076454.P8001245643957506428

`a(n-1)+((2*n+1)²+n)*(n+1)` with `a(0)=1`
-/

namespace A076454.P8001245643957506428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((2 * n + 1) ^ 2 + n) * (n + 1)

end

end A076454.P8001245643957506428

namespace A076454

/-- `a(n-1)+((2*n+1)²+n)*(n+1)` -/
def P8001245643957506428.Spec : Prop :=
  ∀ n, (P8001245643957506428.a n : ℤ) = A076454 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8001245643957506428.correct : P8001245643957506428.Spec := by
  sequence_tactic Tactics.keepers_merged [A076454] [A076454.P8001245643957506428.a, A076454.P16844295546395959144.a] []

end A076454

/-! ## A076454.P13706719407130081946

`∑[A103532(n)]`
-/

namespace A076454.P13706719407130081946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103532 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P13706719407130081946

namespace A076454

/-- `∑[A103532(n)]` -/
def P13706719407130081946.Spec : Prop :=
  ∀ n, P13706719407130081946.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13706719407130081946.correct : P13706719407130081946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P13706719407130081946.f1, A076454.P13706719407130081946.a, A076454.P16844295546395959144.a] [A103532, A103532.P17143324640364294921.a]

end A076454

/-! ## A076454.P15799010245717298735

`∑[(n+1)²*A016813(n)]`
-/

namespace A076454.P15799010245717298735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076454.P15799010245717298735

namespace A076454

/-- `∑[(n+1)²*A016813(n)]` -/
def P15799010245717298735.Spec : Prop :=
  ∀ n, P15799010245717298735.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15799010245717298735.correct : P15799010245717298735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P15799010245717298735.f1, A076454.P15799010245717298735.a, A076454.P16844295546395959144.a] [A016813, A016813.P15626904835145642280.a]

end A076454

/-! ## A076454.P4213806498041044462

`A047929(n+2)+∑[n+1]`
-/

namespace A076454.P4213806498041044462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047929 (n + 2) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A076454.P4213806498041044462

namespace A076454

/-- `A047929(n+2)+∑[n+1]` -/
def P4213806498041044462.Spec : Prop :=
  ∀ n, P4213806498041044462.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4213806498041044462.correct : P4213806498041044462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P4213806498041044462.f1, A076454.P4213806498041044462.a, A076454.P16844295546395959144.a] [A047929, A047929.P7245489293496150331.a]

end A076454

/-! ## A076454.P16309936978096495081

`∑[n+1]*A056220(n+1)`
-/

namespace A076454.P16309936978096495081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A056220 (n + 1)

end

end A076454.P16309936978096495081

namespace A076454

/-- `∑[n+1]*A056220(n+1)` -/
def P16309936978096495081.Spec : Prop :=
  ∀ n, P16309936978096495081.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16309936978096495081.correct : P16309936978096495081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P16309936978096495081.f1, A076454.P16309936978096495081.a, A076454.P16844295546395959144.a] [A056220, A056220.P5045014962229294692.a]

end A076454

/-! ## A076454.P12624563523971700651

`A179824(n+2)-∑[n+1]`
-/

namespace A076454.P12624563523971700651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179824 (n + 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A076454.P12624563523971700651

namespace A076454

/-- `A179824(n+2)-∑[n+1]` -/
def P12624563523971700651.Spec : Prop :=
  ∀ n, P12624563523971700651.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12624563523971700651.correct : P12624563523971700651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P12624563523971700651.f1, A076454.P12624563523971700651.a, A076454.P16844295546395959144.a] [A179824, A179824.P9800426675404932041.a]

end A076454

/-! ## A076454.P4029202166528084853

`A277977(n+1)+n²+n`
-/

namespace A076454.P4029202166528084853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277977 (n + 1) + (n ^ 2 + n : ℤ)

end

end A076454.P4029202166528084853

namespace A076454

/-- `A277977(n+1)+n²+n` -/
def P4029202166528084853.Spec : Prop :=
  ∀ n, P4029202166528084853.a n = A076454 (n + 1)

end A076454

/-! ## A076454.P15631321917945592059

`∑[A131464(n+1)]-(n+1)²`
-/

namespace A076454.P15631321917945592059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131464 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A076454.P15631321917945592059

namespace A076454

/-- `∑[A131464(n+1)]-(n+1)²` -/
def P15631321917945592059.Spec : Prop :=
  ∀ n, P15631321917945592059.a n = A076454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15631321917945592059.correct : P15631321917945592059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076454] [A076454.P15631321917945592059.f1, A076454.P15631321917945592059.a, A076454.P16844295546395959144.a] [A131464, A131464.P8425244943263735191.a]

end A076454

/-! ## A076454.P12087129390718935900

`A126274(n)+A033487(n)`
-/

namespace A076454.P12087129390718935900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126274 n + A033487 n

end

end A076454.P12087129390718935900

namespace A076454

/-- `A126274(n)+A033487(n)` -/
def P12087129390718935900.Spec : Prop :=
  ∀ n, P12087129390718935900.a n = A076454 (n + 1)

end A076454

/-!
# A076455: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly two ways.

The programs for A076455, the canonical program `A076455.P12102380588121986845` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076455 has offset 1).

The definition of A076455 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076455.P12102380588121986845

`ogf((5+32x+11x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076455

/-- `ogf((5+32x+11x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12102380588121986845.Spec : Prop :=
  ∀ n, P12102380588121986845.a n = A076455 (n + 1)

theorem P12102380588121986845.correct : P12102380588121986845.Spec := by
  intro n
  simp only [A076455, Nat.add_sub_cancel]

end A076455

/-! ## A076455.P14203828065982327920

`(n+1)*(n+2)*(4*(n+1)²+2*(n+1)-1)/2`
-/

namespace A076455.P14203828065982327920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((4 * (n + 1) ^ 2 + 2 * (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A076455.P14203828065982327920

namespace A076455

/-- `(n+1)*(n+2)*(4*(n+1)²+2*(n+1)-1)/2` -/
def P14203828065982327920.Spec : Prop :=
  ∀ n, P14203828065982327920.a n = (A076455 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14203828065982327920.correct : P14203828065982327920.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P14203828065982327920.a, A076455.P12102380588121986845.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076455

/-! ## A076455.P18164540691923239281

`∑[(record[lcm(4, n+1)]+1)*(n+1)²]`
-/

namespace A076455.P18164540691923239281
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1) * (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076455.P18164540691923239281

namespace A076455

/-- `∑[(record[lcm(4, n+1)]+1)*(n+1)²]` -/
def P18164540691923239281.Spec : Prop :=
  ∀ n, (P18164540691923239281.a n : ℤ) = A076455 (n + 1)

end A076455

/-! ## A076455.P3092284493005017581

`lcm((2*(n+1))²+2*n+1, ∑[n+1])`
-/

namespace A076455.P3092284493005017581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((2 * (n + 1)) ^ 2 + (2 * n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A076455.P3092284493005017581

namespace A076455

/-- `lcm((2*(n+1))²+2*n+1, ∑[n+1])` -/
def P3092284493005017581.Spec : Prop :=
  ∀ n, (P3092284493005017581.a n : ℤ) = A076455 (n + 1)

end A076455

/-! ## A076455.P7888393168710525088

`∑[A192418(n+1)+(n+1)²]`
-/

namespace A076455.P7888393168710525088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192418 (n + 1) + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076455.P7888393168710525088

namespace A076455

/-- `∑[A192418(n+1)+(n+1)²]` -/
def P7888393168710525088.Spec : Prop :=
  ∀ n, P7888393168710525088.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7888393168710525088.correct : P7888393168710525088.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P7888393168710525088.f1, A076455.P7888393168710525088.a, A076455.P12102380588121986845.a, A192418, A192418.P8311162932736270715.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P12571594985796873594

`∑[(n+1)²*A004770(n+1)]`
-/

namespace A076455.P12571594985796873594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A004770 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076455.P12571594985796873594

namespace A076455

/-- `∑[(n+1)²*A004770(n+1)]` -/
def P12571594985796873594.Spec : Prop :=
  ∀ n, P12571594985796873594.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12571594985796873594.correct : P12571594985796873594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P12571594985796873594.f1, A076455.P12571594985796873594.a, A076455.P12102380588121986845.a] [A004770, A004770.P3348596714663788795.a]

end A076455

/-! ## A076455.P16718503970933730422

`A100431(n)-A213846(n+1)`
-/

namespace A076455.P16718503970933730422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100431 n - A213846 (n + 1)

end

end A076455.P16718503970933730422

namespace A076455

/-- `A100431(n)-A213846(n+1)` -/
def P16718503970933730422.Spec : Prop :=
  ∀ n, P16718503970933730422.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16718503970933730422.correct : P16718503970933730422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P16718503970933730422.a, A076455.P12102380588121986845.a, A100431, A100431.P4449415533501023870.a, A213846, A213846.P9041814214144909153.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [8, 40, 16] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P11324540063186557043

`A247112(n+1)-A014105(n+1)`
-/

namespace A076455.P11324540063186557043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247112 (n + 1) - A014105 (n + 1)

end

end A076455.P11324540063186557043

namespace A076455

/-- `A247112(n+1)-A014105(n+1)` -/
def P11324540063186557043.Spec : Prop :=
  ∀ n, P11324540063186557043.a n = A076455 (n + 1)

end A076455

/-! ## A076455.P7323760811596555272

`2*A076456(n+1)-A076457(n+1)`
-/

namespace A076455.P7323760811596555272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076456 (n + 1) - A076457 (n + 1)

end

end A076455.P7323760811596555272

namespace A076455

/-- `2*A076456(n+1)-A076457(n+1)` -/
def P7323760811596555272.Spec : Prop :=
  ∀ n, P7323760811596555272.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7323760811596555272.correct : P7323760811596555272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P7323760811596555272.a, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P7564419076742492401

`A100431(n)-(A098077(n+1)+A000217(n+1))`
-/

namespace A076455.P7564419076742492401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100431 n - (A098077 (n + 1) + A000217 (n + 1))

end

end A076455.P7564419076742492401

namespace A076455

/-- `A100431(n)-(A098077(n+1)+A000217(n+1))` -/
def P7564419076742492401.Spec : Prop :=
  ∀ n, P7564419076742492401.a n = A076455 (n + 1)

end A076455

/-! ## A076455.P1758182843622289687

`A076454(n+1)+A076457(n+1)-A076456(n+1)`
-/

namespace A076455.P1758182843622289687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (A076457 (n + 1) - A076456 (n + 1))

end

end A076455.P1758182843622289687

namespace A076455

/-- `A076454(n+1)+A076457(n+1)-A076456(n+1)` -/
def P1758182843622289687.Spec : Prop :=
  ∀ n, P1758182843622289687.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1758182843622289687.correct : P1758182843622289687.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P1758182843622289687.a, A076455.P12102380588121986845.a, A076454, A076454.P16844295546395959144.a, A076456, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P3091893920592750342

`A076454(n+1)+A076458(n+1)-A076457(n+1)`
-/

namespace A076455.P3091893920592750342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (A076458 (n + 1) - A076457 (n + 1))

end

end A076455.P3091893920592750342

namespace A076455

/-- `A076454(n+1)+A076458(n+1)-A076457(n+1)` -/
def P3091893920592750342.Spec : Prop :=
  ∀ n, P3091893920592750342.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3091893920592750342.correct : P3091893920592750342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P3091893920592750342.a, A076455.P12102380588121986845.a, A076454, A076454.P16844295546395959144.a, A076457, A076457.P17032843261494507421.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P12618836484035476916

`A076456(n+1)+A076457(n+1)-A076458(n+1)`
-/

namespace A076455.P12618836484035476916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076456 (n + 1) + (A076457 (n + 1) - A076458 (n + 1))

end

end A076455.P12618836484035476916

namespace A076455

/-- `A076456(n+1)+A076457(n+1)-A076458(n+1)` -/
def P12618836484035476916.Spec : Prop :=
  ∀ n, P12618836484035476916.a n = A076455 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12618836484035476916.correct : P12618836484035476916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076455, Nat.add_sub_cancel, A076455.P12618836484035476916.a, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076455

/-! ## A076455.P9077858903219585266

`(A056220(n+1)+A046092(n+1))*A000217(n+1)`
-/

namespace A076455.P9077858903219585266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056220 (n + 1) + A046092 (n + 1)) * A000217 (n + 1)

end

end A076455.P9077858903219585266

namespace A076455

/-- `(A056220(n+1)+A046092(n+1))*A000217(n+1)` -/
def P9077858903219585266.Spec : Prop :=
  ∀ n, P9077858903219585266.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9077858903219585266.correct : P9077858903219585266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P9077858903219585266.a, A076455.P12102380588121986845.a] [A000217, A000217.P10269402890581615239.a, A046092, A046092.P16411658895297056450.a, A056220, A056220.P5045014962229294692.a]

end A076455

/-! ## A076455.P7527429222816487957

`∑[(n+1)*A139273(n+1)]`
-/

namespace A076455.P7527429222816487957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A139273 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076455.P7527429222816487957

namespace A076455

/-- `∑[(n+1)*A139273(n+1)]` -/
def P7527429222816487957.Spec : Prop :=
  ∀ n, P7527429222816487957.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7527429222816487957.correct : P7527429222816487957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P7527429222816487957.f1, A076455.P7527429222816487957.a, A076455.P12102380588121986845.a] [A139273, A139273.P14013562454579091989.a]

end A076455

/-! ## A076455.P4697657346452493718

`A000217(n+1)*A125202(n+2)`
-/

namespace A076455.P4697657346452493718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) * A125202 (n + 2)

end

end A076455.P4697657346452493718

namespace A076455

/-- `A000217(n+1)*A125202(n+2)` -/
def P4697657346452493718.Spec : Prop :=
  ∀ n, P4697657346452493718.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4697657346452493718.correct : P4697657346452493718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P4697657346452493718.a, A076455.P12102380588121986845.a] [A000217, A000217.P10269402890581615239.a, A125202, A125202.P2347162376427039196.a]

end A076455

/-! ## A076455.P14175955924114927119

`A062392(n+1)+2*A213827(n+1)`
-/

namespace A076455.P14175955924114927119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062392 (n + 1) + 2 * A213827 (n + 1)

end

end A076455.P14175955924114927119

namespace A076455

/-- `A062392(n+1)+2*A213827(n+1)` -/
def P14175955924114927119.Spec : Prop :=
  ∀ n, P14175955924114927119.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14175955924114927119.correct : P14175955924114927119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P14175955924114927119.a, A076455.P12102380588121986845.a] [A062392, A062392.P10738096969649155249.a, A213827, A213827.P14983845105146377065.a]

end A076455

/-! ## A076455.P9914627394454020471

`A060300(n+1)/2-A059270(n+1)`
-/

namespace A076455.P9914627394454020471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060300 (n + 1) : ℚ) / 2 - (A059270 (n + 1) : ℚ)

end

end A076455.P9914627394454020471

namespace A076455

/-- `A060300(n+1)/2-A059270(n+1)` -/
def P9914627394454020471.Spec : Prop :=
  ∀ n, P9914627394454020471.a n = (A076455 (n + 1) : ℚ)

end A076455

/-! ## A076455.P18300430607874657932

`A000217(n)+(n+1)²*A014106(n+1)`
-/

namespace A076455.P18300430607874657932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + ((n + 1) ^ 2 : ℤ) * A014106 (n + 1)

end

end A076455.P18300430607874657932

namespace A076455

/-- `A000217(n)+(n+1)²*A014106(n+1)` -/
def P18300430607874657932.Spec : Prop :=
  ∀ n, P18300430607874657932.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18300430607874657932.correct : P18300430607874657932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P18300430607874657932.a, A076455.P12102380588121986845.a] [A000217, A000217.P10269402890581615239.a, A014106, A014106.P1375640882817375549.a]

end A076455

/-! ## A076455.P294953278270713241

`(A014106(n+1)+A014106(n))*A000217(n+1)`
-/

namespace A076455.P294953278270713241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014106 (n + 1) + A014106 n) * A000217 (n + 1)

end

end A076455.P294953278270713241

namespace A076455

/-- `(A014106(n+1)+A014106(n))*A000217(n+1)` -/
def P294953278270713241.Spec : Prop :=
  ∀ n, P294953278270713241.a n = A076455 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P294953278270713241.correct : P294953278270713241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076455] [A076455.P294953278270713241.a, A076455.P12102380588121986845.a] [A000217, A000217.P10269402890581615239.a, A014106, A014106.P1375640882817375549.a]

end A076455

/-!
# A076456: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly three ways.

The programs for A076456, the canonical program `A076456.P2492196653501761728` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076456 has offset 1).

The definition of A076456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076456.P2492196653501761728

`ogf((9+48x+15x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076456

/-- `ogf((9+48x+15x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2492196653501761728.Spec : Prop :=
  ∀ n, P2492196653501761728.a n = A076456 (n + 1)

theorem P2492196653501761728.correct : P2492196653501761728.Spec := by
  intro n
  simp only [A076456, Nat.add_sub_cancel]

end A076456

/-! ## A076456.P9612482028960340948

`(n+1)*(n+2)*(6*(n+1)²+4*(n+1)-1)/2`
-/

namespace A076456.P9612482028960340948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((6 * (n + 1) ^ 2 + 4 * (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A076456.P9612482028960340948

namespace A076456

/-- `(n+1)*(n+2)*(6*(n+1)²+4*(n+1)-1)/2` -/
def P9612482028960340948.Spec : Prop :=
  ∀ n, P9612482028960340948.a n = (A076456 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9612482028960340948.correct : P9612482028960340948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P9612482028960340948.a, A076456.P2492196653501761728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076456

/-! ## A076456.P2702083716112327459

`∑[n+1]*Δ[(n+2)*C(2*n+1, 2)]`
-/

namespace A076456.P2702083716112327459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * Nat.choose (2 * n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A076456.P2702083716112327459

namespace A076456

/-- `∑[n+1]*Δ[(n+2)*C(2*n+1, 2)]` -/
def P2702083716112327459.Spec : Prop :=
  ∀ n, P2702083716112327459.a n = A076456 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2702083716112327459.correct : P2702083716112327459.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P2702083716112327459.f1, A076456.P2702083716112327459.f2, A076456.P2702083716112327459.a, A076456.P2492196653501761728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A076456

/-! ## A076456.P5078373358555969627

`∑[(n+1)²*A017629(n)]`
-/

namespace A076456.P5078373358555969627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A017629 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076456.P5078373358555969627

namespace A076456

/-- `∑[(n+1)²*A017629(n)]` -/
def P5078373358555969627.Spec : Prop :=
  ∀ n, P5078373358555969627.a n = A076456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5078373358555969627.correct : P5078373358555969627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076456] [A076456.P5078373358555969627.f1, A076456.P5078373358555969627.a, A076456.P2492196653501761728.a] [A017629, A017629.P13557474233053533782.a]

end A076456

/-! ## A076456.P14062438296726814682

`2*A076455(n+1)-A076454(n+1)`
-/

namespace A076456.P14062438296726814682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076455 (n + 1) - A076454 (n + 1)

end

end A076456.P14062438296726814682

namespace A076456

/-- `2*A076455(n+1)-A076454(n+1)` -/
def P14062438296726814682.Spec : Prop :=
  ∀ n, P14062438296726814682.a n = A076456 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14062438296726814682.correct : P14062438296726814682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P14062438296726814682.a, A076456.P2492196653501761728.a, A076454, A076454.P16844295546395959144.a, A076455, A076455.P12102380588121986845.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076456

/-! ## A076456.P12370907429413291053

`2*A076457(n+1)-A076458(n+1)`
-/

namespace A076456.P12370907429413291053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076457 (n + 1) - A076458 (n + 1)

end

end A076456.P12370907429413291053

namespace A076456

/-- `2*A076457(n+1)-A076458(n+1)` -/
def P12370907429413291053.Spec : Prop :=
  ∀ n, P12370907429413291053.a n = A076456 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12370907429413291053.correct : P12370907429413291053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P12370907429413291053.a, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076456

/-! ## A076456.P3271936712513631408

`A076454(n+1)+A076457(n+1)-A076455(n+1)`
-/

namespace A076456.P3271936712513631408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (A076457 (n + 1) - A076455 (n + 1))

end

end A076456.P3271936712513631408

namespace A076456

/-- `A076454(n+1)+A076457(n+1)-A076455(n+1)` -/
def P3271936712513631408.Spec : Prop :=
  ∀ n, P3271936712513631408.a n = A076456 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3271936712513631408.correct : P3271936712513631408.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P3271936712513631408.a, A076456.P2492196653501761728.a, A076454, A076454.P16844295546395959144.a, A076455, A076455.P12102380588121986845.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076456

/-! ## A076456.P14496163530670828387

`A076455(n+1)+A076458(n+1)-A076457(n+1)`
-/

namespace A076456.P14496163530670828387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076455 (n + 1) + (A076458 (n + 1) - A076457 (n + 1))

end

end A076456.P14496163530670828387

namespace A076456

/-- `A076455(n+1)+A076458(n+1)-A076457(n+1)` -/
def P14496163530670828387.Spec : Prop :=
  ∀ n, P14496163530670828387.a n = A076456 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14496163530670828387.correct : P14496163530670828387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076456, Nat.add_sub_cancel, A076456.P14496163530670828387.a, A076456.P2492196653501761728.a, A076455, A076455.P12102380588121986845.a, A076457, A076457.P17032843261494507421.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076456

/-! ## A076456.P3127118221520322058

`∑[(n+1)*A062783(n+1)]`
-/

namespace A076456.P3127118221520322058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A062783 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076456.P3127118221520322058

namespace A076456

/-- `∑[(n+1)*A062783(n+1)]` -/
def P3127118221520322058.Spec : Prop :=
  ∀ n, P3127118221520322058.a n = A076456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3127118221520322058.correct : P3127118221520322058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076456] [A076456.P3127118221520322058.f1, A076456.P3127118221520322058.a, A076456.P2492196653501761728.a] [A062783, A062783.P15889295991207525073.a]

end A076456

/-! ## A076456.P9632246319996593242

`A000217(n)+(n+1)²*A144390(n+2)`
-/

namespace A076456.P9632246319996593242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + ((n + 1) ^ 2 : ℤ) * A144390 (n + 2)

end

end A076456.P9632246319996593242

namespace A076456

/-- `A000217(n)+(n+1)²*A144390(n+2)` -/
def P9632246319996593242.Spec : Prop :=
  ∀ n, P9632246319996593242.a n = A076456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9632246319996593242.correct : P9632246319996593242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076456] [A076456.P9632246319996593242.a, A076456.P2492196653501761728.a] [A000217, A000217.P10269402890581615239.a, A144390, A144390.P15660437449972073638.a]

end A076456

/-! ## A076456.P5391920580231700563

`(A139275(n+1)-A014105(n))*A000217(n+1)`
-/

namespace A076456.P5391920580231700563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A139275 (n + 1) - A014105 n) * A000217 (n + 1)

end

end A076456.P5391920580231700563

namespace A076456

/-- `(A139275(n+1)-A014105(n))*A000217(n+1)` -/
def P5391920580231700563.Spec : Prop :=
  ∀ n, P5391920580231700563.a n = A076456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5391920580231700563.correct : P5391920580231700563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076456] [A076456.P5391920580231700563.a, A076456.P2492196653501761728.a] [A000217, A000217.P10269402890581615239.a, A014105, A014105.P182524374866796289.a, A139275, A139275.P8551963079479354628.a]

end A076456

/-! ## A076456.P9049386436002886295

`A002378(n+1)*A045944(n+1)-A000217(n+1)`
-/

namespace A076456.P9049386436002886295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (n + 1) * A045944 (n + 1) - A000217 (n + 1)

end

end A076456.P9049386436002886295

namespace A076456

/-- `A002378(n+1)*A045944(n+1)-A000217(n+1)` -/
def P9049386436002886295.Spec : Prop :=
  ∀ n, P9049386436002886295.a n = A076456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9049386436002886295.correct : P9049386436002886295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076456] [A076456.P9049386436002886295.a, A076456.P2492196653501761728.a] [A000217, A000217.P10269402890581615239.a, A002378, A002378.P6342434596694243671.a, A045944, A045944.P1947840734344051753.a]

end A076456

/-! ## A076456.P15272958658930578281

`A045943(n+1)*A046092(n+1)-A059270(n+1)`
-/

namespace A076456.P15272958658930578281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 (n + 1) * A046092 (n + 1) - A059270 (n + 1)

end

end A076456.P15272958658930578281

namespace A076456

/-- `A045943(n+1)*A046092(n+1)-A059270(n+1)` -/
def P15272958658930578281.Spec : Prop :=
  ∀ n, P15272958658930578281.a n = A076456 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15272958658930578281.correct : P15272958658930578281.Spec := by
  sequence_tactic Tactics.window7_closers_references [A076456] [A076456.P15272958658930578281.a, A076456.P2492196653501761728.a] [A045943, A045943.P17051650107671239344.a, A046092, A046092.P16411658895297056450.a, A059270, A059270.P10030755250085824300.a]

end A076456

/-! ## A076456.P3042931556032871510

`3*∑[A182260(2*(n+1))]`
-/

namespace A076456.P3042931556032871510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182260 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A076456.P3042931556032871510

namespace A076456

/-- `3*∑[A182260(2*(n+1))]` -/
def P3042931556032871510.Spec : Prop :=
  ∀ n, P3042931556032871510.a n = A076456 (n + 1)

end A076456

/-!
# A076457: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly four ways.

The programs for A076457, the canonical program `A076457.P17032843261494507421` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076457 has offset 1).

The definition of A076457 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076457.P17032843261494507421

`ogf((13+64x+19x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076457

/-- `ogf((13+64x+19x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17032843261494507421.Spec : Prop :=
  ∀ n, P17032843261494507421.a n = A076457 (n + 1)

theorem P17032843261494507421.correct : P17032843261494507421.Spec := by
  intro n
  simp only [A076457, Nat.add_sub_cancel]

end A076457

/-! ## A076457.P10952953163635500562

`(n+1)*(n+2)*(8*(n+1)²+6*(n+1)-1)/2`
-/

namespace A076457.P10952953163635500562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((8 * (n + 1) ^ 2 + 6 * (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A076457.P10952953163635500562

namespace A076457

/-- `(n+1)*(n+2)*(8*(n+1)²+6*(n+1)-1)/2` -/
def P10952953163635500562.Spec : Prop :=
  ∀ n, P10952953163635500562.a n = (A076457 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10952953163635500562.correct : P10952953163635500562.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076457, Nat.add_sub_cancel, A076457.P10952953163635500562.a, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076457

/-! ## A076457.P8223525302965941627

`∑[(1+n)²*A082285(n)]`
-/

namespace A076457.P8223525302965941627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) * A082285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076457.P8223525302965941627

namespace A076457

/-- `∑[(1+n)²*A082285(n)]` -/
def P8223525302965941627.Spec : Prop :=
  ∀ n, P8223525302965941627.a n = A076457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8223525302965941627.correct : P8223525302965941627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076457] [A076457.P8223525302965941627.f1, A076457.P8223525302965941627.a, A076457.P17032843261494507421.a] [A082285, A082285.P16772271562907915058.a]

end A076457

/-! ## A076457.P14977034653451787495

`∑[(A098502(n+1)+1)*(n+1)²]`
-/

namespace A076457.P14977034653451787495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A098502 (n + 1) + 1) * ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076457.P14977034653451787495

namespace A076457

/-- `∑[(A098502(n+1)+1)*(n+1)²]` -/
def P14977034653451787495.Spec : Prop :=
  ∀ n, P14977034653451787495.a n = A076457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14977034653451787495.correct : P14977034653451787495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076457] [A076457.P14977034653451787495.f1, A076457.P14977034653451787495.a, A076457.P17032843261494507421.a] [A098502, A098502.P2263672566962012192.a]

end A076457

/-! ## A076457.P5200046576654706767

`2*A076456(n+1)-A076455(n+1)`
-/

namespace A076457.P5200046576654706767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076456 (n + 1) - A076455 (n + 1)

end

end A076457.P5200046576654706767

namespace A076457

/-- `2*A076456(n+1)-A076455(n+1)` -/
def P5200046576654706767.Spec : Prop :=
  ∀ n, P5200046576654706767.a n = A076457 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5200046576654706767.correct : P5200046576654706767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076457, Nat.add_sub_cancel, A076457.P5200046576654706767.a, A076457.P17032843261494507421.a, A076455, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076457

/-! ## A076457.P7607682121498978127

`A076455(n+1)+A076456(n+1)-A076454(n+1)`
-/

namespace A076457.P7607682121498978127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076455 (n + 1) + (A076456 (n + 1) - A076454 (n + 1))

end

end A076457.P7607682121498978127

namespace A076457

/-- `A076455(n+1)+A076456(n+1)-A076454(n+1)` -/
def P7607682121498978127.Spec : Prop :=
  ∀ n, P7607682121498978127.a n = A076457 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7607682121498978127.correct : P7607682121498978127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076457, Nat.add_sub_cancel, A076457.P7607682121498978127.a, A076457.P17032843261494507421.a, A076454, A076454.P16844295546395959144.a, A076455, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076457

/-! ## A076457.P184095922917856641

`A076454(n+1)+A076458(n+1)-A076455(n+1)`
-/

namespace A076457.P184095922917856641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (A076458 (n + 1) - A076455 (n + 1))

end

end A076457.P184095922917856641

namespace A076457

/-- `A076454(n+1)+A076458(n+1)-A076455(n+1)` -/
def P184095922917856641.Spec : Prop :=
  ∀ n, P184095922917856641.a n = A076457 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P184095922917856641.correct : P184095922917856641.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076457, Nat.add_sub_cancel, A076457.P184095922917856641.a, A076457.P17032843261494507421.a, A076454, A076454.P16844295546395959144.a, A076455, A076455.P12102380588121986845.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076457

/-! ## A076457.P13572518057343896370

`A076455(n+1)+A076458(n+1)-A076456(n+1)`
-/

namespace A076457.P13572518057343896370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076455 (n + 1) + (A076458 (n + 1) - A076456 (n + 1))

end

end A076457.P13572518057343896370

namespace A076457

/-- `A076455(n+1)+A076458(n+1)-A076456(n+1)` -/
def P13572518057343896370.Spec : Prop :=
  ∀ n, P13572518057343896370.a n = A076457 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13572518057343896370.correct : P13572518057343896370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076457, Nat.add_sub_cancel, A076457.P13572518057343896370.a, A076457.P17032843261494507421.a, A076455, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, A076458, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076457

/-! ## A076457.P3888669945579405413

`∑[4*(n+1)]²-A059270(n+1)`
-/

namespace A076457.P3888669945579405413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A059270 (n + 1)

end

end A076457.P3888669945579405413

namespace A076457

/-- `∑[4*(n+1)]²-A059270(n+1)` -/
def P3888669945579405413.Spec : Prop :=
  ∀ n, P3888669945579405413.a n = A076457 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3888669945579405413.correct : P3888669945579405413.Spec := by
  sequence_tactic Tactics.window7_closers_references [A076457] [A076457.P3888669945579405413.f1, A076457.P3888669945579405413.a, A076457.P17032843261494507421.a] [A059270, A059270.P10030755250085824300.a]

end A076457

/-! ## A076457.P10946024959918544282

`A000217(n+1)*A033587(n+1)-A000217(n+1)`
-/

namespace A076457.P10946024959918544282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) * A033587 (n + 1) - A000217 (n + 1)

end

end A076457.P10946024959918544282

namespace A076457

/-- `A000217(n+1)*A033587(n+1)-A000217(n+1)` -/
def P10946024959918544282.Spec : Prop :=
  ∀ n, P10946024959918544282.a n = A076457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10946024959918544282.correct : P10946024959918544282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076457] [A076457.P10946024959918544282.a, A076457.P17032843261494507421.a] [A000217, A000217.P10269402890581615239.a, A033587, A033587.P16272004082571904291.a]

end A076457

/-! ## A076457.P18186206683702213137

`A002378(n+1)*A033954(n+1)-A000217(n+1)`
-/

namespace A076457.P18186206683702213137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (n + 1) * A033954 (n + 1) - A000217 (n + 1)

end

end A076457.P18186206683702213137

namespace A076457

/-- `A002378(n+1)*A033954(n+1)-A000217(n+1)` -/
def P18186206683702213137.Spec : Prop :=
  ∀ n, P18186206683702213137.a n = A076457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18186206683702213137.correct : P18186206683702213137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076457] [A076457.P18186206683702213137.a, A076457.P17032843261494507421.a] [A000217, A000217.P10269402890581615239.a, A002378, A002378.P6342434596694243671.a, A033954, A033954.P6740312584908585872.a]

end A076457

/-! ## A076457.P2987092634103741935

`∑[n+1]*A091823(2*(n+1))`
-/

namespace A076457.P2987092634103741935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A091823 (2 * (n + 1))

end

end A076457.P2987092634103741935

namespace A076457

/-- `∑[n+1]*A091823(2*(n+1))` -/
def P2987092634103741935.Spec : Prop :=
  ∀ n, P2987092634103741935.a n = A076457 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2987092634103741935.correct : P2987092634103741935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076457] [A076457.P2987092634103741935.f1, A076457.P2987092634103741935.a, A076457.P17032843261494507421.a] [A091823, A091823.P12621649529631280262.a]

end A076457

/-!
# A076458: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly five ways.

The programs for A076458, the canonical program `A076458.P2508931433054551451` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076458 has offset 1).

The definition of A076458 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076458.P2508931433054551451

`ogf((17+80x+23x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076458

/-- `ogf((17+80x+23x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2508931433054551451.Spec : Prop :=
  ∀ n, P2508931433054551451.a n = A076458 (n + 1)

theorem P2508931433054551451.correct : P2508931433054551451.Spec := by
  intro n
  simp only [A076458, Nat.add_sub_cancel]

end A076458

/-! ## A076458.P15819587514919186455

`(n+1)*(n+2)*(10*(n+1)²+8*(n+1)-1)/2`
-/

namespace A076458.P15819587514919186455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((10 * (n + 1) ^ 2 + 8 * (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A076458.P15819587514919186455

namespace A076458

/-- `(n+1)*(n+2)*(10*(n+1)²+8*(n+1)-1)/2` -/
def P15819587514919186455.Spec : Prop :=
  ∀ n, P15819587514919186455.a n = (A076458 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15819587514919186455.correct : P15819587514919186455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076458, Nat.add_sub_cancel, A076458.P15819587514919186455.a, A076458.P2508931433054551451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076458

/-! ## A076458.P16750475048626213456

`2*A076456(n+1)-A076454(n+1)`
-/

namespace A076458.P16750475048626213456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076456 (n + 1) - A076454 (n + 1)

end

end A076458.P16750475048626213456

namespace A076458

/-- `2*A076456(n+1)-A076454(n+1)` -/
def P16750475048626213456.Spec : Prop :=
  ∀ n, P16750475048626213456.a n = A076458 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16750475048626213456.correct : P16750475048626213456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076458, Nat.add_sub_cancel, A076458.P16750475048626213456.a, A076458.P2508931433054551451.a, A076454, A076454.P16844295546395959144.a, A076456, A076456.P2492196653501761728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076458

/-! ## A076458.P13871403119460864580

`2*A076457(n+1)-A076456(n+1)`
-/

namespace A076458.P13871403119460864580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076457 (n + 1) - A076456 (n + 1)

end

end A076458.P13871403119460864580

namespace A076458

/-- `2*A076457(n+1)-A076456(n+1)` -/
def P13871403119460864580.Spec : Prop :=
  ∀ n, P13871403119460864580.a n = A076458 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13871403119460864580.correct : P13871403119460864580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076458, Nat.add_sub_cancel, A076458.P13871403119460864580.a, A076458.P2508931433054551451.a, A076456, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076458

/-! ## A076458.P10114677412163248935

`A076454(n+1)+(1-A099776(n+1))²`
-/

namespace A076458.P10114677412163248935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (1 - A099776 (n + 1)) ^ 2

end

end A076458.P10114677412163248935

namespace A076458

/-- `A076454(n+1)+(1-A099776(n+1))²` -/
def P10114677412163248935.Spec : Prop :=
  ∀ n, P10114677412163248935.a n = A076458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10114677412163248935.correct : P10114677412163248935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076458] [A076458.P10114677412163248935.a, A076458.P2508931433054551451.a] [A076454, A076454.P16844295546395959144.a, A099776, A099776.P2051460282799887681.a]

end A076458

/-! ## A076458.P8479037151090747133

`A076455(n+1)+A076457(n+1)-A076454(n+1)`
-/

namespace A076458.P8479037151090747133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076455 (n + 1) + (A076457 (n + 1) - A076454 (n + 1))

end

end A076458.P8479037151090747133

namespace A076458

/-- `A076455(n+1)+A076457(n+1)-A076454(n+1)` -/
def P8479037151090747133.Spec : Prop :=
  ∀ n, P8479037151090747133.a n = A076458 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8479037151090747133.correct : P8479037151090747133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076458, Nat.add_sub_cancel, A076458.P8479037151090747133.a, A076458.P2508931433054551451.a, A076454, A076454.P16844295546395959144.a, A076455, A076455.P12102380588121986845.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076458

/-! ## A076458.P8146416146633870886

`A076456(n+1)+A076457(n+1)-A076455(n+1)`
-/

namespace A076458.P8146416146633870886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076456 (n + 1) + (A076457 (n + 1) - A076455 (n + 1))

end

end A076458.P8146416146633870886

namespace A076458

/-- `A076456(n+1)+A076457(n+1)-A076455(n+1)` -/
def P8146416146633870886.Spec : Prop :=
  ∀ n, P8146416146633870886.a n = A076458 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8146416146633870886.correct : P8146416146633870886.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076458, Nat.add_sub_cancel, A076458.P8146416146633870886.a, A076458.P2508931433054551451.a, A076455, A076455.P12102380588121986845.a, A076456, A076456.P2492196653501761728.a, A076457, A076457.P17032843261494507421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [17, 80, 23] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [13, 64, 19] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, 48, 15] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 32, 11] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A076458

/-! ## A076458.P13620968523074808972

`∑[(n+1)²*Δ[A033571(n)]]`
-/

namespace A076458.P13620968523074808972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033571 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076458.P13620968523074808972

namespace A076458

/-- `∑[(n+1)²*Δ[A033571(n)]]` -/
def P13620968523074808972.Spec : Prop :=
  ∀ n, P13620968523074808972.a n = A076458 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13620968523074808972.correct : P13620968523074808972.Spec := by
  sequence_tactic Tactics.window7_closers_references [A076458] [A076458.P13620968523074808972.f2, A076458.P13620968523074808972.f1, A076458.P13620968523074808972.a, A076458.P2508931433054551451.a] [A033571, A033571.P11165558806189646725.a]

end A076458

/-! ## A076458.P16890095817638883929

`∑[(A008602(n+1)-3)*(n+1)²]`
-/

namespace A076458.P16890095817638883929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008602 (n + 1) - 3) * ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076458.P16890095817638883929

namespace A076458

/-- `∑[(A008602(n+1)-3)*(n+1)²]` -/
def P16890095817638883929.Spec : Prop :=
  ∀ n, P16890095817638883929.a n = A076458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16890095817638883929.correct : P16890095817638883929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076458] [A076458.P16890095817638883929.f1, A076458.P16890095817638883929.a, A076458.P2508931433054551451.a] [A008602, A008602.P10803716924039054280.a]

end A076458

/-! ## A076458.P11482696573531279245

`∑[(n+1)²*A017353(2*n+1)]`
-/

namespace A076458.P11482696573531279245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A017353 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076458.P11482696573531279245

namespace A076458

/-- `∑[(n+1)²*A017353(2*n+1)]` -/
def P11482696573531279245.Spec : Prop :=
  ∀ n, P11482696573531279245.a n = A076458 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11482696573531279245.correct : P11482696573531279245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076458] [A076458.P11482696573531279245.f1, A076458.P11482696573531279245.a, A076458.P2508931433054551451.a] [A017353, A017353.P13300573628236260796.a]

end A076458

/-! ## A076458.P464522866672662076

`∑[(n+1)²*A322490(2*(n+1))]`
-/

namespace A076458.P464522866672662076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A322490 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076458.P464522866672662076

namespace A076458

/-- `∑[(n+1)²*A322490(2*(n+1))]` -/
def P464522866672662076.Spec : Prop :=
  ∀ n, P464522866672662076.a n = A076458 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P464522866672662076.correct : P464522866672662076.Spec := by
  sequence_tactic Tactics.window7_closers_references [A076458] [A076458.P464522866672662076.f1, A076458.P464522866672662076.a, A076458.P2508931433054551451.a] [A322490, A322490.P17921866161295689927.a]

end A076458

/-!
# A076459: Sum of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly n ways.

The programs for A076459, the canonical program `A076459.P8169739659655258521` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076459 has offset 1).

The definition of A076459 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076459.P8169739659655258521

`ogf((1+51x+63x^2+5x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076459

/-- `ogf((1+51x+63x^2+5x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8169739659655258521.Spec : Prop :=
  ∀ n, P8169739659655258521.a n = A076459 (n + 1)

theorem P8169739659655258521.correct : P8169739659655258521.Spec := by
  intro n
  simp only [A076459, Nat.add_sub_cancel]

end A076459

/-! ## A076459.P1582023740879920799

`(n+1)*(n+2)*(2*(n+1)^3+2*(n+1)²-2*(n+1)-1)/2`
-/

namespace A076459.P1582023740879920799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((2 * (n + 1) ^ 3 + 2 * (n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) - 1) : ℚ) / 2

end

end A076459.P1582023740879920799

namespace A076459

/-- `(n+1)*(n+2)*(2*(n+1)^3+2*(n+1)²-2*(n+1)-1)/2` -/
def P1582023740879920799.Spec : Prop :=
  ∀ n, P1582023740879920799.a n = (A076459 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1582023740879920799.correct : P1582023740879920799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076459, Nat.add_sub_cancel, A076459.P1582023740879920799.a, A076459.P8169739659655258521.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076459

/-! ## A076459.P18110694094680724491

`A076454(n+1)+(n+1)*A047929(n+2)`
-/

namespace A076459.P18110694094680724491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 1) + (n + 1 : ℤ) * A047929 (n + 2)

end

end A076459.P18110694094680724491

namespace A076459

/-- `A076454(n+1)+(n+1)*A047929(n+2)` -/
def P18110694094680724491.Spec : Prop :=
  ∀ n, P18110694094680724491.a n = A076459 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18110694094680724491.correct : P18110694094680724491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076459] [A076459.P18110694094680724491.a, A076459.P8169739659655258521.a] [A047929, A047929.P7245489293496150331.a, A076454, A076454.P16844295546395959144.a]

end A076459

/-! ## A076459.P8591416297949546615

`A000217(n+1)+(n+2)*A047929(n+2)`
-/

namespace A076459.P8591416297949546615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (n + 2 : ℤ) * A047929 (n + 2)

end

end A076459.P8591416297949546615

namespace A076459

/-- `A000217(n+1)+(n+2)*A047929(n+2)` -/
def P8591416297949546615.Spec : Prop :=
  ∀ n, P8591416297949546615.a n = A076459 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8591416297949546615.correct : P8591416297949546615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076459] [A076459.P8591416297949546615.a, A076459.P8169739659655258521.a] [A000217, A000217.P10269402890581615239.a, A047929, A047929.P7245489293496150331.a]

end A076459

/-! ## A076459.P12294777395914291676

`∑[n+1]+n*A085540(n+1)`
-/

namespace A076459.P12294777395914291676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ) * A085540 (n + 1)

end

end A076459.P12294777395914291676

namespace A076459

/-- `∑[n+1]+n*A085540(n+1)` -/
def P12294777395914291676.Spec : Prop :=
  ∀ n, P12294777395914291676.a n = A076459 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12294777395914291676.correct : P12294777395914291676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076459] [A076459.P12294777395914291676.f1, A076459.P12294777395914291676.a, A076459.P8169739659655258521.a] [A085540, A085540.P1594090999451982572.a]

end A076459

/-! ## A076459.P17664070241096376109

`∑[∑[A006597(2*n+1)+n]]`
-/

namespace A076459.P17664070241096376109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006597 (2 * n + 1) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076459.P17664070241096376109

namespace A076459

/-- `∑[∑[A006597(2*n+1)+n]]` -/
def P17664070241096376109.Spec : Prop :=
  ∀ n, P17664070241096376109.a n = A076459 (n + 1)

end A076459

/-!
# A076460: Sum of squares of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly one way.

The programs for A076460, the canonical program `A076460.P7528417639880246803` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076460 has offset 1).

The definition of A076460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076460.P7528417639880246803

`ogf((1+96x+430x^2+288x^3+25x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076460

/-- `ogf((1+96x+430x^2+288x^3+25x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P7528417639880246803.Spec : Prop :=
  ∀ n, P7528417639880246803.a n = A076460 (n + 1)

theorem P7528417639880246803.correct : P7528417639880246803.Spec := by
  intro n
  simp only [A076460, Nat.add_sub_cancel]

end A076460

/-! ## A076460.P5594825273439837890

`(n+1)*(n+2)*(7*(n+1)^4+2*(n+1)^3-6*(n+1)²-(n+1)+1)/6`
-/

namespace A076460.P5594825273439837890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * ((7 * (n + 1) ^ 4 + 2 * (n + 1) ^ 3 : ℤ) - (6 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 1) : ℚ) / 6

end

end A076460.P5594825273439837890

namespace A076460

/-- `(n+1)*(n+2)*(7*(n+1)^4+2*(n+1)^3-6*(n+1)²-(n+1)+1)/6` -/
def P5594825273439837890.Spec : Prop :=
  ∀ n, P5594825273439837890.a n = (A076460 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5594825273439837890.correct : P5594825273439837890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A076460, Nat.add_sub_cancel, A076460.P5594825273439837890.a, A076460.P7528417639880246803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A076460

/-! ## A076460.P1722376079479969899

`A076463(n+1)%(A076461(n+1)-A076462(n+1))`
-/

namespace A076460.P1722376079479969899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076463 (n + 1)) (A076461 (n + 1) - A076462 (n + 1))

end

end A076460.P1722376079479969899

namespace A076460

/-- `A076463(n+1)%(A076461(n+1)-A076462(n+1))` -/
def P1722376079479969899.Spec : Prop :=
  ∀ n, P1722376079479969899.a n = A076460 (n + 1)

end A076460

/-! ## A076460.P10938793129742728204

`A076464(n+1)%(A076461(n+1)-A076463(n+1))`
-/

namespace A076460.P10938793129742728204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076464 (n + 1)) (A076461 (n + 1) - A076463 (n + 1))

end

end A076460.P10938793129742728204

namespace A076460

/-- `A076464(n+1)%(A076461(n+1)-A076463(n+1))` -/
def P10938793129742728204.Spec : Prop :=
  ∀ n, P10938793129742728204.a n = A076460 (n + 1)

end A076460

/-!
# A076461: Sum of squares of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly two ways.

The programs for A076461, the canonical program `A076461.P9272096456226611682` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076461 has offset 1).

The definition of A076461 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076461.P9272096456226611682

`(n+1)*(n+2)*(25*(n+1)^4+26*(n+1)^3-6*(n+1)²-7*(n+1)+1)/6`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076461

/-- `(n+1)*(n+2)*(25*(n+1)^4+26*(n+1)^3-6*(n+1)²-7*(n+1)+1)/6` -/
def P9272096456226611682.Spec : Prop :=
  ∀ n, P9272096456226611682.a n = (A076461 (n + 1) : ℚ)

end A076461

/-! ## A076461.P12128888872815948073

`A076464(n+1)%(A076462(n+1)-A076463(n+1))`
-/

namespace A076461.P12128888872815948073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076464 (n + 1)) (A076462 (n + 1) - A076463 (n + 1))

end

end A076461.P12128888872815948073

namespace A076461

/-- `A076464(n+1)%(A076462(n+1)-A076463(n+1))` -/
def P12128888872815948073.Spec : Prop :=
  ∀ n, P12128888872815948073.a n = A076461 (n + 1)

end A076461

/-!
# A076462: Sum of squares of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly three ways.

The programs for A076462, the canonical program `A076462.P11129996382294178322` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076462 has offset 1).

The definition of A076462 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076462.P11129996382294178322

`1/6*(n+1)*(n+2)*(55*(n+1)^4+74*(n+1)^3+6*(n+1)²-13*(n+1)+1)`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076462

/-- `1/6*(n+1)*(n+2)*(55*(n+1)^4+74*(n+1)^3+6*(n+1)²-13*(n+1)+1)` -/
def P11129996382294178322.Spec : Prop :=
  ∀ n, P11129996382294178322.a n = (A076462 (n + 1) : ℚ)

end A076462

/-!
# A076463: Sum of squares of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly four ways.

The programs for A076463, the canonical program `A076463.P15978868828870424591` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076463 has offset 1).

The definition of A076463 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076463.P15978868828870424591

`1/6*(n+1)*(n+2)*(97*(n+1)^4+146*(n+1)^3+30*(n+1)²-19*(n+1)+1)`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076463

/-- `1/6*(n+1)*(n+2)*(97*(n+1)^4+146*(n+1)^3+30*(n+1)²-19*(n+1)+1)` -/
def P15978868828870424591.Spec : Prop :=
  ∀ n, P15978868828870424591.a n = (A076463 (n + 1) : ℚ)

end A076463

/-!
# A076464: Sum of squares of numbers that can be written as t*n + u*(n+1) for nonnegative integers t,u in exactly five ways.

The programs for A076464, the canonical program `A076464.P11381851051843564675` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076464 has offset 1).

The definition of A076464 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076464.P11381851051843564675

`(n+1)*(n+2)*(151*(n+1)^4+242*(n+1)^3+66*(n+1)²-25*(n+1)+1)/6`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076464

/-- `(n+1)*(n+2)*(151*(n+1)^4+242*(n+1)^3+66*(n+1)²-25*(n+1)+1)/6` -/
def P11381851051843564675.Spec : Prop :=
  ∀ n, P11381851051843564675.a n = (A076464 (n + 1) : ℚ)

end A076464

/-!
# A076467: Perfect powers m^k where m is a positive integer and k >= 3.

The programs for A076467, there is no canonical definition to state claims against.
-/

/-! ## A076467.P16325574780799868989

`A377933(n)+a(n-1)` with `a(0)=1`
-/

namespace A076467.P16325574780799868989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A377933 n + a (n - 1)

end

end A076467.P16325574780799868989

/-! ## A076467.P510963147252385968

`record[A245713(A304731(n+1))]`
-/

namespace A076467.P510963147252385968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A304731 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P510963147252385968

/-! ## A076467.P12264333543696975591

`∪[A070265(n+1), A076468(n+1)]`
-/

namespace A076467.P12264333543696975591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P12264333543696975591

/-! ## A076467.P3249038402430906146

`∪[A076468(n+1), A097054(n+1)]`
-/

namespace A076467.P3249038402430906146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P3249038402430906146

/-! ## A076467.P11235790585386641308

`∪[A070265(n+1), A117453(n+1)]`
-/

namespace A076467.P11235790585386641308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P11235790585386641308

/-! ## A076467.P1187952791895849764

`∪[A097054(n+1), A117453(n+1)]`
-/

namespace A076467.P1187952791895849764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P1187952791895849764

/-! ## A076467.P6175004333778454673

`∪[A076468(n+1), A153147(n+1)]`
-/

namespace A076467.P6175004333778454673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P6175004333778454673

/-! ## A076467.P15902744985045467183

`∪[A076468(n+1), A179125(n+1)]`
-/

namespace A076467.P15902744985045467183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P15902744985045467183

/-! ## A076467.P1587840401258171551

`∪[A070265(n+1), A217261(n+1)]`
-/

namespace A076467.P1587840401258171551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P1587840401258171551

/-! ## A076467.P2311343077789671428

`∪[A070265(n+1), A277562(n+1)]`
-/

namespace A076467.P2311343077789671428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277562 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P2311343077789671428

/-! ## A076467.P1537179882161321088

`∪[A070265(n+1), A340588(n+1)]`
-/

namespace A076467.P1537179882161321088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P1537179882161321088

/-! ## A076467.P15581809935641351582

`∪[A097054(n+1), A340588(n+1)]`
-/

namespace A076467.P15581809935641351582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076467.P15581809935641351582

/-! ## A076467.P15230584821941004073

`record[A245713(n+1)%A245713(n+2)]`
-/

namespace A076467.P15230584821941004073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A245713 (n + 1)) (A245713 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P15230584821941004073

/-! ## A076467.P11190162759670650957

`record[A245713(A032742(n+1))]`
-/

namespace A076467.P11190162759670650957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A032742 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P11190162759670650957

/-! ## A076467.P16068401888716085513

`record[A245713(A154958(n))]`
-/

namespace A076467.P16068401888716085513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A154958 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P16068401888716085513

/-! ## A076467.P9524599084516907331

`record[A245713(A141256(n))]`
-/

namespace A076467.P9524599084516907331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A141256 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P9524599084516907331

/-! ## A076467.P7175387217985427505

`record[A245713(A003963(n+1))]`
-/

namespace A076467.P7175387217985427505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A003963 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P7175387217985427505

/-! ## A076467.P10977484279030649972

`record[A245713(A237593(n+1))]`
-/

namespace A076467.P10977484279030649972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (A237593 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P10977484279030649972

/-! ## A076467.P14559059678221928010

`record[A245713(∑[A020985(n)])]`
-/

namespace A076467.P14559059678221928010
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245713 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076467.P14559059678221928010

/-!
# A076468: Perfect powers m^k where k >= 4.

The programs for A076468, there is no canonical definition to state claims against.
-/

/-! ## A076468.P10602113953067423949

`∪[A076469(1+n), A117453(n+1)]`
-/

namespace A076468.P10602113953067423949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P10602113953067423949

/-! ## A076468.P2204792586413083977

`∪[A076469(n+1), A153157(n+1)]`
-/

namespace A076468.P2204792586413083977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153157 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P2204792586413083977

/-! ## A076468.P11007483496632596679

`∪[A076469(n+1), A217261(n+1)]`
-/

namespace A076468.P11007483496632596679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P11007483496632596679

/-! ## A076468.P10375121502549216581

`∪[A076469(n+1), A277562(n+1)]`
-/

namespace A076468.P10375121502549216581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277562 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P10375121502549216581

/-! ## A076468.P10397003474392385468

`∪[A076469(n+1), A340588(n+1)]`
-/

namespace A076468.P10397003474392385468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P10397003474392385468

/-! ## A076468.P6060362346069497183

`∪[A001597(n+1)², A076469(n+1)]`
-/

namespace A076468.P6060362346069497183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076469 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P6060362346069497183

/-! ## A076468.P15445364001456790390

`∪[A117453(n+1), A239728(n+1)]`
-/

namespace A076468.P15445364001456790390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076468.P15445364001456790390

/-!
# A076469: Perfect powers m^k where k >= 5.

The programs for A076469, there is no canonical definition to state claims against.
-/

/-! ## A076469.P3965621035717538397

`∪[A076470(n+1), A153159(n+1)]`
-/

namespace A076469.P3965621035717538397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076469.P3965621035717538397

/-! ## A076469.P12948584534420416785

`∪[A076470(n+1), A239728(n+1)]`
-/

namespace A076469.P12948584534420416785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076469.P12948584534420416785

/-! ## A076469.P17640803452408102546

`record[A069492(n+1)/A304042(A340840(n+1))]`
-/

namespace A076469.P17640803452408102546
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069492 (n + 1) : ℚ) / (A304042 (A340840 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076469.P17640803452408102546

/-! ## A076469.P4274427375011074906

`A069492(∑[∑[A172542(n)]])`
-/

namespace A076469.P4274427375011074906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172542 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069492 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A076469.P4274427375011074906

/-!
# A076470: Perfect powers m^k where k >= 6.

The programs for A076470, there is no canonical definition to state claims against.
-/

/-! ## A076470.P14579430449407223067

`A069493(∑[A178688(n+1)!])`
-/

namespace A076470.P14579430449407223067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A178688 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069493 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A076470.P14579430449407223067

/-!
# A076471: Number of pairs (p,q) of successive primes with p+q<=n.

The programs for A076471, the canonical program `A076471.P5022622174480728675` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076471 has offset 1).

The definition of A076471 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076471.P11577057539547139836

`A076472(n+1)+A076473(n+1)`
-/

namespace A076471.P11577057539547139836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076472 (n + 1) + A076473 (n + 1)

end

end A076471.P11577057539547139836

namespace A076471

/-- `A076472(n+1)+A076473(n+1)` -/
def P11577057539547139836.Spec : Prop :=
  ∀ n, P11577057539547139836.a n = A076471 (n + 1)

end A076471

/-! ## A076471.P13783278854840639915

`fp[A076273(n+2)]`
-/

namespace A076471.P13783278854840639915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076273 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076471.P13783278854840639915

namespace A076471

/-- `fp[A076273(n+2)]` -/
def P13783278854840639915.Spec : Prop :=
  ∀ n, (P13783278854840639915.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P15386426824290393151

`∑[char[A076273(2+n)]]`
-/

namespace A076471.P15386426824290393151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076273 (2 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P15386426824290393151

namespace A076471

/-- `∑[char[A076273(2+n)]]` -/
def P15386426824290393151.Spec : Prop :=
  ∀ n, (P15386426824290393151.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P4491874391641407701

`fp[record[A353747(n+3)]]`
-/

namespace A076471.P4491874391641407701
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353747 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076471.P4491874391641407701

namespace A076471

/-- `fp[record[A353747(n+3)]]` -/
def P4491874391641407701.Spec : Prop :=
  ∀ n, (P4491874391641407701.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P5022622174480728675

`fp[A001043(n+1)-1]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A076471

/-- `fp[A001043(n+1)-1]` -/
def P5022622174480728675.Spec : Prop :=
  ∀ n, (P5022622174480728675.a n : ℤ) = A076471 (n + 1)

theorem P5022622174480728675.correct : P5022622174480728675.Spec := by
  intro n
  simp only [A076471, Nat.add_sub_cancel]

end A076471

/-! ## A076471.P9023018579663239062

`∑[char[∑[A075527(n)]+2]]`
-/

namespace A076471.P9023018579663239062
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075527 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P9023018579663239062

namespace A076471

/-- `∑[char[∑[A075527(n)]+2]]` -/
def P9023018579663239062.Spec : Prop :=
  ∀ n, (P9023018579663239062.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P10467265787115820790

`∑[char[Δ[A061802(n)]-1]]`
-/

namespace A076471.P10467265787115820790
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061802 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P10467265787115820790

namespace A076471

/-- `∑[char[Δ[A061802(n)]-1]]` -/
def P10467265787115820790.Spec : Prop :=
  ∀ n, (P10467265787115820790.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P17279673720343581514

`∑[char[row(A069484(n+1))]]`
-/

namespace A076471.P17279673720343581514
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A069484 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P17279673720343581514

namespace A076471

/-- `∑[char[row(A069484(n+1))]]` -/
def P17279673720343581514.Spec : Prop :=
  ∀ n, (P17279673720343581514.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P9612610614158119409

`∑[char[A011974(n+2)-1]]`
-/

namespace A076471.P9612610614158119409
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011974 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P9612610614158119409

namespace A076471

/-- `∑[char[A011974(n+2)-1]]` -/
def P9612610614158119409.Spec : Prop :=
  ∀ n, (P9612610614158119409.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P4934745099524238617

`∑[char[A092949(n+1)-2]]`
-/

namespace A076471.P4934745099524238617
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P4934745099524238617

namespace A076471

/-- `∑[char[A092949(n+1)-2]]` -/
def P4934745099524238617.Spec : Prop :=
  ∀ n, (P4934745099524238617.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P17617810096640377310

`fp[A246165(p?[2*n+1])]`
-/

namespace A076471.P17617810096640377310
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246165 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076471.P17617810096640377310

namespace A076471

/-- `fp[A246165(p?[2*n+1])]` -/
def P17617810096640377310.Spec : Prop :=
  ∀ n, (P17617810096640377310.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P4347304555339973917

`fp[A353747(p?[2*n+1])]`
-/

namespace A076471.P4347304555339973917
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353747 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A076471.P4347304555339973917

namespace A076471

/-- `fp[A353747(p?[2*n+1])]` -/
def P4347304555339973917.Spec : Prop :=
  ∀ n, (P4347304555339973917.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P14785156808879603690

`∑[round(n/A247245(n+1))]`
-/

namespace A076471.P14785156808879603690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (A247245 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P14785156808879603690

namespace A076471

/-- `∑[round(n/A247245(n+1))]` -/
def P14785156808879603690.Spec : Prop :=
  ∀ n, P14785156808879603690.a n = A076471 (n + 1)

end A076471

/-! ## A076471.P4250032065837554264

`∑[char[A347137(A000040(n+1))]]`
-/

namespace A076471.P4250032065837554264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347137 (A000040 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P4250032065837554264

namespace A076471

/-- `∑[char[A347137(A000040(n+1))]]` -/
def P4250032065837554264.Spec : Prop :=
  ∀ n, (P4250032065837554264.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P934628708374447894

`∑[char[A246165(A000040(n+2))]]`
-/

namespace A076471.P934628708374447894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246165 (A000040 (n + 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P934628708374447894

namespace A076471

/-- `∑[char[A246165(A000040(n+2))]]` -/
def P934628708374447894.Spec : Prop :=
  ∀ n, (P934628708374447894.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P3132545921388418498

`∑[char[A347137(A006530(n+2))]]`
-/

namespace A076471.P3132545921388418498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347137 (A006530 (n + 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076471.P3132545921388418498

namespace A076471

/-- `∑[char[A347137(A006530(n+2))]]` -/
def P3132545921388418498.Spec : Prop :=
  ∀ n, (P3132545921388418498.a n : ℤ) = A076471 (n + 1)

end A076471

/-! ## A076471.P1598972082658617627

`A252735(A180107(n+1))`
-/

namespace A076471.P1598972082658617627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A180107 (n + 1)).toNat

end

end A076471.P1598972082658617627

namespace A076471

/-- `A252735(A180107(n+1))` -/
def P1598972082658617627.Spec : Prop :=
  ∀ n, P1598972082658617627.a n = A076471 (n + 1)

end A076471

/-!
# A076472: Number of pairs (p,q) of successive primes with p+q<=n and gcd(p+q,n)>1.

The programs for A076472, there is no canonical definition to state claims against.
-/

/-! ## A076472.P18319499308101730735

`A076471(n+1)-A076473(n+1)`
-/

namespace A076472.P18319499308101730735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076471 (n + 1) - A076473 (n + 1)

end

end A076472.P18319499308101730735

/-! ## A076472.P10435142498873502156

`∑[char[A076273(n+2)]]-A076473(n+1)`
-/

namespace A076472.P10435142498873502156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076273 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076473 (n + 1)

end

end A076472.P10435142498873502156

/-! ## A076472.P9700766679796423653

`∑[char[A001043(n+1)-1]]-A076473(n+1)`
-/

namespace A076472.P9700766679796423653
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076473 (n + 1)

end

end A076472.P9700766679796423653

/-! ## A076472.P4608005290413245691

`∑[char[A092949(n+1)-2]]-A076473(n+1)`
-/

namespace A076472.P4608005290413245691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076473 (n + 1)

end

end A076472.P4608005290413245691

/-! ## A076472.P17933628416528139459

`∑[round(n/A247245(n+1))]-A076473(n+1)`
-/

namespace A076472.P17933628416528139459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (A247245 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A076473 (n + 1)

end

end A076472.P17933628416528139459

/-! ## A076472.P10404186664813532137

`A076471(n+1)+A057428(n)*A076473(n+1)`
-/

namespace A076472.P10404186664813532137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076471 (n + 1) + A057428 n * A076473 (n + 1)

end

end A076472.P10404186664813532137

/-! ## A076472.P14694896819283481383

`A252735(A180107(n+1))-A076473(n+1)`
-/

namespace A076472.P14694896819283481383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A180107 (n + 1)).toNat - A076473 (n + 1)

end

end A076472.P14694896819283481383

/-!
# A076473: Number of pairs (p,q) of successive primes with p+q<=n and gcd(p+q,n)=1.

The programs for A076473, there is no canonical definition to state claims against.
-/

/-! ## A076473.P6033345844593871570

`A076471(n+1)-A076472(n+1)`
-/

namespace A076473.P6033345844593871570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076471 (n + 1) - A076472 (n + 1)

end

end A076473.P6033345844593871570

/-! ## A076473.P9835919866433077779

`∑[char[A076273(n+2)]]-A076472(n+1)`
-/

namespace A076473.P9835919866433077779
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076273 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076472 (n + 1)

end

end A076473.P9835919866433077779

/-! ## A076473.P2317094940139269466

`∑[char[A001043(n+1)-1]]-A076472(n+1)`
-/

namespace A076473.P2317094940139269466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076472 (n + 1)

end

end A076473.P2317094940139269466

/-! ## A076473.P5668092961085040549

`∑[char[A092949(n+1)-2]]-A076472(n+1)`
-/

namespace A076473.P5668092961085040549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A076472 (n + 1)

end

end A076473.P5668092961085040549

/-! ## A076473.P8478881305624611826

`∑[round(n/A247245(n+1))]-A076472(n+1)`
-/

namespace A076473.P8478881305624611826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (A247245 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A076472 (n + 1)

end

end A076473.P8478881305624611826

/-! ## A076473.P6404549198886762299

`A252735(A180107(n+1))-A076472(n+1)`
-/

namespace A076473.P6404549198886762299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A180107 (n + 1)).toNat - A076472 (n + 1)

end

end A076473.P6404549198886762299

/-!
# A076474: Denominators of the slowest decreasing sequence of unit fractions whose partial sums have a prime numerator (or 1 in the first sum).

The programs for A076474, there is no canonical definition to state claims against.
-/

/-! ## A076474.P15494776683431930596

`lt[A072883(A089001(3*n+4)), A303121(n+5)]`
-/

namespace A076474.P15494776683431930596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072883 (A089001 (3 * n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303121 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A076474.P15494776683431930596

/-!
# A076475: Primes in the numerator of the slowest decreasing sequence of unit fractions whose partial sums have a prime numerator.

The programs for A076475, there is no canonical definition to state claims against.
-/

/-! ## A076475.P15691003324062443174

`A006530(A094144(3*n+5)-A213998(n))`
-/

namespace A076475.P15691003324062443174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A094144 (3 * n + 5) - A213998 n).toNat

end

end A076475.P15691003324062443174

/-!
# A076476: Fractions a(n)/n are such that gcd(a(n),n)=1, a(n) > 0 and a(n) is as small as possible so that the partial sums of the fractions have prime numerator. Let a(1)=1.

The programs for A076476, there is no canonical definition to state claims against.
-/

/-! ## A076476.P12089710188406612198

`gcd(A000196((n+1)*Δ[n^3]), A095296(n+1))`
-/

namespace A076476.P12089710188406612198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000196 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat) (A095296 (n + 1))

end

end A076476.P12089710188406612198

/-! ## A076476.P761891480173233111

`and(A122997(n), A183164(A183158(n)))`
-/

namespace A076476.P761891480173233111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122997 n) (A183164 (A183158 n).toNat)

end

end A076476.P761891480173233111

/-! ## A076476.P16698166556356894916

`A374470(A018910(n)*A158919(2*n+3))`
-/

namespace A076476.P16698166556356894916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374470 (A018910 n * A158919 (2 * n + 3)).toNat

end

end A076476.P16698166556356894916

/-!
# A076478: The binary Champernowne sequence: concatenate binary vectors of lengths 1, 2, 3, ... in numerical order.

The programs for A076478, there is no canonical definition to state claims against.
-/

/-! ## A076478.P17925837613970379225

`log2(A392106(n))`
-/

namespace A076478.P17925837613970379225
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A392106 n : ℝ)

end

end A076478.P17925837613970379225

/-! ## A076478.P8364126392561178382

`char[A271728(n+1)]`
-/

namespace A076478.P8364126392561178382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A076478.P8364126392561178382

/-! ## A076478.P15224894831861175594

`Δ[fp[A206446(n+1)]]`
-/

namespace A076478.P15224894831861175594
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206446 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A076478.P15224894831861175594

/-! ## A076478.P4690733294466202802

`(1-Δ[A277914(n)])/2`
-/

namespace A076478.P4690733294466202802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277914 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A076478.P4690733294466202802

/-! ## A076478.P9461057553876889954

`A392106(char[2]+n)-1`
-/

namespace A076478.P9461057553876889954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392106 ((if ∃ j, f1 j = n then 1 else 0) + n) - 1

end

end A076478.P9461057553876889954

/-! ## A076478.P1405671988199984268

`C(A392106(char[10]+n), 2)`
-/

namespace A076478.P1405671988199984268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A392106 ((if ∃ j, f1 j = n then 1 else 0) + n)).toNat 2

end

end A076478.P1405671988199984268

/-! ## A076478.P6464944737331995062

`A319954(lt[A319954(n), 2])`
-/

namespace A076478.P6464944737331995062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319954 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319954 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A076478.P6464944737331995062

/-! ## A076478.P11984906312773566643

`A000328(n)%A392106(n)`
-/

namespace A076478.P11984906312773566643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000328 n) (A392106 n)

end

end A076478.P11984906312773566643

/-! ## A076478.P13175633064021786681

`A000466(n)%A392106(n)`
-/

namespace A076478.P13175633064021786681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000466 n) (A392106 n)

end

end A076478.P13175633064021786681

/-! ## A076478.P13844534476242605362

`A000605(n)%A392106(n)`
-/

namespace A076478.P13844534476242605362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000605 n) (A392106 n)

end

end A076478.P13844534476242605362

/-! ## A076478.P1676874528169155359

`A001148(n)%A392106(n)`
-/

namespace A076478.P1676874528169155359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001148 n) (A392106 n)

end

end A076478.P1676874528169155359

/-! ## A076478.P1105047980225611653

`A001218(n)%A392106(n)`
-/

namespace A076478.P1105047980225611653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001218 n) (A392106 n)

end

end A076478.P1105047980225611653

/-! ## A076478.P1248959482185959696

`A001513(n)%A392106(n)`
-/

namespace A076478.P1248959482185959696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A392106 n)

end

end A076478.P1248959482185959696

/-! ## A076478.P7178274354425057971

`A001520(n)%A392106(n)`
-/

namespace A076478.P7178274354425057971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001520 n) (A392106 n)

end

end A076478.P7178274354425057971

/-! ## A076478.P3856304216572542920

`A001533(n)%A392106(n)`
-/

namespace A076478.P3856304216572542920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001533 n) (A392106 n)

end

end A076478.P3856304216572542920

/-! ## A076478.P1392577893070874680

`A001535(n)%A392106(n)`
-/

namespace A076478.P1392577893070874680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001535 n) (A392106 n)

end

end A076478.P1392577893070874680

/-! ## A076478.P8680292367837459448

`A001538(n)%A392106(n)`
-/

namespace A076478.P8680292367837459448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A392106 n)

end

end A076478.P8680292367837459448

/-! ## A076478.P6676937588147433138

`A008379(n)%A392106(n)`
-/

namespace A076478.P6676937588147433138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008379 n) (A392106 n)

end

end A076478.P6676937588147433138

/-! ## A076478.P3177360501423479082

`A016760(n)%A392106(n)`
-/

namespace A076478.P3177360501423479082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016760 n) (A392106 n)

end

end A076478.P3177360501423479082

/-! ## A076478.P10538459789613431863

`A016761(n)%A392106(n)`
-/

namespace A076478.P10538459789613431863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016761 n) (A392106 n)

end

end A076478.P10538459789613431863

/-!
# A076479: a(n) = mu(rad(n)), where mu is the Moebius-function (A008683) and rad is the radical or squarefree kernel (A007947).

The programs for A076479, the canonical program `A076479.P18446228537952467876` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076479 has offset 1).

The definition of A076479 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008683(A007947(n+1))` (program `A076479.P18446228537952467876`, by `A076479.P18446228537952467876.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A076479.P10025313382514299279

`(-1)^A001221(n+1)`
-/

namespace A076479.P10025313382514299279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A076479.P10025313382514299279

namespace A076479

/-- `(-1)^A001221(n+1)` -/
def P10025313382514299279.Spec : Prop :=
  ∀ n, P10025313382514299279.a n = (A076479 (n + 1) : ℚ)

end A076479

/-! ## A076479.P18446228537952467876

`A008683(A007947(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A076479

/-- `A008683(A007947(n+1))` -/
def P18446228537952467876.Spec : Prop :=
  ∀ n, P18446228537952467876.a n = A076479 (n + 1)

theorem P18446228537952467876.correct : P18446228537952467876.Spec := by
  intro n
  simp only [A076479, Nat.add_sub_cancel]

end A076479

/-! ## A076479.P18016982937996677263

`∑{d}[n+1, A008683(#)*A000005(#)]`
-/

namespace A076479.P18016982937996677263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A000005 d

end

end A076479.P18016982937996677263

namespace A076479

/-- `∑{d}[n+1, A008683(#)*A000005(#)]` -/
def P18016982937996677263.Spec : Prop :=
  ∀ n, P18016982937996677263.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P3383035591371858538

`(n+1)*A023900(n+1)/(A000010(n+1)*A007947(n+1))`
-/

namespace A076479.P3383035591371858538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A023900 (n + 1) : ℚ) / (A000010 (n + 1) * A007947 (n + 1) : ℚ)

end

end A076479.P3383035591371858538

namespace A076479

/-- `(n+1)*A023900(n+1)/(A000010(n+1)*A007947(n+1))` -/
def P3383035591371858538.Spec : Prop :=
  ∀ n, P3383035591371858538.a n = (A076479 (n + 1) : ℚ)

end A076479

/-! ## A076479.P10841119584018947134

`∏{p}[n+1, -1%#]`
-/

namespace A076479.P10841119584018947134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.tmod (-1) (p : ℤ)

end

end A076479.P10841119584018947134

namespace A076479

/-- `∏{p}[n+1, -1%#]` -/
def P10841119584018947134.Spec : Prop :=
  ∀ n, P10841119584018947134.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P9125624365400790864

`∏{p}[n+1, or(#, -1)]`
-/

namespace A076479.P9125624365400790864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.lor (p : ℤ) (-1)

end

end A076479.P9125624365400790864

namespace A076479

/-- `∏{p}[n+1, or(#, -1)]` -/
def P9125624365400790864.Spec : Prop :=
  ∀ n, P9125624365400790864.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P11439540834760723533

`∏{e}[n+1, or(#, -1)]`
-/

namespace A076479.P11439540834760723533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.lor (Nat.factorization (f1 n) p : ℤ) (-1)

end

end A076479.P11439540834760723533

namespace A076479

/-- `∏{e}[n+1, or(#, -1)]` -/
def P11439540834760723533.Spec : Prop :=
  ∀ n, P11439540834760723533.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P17518524557538142455

`∏{e}[∏{p}[n+1, #], -#]`
-/

namespace A076479.P17518524557538142455
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p : ℤ))

end

end A076479.P17518524557538142455

namespace A076479

/-- `∏{e}[∏{p}[n+1, #], -#]` -/
def P17518524557538142455.Spec : Prop :=
  ∀ n, P17518524557538142455.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P15664302954808790367

`∏{p}[n+1, -floor(atan(#))]`
-/

namespace A076479.P15664302954808790367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌊Real.arctan (p : ℝ)⌋)

end

end A076479.P15664302954808790367

namespace A076479

/-- `∏{p}[n+1, -floor(atan(#))]` -/
def P15664302954808790367.Spec : Prop :=
  ∀ n, P15664302954808790367.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P15905287812498842329

`∏{p}[n+1, ceil(atan(-#))]`
-/

namespace A076479.P15905287812498842329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈Real.arctan (-(p : ℤ) : ℝ)⌉

end

end A076479.P15905287812498842329

namespace A076479

/-- `∏{p}[n+1, ceil(atan(-#))]` -/
def P15905287812498842329.Spec : Prop :=
  ∀ n, P15905287812498842329.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P18090158014741294370

`∏{e}[n+1, floor(tanh(-#))]`
-/

namespace A076479.P18090158014741294370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊Real.tanh (-(Nat.factorization (f1 n) p : ℤ) : ℝ)⌋

end

end A076479.P18090158014741294370

namespace A076479

/-- `∏{e}[n+1, floor(tanh(-#))]` -/
def P18090158014741294370.Spec : Prop :=
  ∀ n, P18090158014741294370.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P17535732925426308095

`∏{p}[n+1, floor(acot(-#))]`
-/

namespace A076479.P17535732925426308095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊SequenceMachineLib.acot (-(p : ℤ) : ℝ)⌋

end

end A076479.P17535732925426308095

namespace A076479

/-- `∏{p}[n+1, floor(acot(-#))]` -/
def P17535732925426308095.Spec : Prop :=
  ∀ n, P17535732925426308095.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P10313210951945838374

`∏{e}[n+1, -ceil(tanh(#))]`
-/

namespace A076479.P10313210951945838374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌈Real.tanh (Nat.factorization (f1 n) p : ℝ)⌉)

end

end A076479.P10313210951945838374

namespace A076479

/-- `∏{e}[n+1, -ceil(tanh(#))]` -/
def P10313210951945838374.Spec : Prop :=
  ∀ n, P10313210951945838374.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P2439685792153248467

`∏{p}[n+1, -ceil(acot(#))]`
-/

namespace A076479.P2439685792153248467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌈SequenceMachineLib.acot (p : ℝ)⌉)

end

end A076479.P2439685792153248467

namespace A076479

/-- `∏{p}[n+1, -ceil(acot(#))]` -/
def P2439685792153248467.Spec : Prop :=
  ∀ n, P2439685792153248467.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P11581598819720408978

`round(tanh(∏{e}[n+1, -#]))`
-/

namespace A076479.P11581598819720408978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p : ℤ)) : ℤ) : ℝ))

end

end A076479.P11581598819720408978

namespace A076479

/-- `round(tanh(∏{e}[n+1, -#]))` -/
def P11581598819720408978.Spec : Prop :=
  ∀ n, P11581598819720408978.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P13429131019560200731

`∏{e}[n+1, floor(acot(-#))]`
-/

namespace A076479.P13429131019560200731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊SequenceMachineLib.acot (-(Nat.factorization (f1 n) p : ℤ) : ℝ)⌋

end

end A076479.P13429131019560200731

namespace A076479

/-- `∏{e}[n+1, floor(acot(-#))]` -/
def P13429131019560200731.Spec : Prop :=
  ∀ n, P13429131019560200731.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P16386046193159724283

`∏{e}[n+1, -ceil(acot(#))]`
-/

namespace A076479.P16386046193159724283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-⌈SequenceMachineLib.acot (Nat.factorization (f1 n) p : ℝ)⌉)

end

end A076479.P16386046193159724283

namespace A076479

/-- `∏{e}[n+1, -ceil(acot(#))]` -/
def P16386046193159724283.Spec : Prop :=
  ∀ n, P16386046193159724283.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P12379521373685960030

`∏{e}[n+1, floor(log(tanh(#)))]`
-/

namespace A076479.P12379521373685960030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊Real.log (Real.tanh (Nat.factorization (f1 n) p : ℝ))⌋

end

end A076479.P12379521373685960030

namespace A076479

/-- `∏{e}[n+1, floor(log(tanh(#)))]` -/
def P12379521373685960030.Spec : Prop :=
  ∀ n, P12379521373685960030.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P15704312504222086925

`∏{e}[n+1, floor(log2(tanh(#)))]`
-/

namespace A076479.P15704312504222086925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊Real.logb 2 (Real.tanh (Nat.factorization (f1 n) p : ℝ))⌋

end

end A076479.P15704312504222086925

namespace A076479

/-- `∏{e}[n+1, floor(log2(tanh(#)))]` -/
def P15704312504222086925.Spec : Prop :=
  ∀ n, P15704312504222086925.a n = A076479 (n + 1)

end A076479

/-! ## A076479.P12946615125327202011

`∏{p}[n+1, val(#, 4)-1]`
-/

namespace A076479.P12946615125327202011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((SequenceMachineLib.valuation p 4 : ℤ) - 1)

end

end A076479.P12946615125327202011

namespace A076479

/-- `∏{p}[n+1, val(#, 4)-1]` -/
def P12946615125327202011.Spec : Prop :=
  ∀ n, P12946615125327202011.a n = A076479 (n + 1)

end A076479

/-!
# A076480: a(n) = n + mu(rad(n)), where mu is the Moebius function (A008683) and rad is the squarefree kernel (A007947).

The programs for A076480, the canonical program `A076480.P10424802180982606361` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076480 has offset 1).

The definition of A076480 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+A008683(A007947(n+1))` (program `A076480.P10424802180982606361`, by `A076480.P10424802180982606361.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A076480.P9696198196575401842

`n+1+A076479(n+1)`
-/

namespace A076480.P9696198196575401842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A076479 (n + 1)

end

end A076480.P9696198196575401842

namespace A076480

/-- `n+1+A076479(n+1)` -/
def P9696198196575401842.Spec : Prop :=
  ∀ n, P9696198196575401842.a n = A076480 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9696198196575401842.correct : P9696198196575401842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A076480] [A076480.P9696198196575401842.a, A076480.P10424802180982606361.a] [A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A076479, A076479.P18446228537952467876.a]

end A076480

/-! ## A076480.P1343533207803942157

`n+1+(-1)^A001221(n+1)`
-/

namespace A076480.P1343533207803942157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) + (-1 : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A076480.P1343533207803942157

namespace A076480

/-- `n+1+(-1)^A001221(n+1)` -/
def P1343533207803942157.Spec : Prop :=
  ∀ n, P1343533207803942157.a n = (A076480 (n + 1) : ℚ)

end A076480

/-! ## A076480.P10424802180982606361

`n+1+A008683(A007947(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A076480

/-- `n+1+A008683(A007947(n+1))` -/
def P10424802180982606361.Spec : Prop :=
  ∀ n, P10424802180982606361.a n = A076480 (n + 1)

theorem P10424802180982606361.correct : P10424802180982606361.Spec := by
  intro n
  simp only [A076480, Nat.add_sub_cancel]

end A076480

/-! ## A076480.P1208807399013905205

`∏{p}[n+1, -1%#]+1+n`
-/

namespace A076480.P1208807399013905205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.tmod (-1) (p : ℤ) + 1 + (n : ℤ)

end

end A076480.P1208807399013905205

namespace A076480

/-- `∏{p}[n+1, -1%#]+1+n` -/
def P1208807399013905205.Spec : Prop :=
  ∀ n, P1208807399013905205.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P18238659360180603703

`∏{p}[n+1, or(#, -1)]+1+n`
-/

namespace A076480.P18238659360180603703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.lor (p : ℤ) (-1) + 1 + (n : ℤ)

end

end A076480.P18238659360180603703

namespace A076480

/-- `∏{p}[n+1, or(#, -1)]+1+n` -/
def P18238659360180603703.Spec : Prop :=
  ∀ n, P18238659360180603703.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P6099457426761152076

`∏{e}[n+1, or(#, -1)]+1+n`
-/

namespace A076480.P6099457426761152076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Int.lor (Nat.factorization (f1 n) p : ℤ) (-1) + 1 + (n : ℤ)

end

end A076480.P6099457426761152076

namespace A076480

/-- `∏{e}[n+1, or(#, -1)]+1+n` -/
def P6099457426761152076.Spec : Prop :=
  ∀ n, P6099457426761152076.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P108506583111730218

`∏{p}[n+1, -gcd(n, #)]+n+1`
-/

namespace A076480.P108506583111730218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.gcd n p : ℤ)) + (n + 1 : ℤ)

end

end A076480.P108506583111730218

namespace A076480

/-- `∏{p}[n+1, -gcd(n, #)]+n+1` -/
def P108506583111730218.Spec : Prop :=
  ∀ n, P108506583111730218.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P11291802796939995892

`∏{e}[∏{p}[n+1, #], -#]+n+1`
-/

namespace A076480.P11291802796939995892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p : ℤ)) + (n + 1 : ℤ)

end

end A076480.P11291802796939995892

namespace A076480

/-- `∏{e}[∏{p}[n+1, #], -#]+n+1` -/
def P11291802796939995892.Spec : Prop :=
  ∀ n, P11291802796939995892.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P11000012239346910172

`∏{p}[n+1, ceil(atan(-#))]+1+n`
-/

namespace A076480.P11000012239346910172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈Real.arctan (-(p : ℤ) : ℝ)⌉ + 1 + (n : ℤ)

end

end A076480.P11000012239346910172

namespace A076480

/-- `∏{p}[n+1, ceil(atan(-#))]+1+n` -/
def P11000012239346910172.Spec : Prop :=
  ∀ n, P11000012239346910172.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P10999572078239310820

`∏{e}[n+1, floor(tanh(-#))]+1+n`
-/

namespace A076480.P10999572078239310820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌊Real.tanh (-(Nat.factorization (f1 n) p : ℤ) : ℝ)⌋ + 1 + (n : ℤ)

end

end A076480.P10999572078239310820

namespace A076480

/-- `∏{e}[n+1, floor(tanh(-#))]+1+n` -/
def P10999572078239310820.Spec : Prop :=
  ∀ n, P10999572078239310820.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P1833460176525116575

`∏{p}[n+1, val(#, 4)-1]+1+n`
-/

namespace A076480.P1833460176525116575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((SequenceMachineLib.valuation p 4 : ℤ) - 1) + 1 + (n : ℤ)

end

end A076480.P1833460176525116575

namespace A076480

/-- `∏{p}[n+1, val(#, 4)-1]+1+n` -/
def P1833460176525116575.Spec : Prop :=
  ∀ n, P1833460176525116575.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P13581115248223166202

`∏{p}[n+1, -#]/∏{p}[n+1, #]+1+n`
-/

namespace A076480.P13581115248223166202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) + 1 + (n : ℚ)

end

end A076480.P13581115248223166202

namespace A076480

/-- `∏{p}[n+1, -#]/∏{p}[n+1, #]+1+n` -/
def P13581115248223166202.Spec : Prop :=
  ∀ n, P13581115248223166202.a n = (A076480 (n + 1) : ℚ)

end A076480

/-! ## A076480.P7863952387292626729

`n+2-2*A092248(n+1)`
-/

namespace A076480.P7863952387292626729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - 2 * A092248 (n + 1)

end

end A076480.P7863952387292626729

namespace A076480

/-- `n+2-2*A092248(n+1)` -/
def P7863952387292626729.Spec : Prop :=
  ∀ n, P7863952387292626729.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P3015452761311763672

`A007423(A007947(n+1))+n`
-/

namespace A076480.P3015452761311763672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007423 (A007947 (n + 1)).toNat + (n : ℤ)

end

end A076480.P3015452761311763672

namespace A076480

/-- `A007423(A007947(n+1))+n` -/
def P3015452761311763672.Spec : Prop :=
  ∀ n, P3015452761311763672.a n = A076480 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3015452761311763672.correct : P3015452761311763672.Spec := by
  intro n
  simp only [A076480, Nat.add_sub_cancel, A076480.P3015452761311763672.a, A076480.P10424802180982606361.a, A007423, A007423.P17981127199039660822.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A076480

/-! ## A076480.P9995696659785696573

`A008836(A034444(n+1))+n+1`
-/

namespace A076480.P9995696659785696573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A034444 (n + 1)).toNat + (n + 1 : ℤ)

end

end A076480.P9995696659785696573

namespace A076480

/-- `A008836(A034444(n+1))+n+1` -/
def P9995696659785696573.Spec : Prop :=
  ∀ n, P9995696659785696573.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P3909136331549580774

`A008836(A383863(n+1))+n+1`
-/

namespace A076480.P3909136331549580774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A383863 (n + 1)).toNat + (n + 1 : ℤ)

end

end A076480.P3909136331549580774

namespace A076480

/-- `A008836(A383863(n+1))+n+1` -/
def P3909136331549580774.Spec : Prop :=
  ∀ n, P3909136331549580774.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P14762721863545748706

`A382883(A007947(A052410(n+1)))+n+1`
-/

namespace A076480.P14762721863545748706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382883 (A007947 (A052410 (n + 1)).toNat).toNat + (n + 1 : ℤ)

end

end A076480.P14762721863545748706

namespace A076480

/-- `A382883(A007947(A052410(n+1)))+n+1` -/
def P14762721863545748706.Spec : Prop :=
  ∀ n, P14762721863545748706.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P17612727662083978680

`A008683(A399747(A074816(n+1)))+n+1`
-/

namespace A076480.P17612727662083978680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A399747 (A074816 (n + 1)).toNat).toNat + (n + 1 : ℤ)

end

end A076480.P17612727662083978680

namespace A076480

/-- `A008683(A399747(A074816(n+1)))+n+1` -/
def P17612727662083978680.Spec : Prop :=
  ∀ n, P17612727662083978680.a n = A076480 (n + 1)

end A076480

/-! ## A076480.P8726236001687537755

`(A299822(n+1)+A023900(n+1))/A173557(n+1)`
-/

namespace A076480.P8726236001687537755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299822 (n + 1) + A023900 (n + 1) : ℚ) / (A173557 (n + 1) : ℚ)

end

end A076480.P8726236001687537755

namespace A076480

/-- `(A299822(n+1)+A023900(n+1))/A173557(n+1)` -/
def P8726236001687537755.Spec : Prop :=
  ∀ n, P8726236001687537755.a n = (A076480 (n + 1) : ℚ)

end A076480

/-! ## A076480.P10042960946935732175

`A355683((n+1)²)+n+1`
-/

namespace A076480.P10042960946935732175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355683 ((n + 1) ^ 2) + (n + 1 : ℤ)

end

end A076480.P10042960946935732175

namespace A076480

/-- `A355683((n+1)²)+n+1` -/
def P10042960946935732175.Spec : Prop :=
  ∀ n, P10042960946935732175.a n = A076480 (n + 1)

end A076480

/-!
# A076481: Primes of the form (3^n-1)/2.

The programs for A076481, there is no canonical definition to state claims against.
-/

/-! ## A076481.P5825336582217153626

`A272106(n+3)`
-/

namespace A076481.P5825336582217153626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272106 (n + 3)

end

end A076481.P5825336582217153626

/-!
# A076482: Triangle with T(n,k)=n!*(k-1)^k/k! where 1<=k<=n.

The programs for A076482, the canonical program `A076482.P14169082891089519918` is in `Seq.B000.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076482 has offset 1).

The definition of A076482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A076482.P14169082891089519918

`(row(n)+1)!*col(n)^(col(n)+1)/(col(n)+1)!`

The canonical program, it is in `Seq.B000.C014`.
-/

namespace A076482

/-- `(row(n)+1)!*col(n)^(col(n)+1)/(col(n)+1)!` -/
def P14169082891089519918.Spec : Prop :=
  ∀ n, P14169082891089519918.a n = (A076482 (n + 1) : ℚ)

end A076482

/-! ## A076482.P17606031891566803029

`A007778(A002262(n))*A173333(n+1)`
-/

namespace A076482.P17606031891566803029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007778 (A002262 n).toNat * A173333 (n + 1)

end

end A076482.P17606031891566803029

namespace A076482

/-- `A007778(A002262(n))*A173333(n+1)` -/
def P17606031891566803029.Spec : Prop :=
  ∀ n, P17606031891566803029.a n = A076482 (n + 1)

end A076482

/-! ## A076482.P12534456767614384731

`A002262(n)^A002260(n+1)*A173333(n+1)`
-/

namespace A076482.P12534456767614384731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n : ℚ) ^ (A002260 (n + 1) : ℤ) * (A173333 (n + 1) : ℚ)

end

end A076482.P12534456767614384731

namespace A076482

/-- `A002262(n)^A002260(n+1)*A173333(n+1)` -/
def P12534456767614384731.Spec : Prop :=
  ∀ n, P12534456767614384731.a n = (A076482 (n + 1) : ℚ)

end A076482

/-! ## A076482.P16008032226247011543

`A243071(col(A001936(n))^col(n))`
-/

namespace A076482.P16008032226247011543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243071 (SequenceMachineLib.triCol (A001936 n).toNat ^ SequenceMachineLib.triCol n)

end

end A076482.P16008032226247011543

namespace A076482

/-- `A243071(col(A001936(n))^col(n))` -/
def P16008032226247011543.Spec : Prop :=
  ∀ n, P16008032226247011543.a n = A076482 (n + 1)

end A076482

/-! ## A076482.P14720782778557073123

`A002262(n)*A317588(A051033(n))`
-/

namespace A076482.P14720782778557073123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n * A317588 (A051033 n).toNat

end

end A076482.P14720782778557073123

namespace A076482

/-- `A002262(n)*A317588(A051033(n))` -/
def P14720782778557073123.Spec : Prop :=
  ∀ n, P14720782778557073123.a n = A076482 (n + 1)

end A076482

/-!
# A076483: a(n) = n!*Sum_{k=1..n} (k-1)^k/k!.

The programs for A076483, there is no canonical definition to state claims against.
-/

/-! ## A076483.P18319185772701291222

`(n-1)^n+a(n-1)*n` with `a(0)=0`
-/

namespace A076483.P18319185772701291222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 1) ^ n + a (n - 1) * (n : ℤ)

end

end A076483.P18319185772701291222

/-! ## A076483.P7346426789442888473

`(n-1)^n+a(n-1)/n^-1` with `a(0)=0`
-/

namespace A076483.P7346426789442888473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (((n : ℤ) - 1) ^ n : ℚ) + a (n - 1) / (n : ℚ) ^ (-1 : ℤ)

end

end A076483.P7346426789442888473

/-! ## A076483.P8032563413081974534

`A065440(n)+floor(n*a(floor(n²/(n+1))))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A076483.P8032563413081974534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A065440 n + (n : ℤ) * a ⌊(n ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A076483.P8032563413081974534

/-!
# A076484: Balanced numbers k such that 2*k is not a balanced number (k is in A020492, 2*k is not).

The programs for A076484, the canonical program `A076484.P1220177567124665677` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076484 has offset 1).

The definition of A076484 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 109 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076484.P1220177567124665677

`lt[A351114(2*(n+1)), A351114(n+1)]+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A076484

/-- `lt[A351114(2*(n+1)), A351114(n+1)]+1` -/
def P1220177567124665677.Spec : Prop :=
  ∀ n, (P1220177567124665677.a n : ℤ) = A076484 (n + 1)

theorem P1220177567124665677.correct : P1220177567124665677.Spec := by
  intro n
  simp only [A076484, Nat.add_sub_cancel]

end A076484

/-! ## A076484.P8515906705852432262

`A103889(lt[A351114(2*(n+1)), A351114(n+1)])`
-/

namespace A076484.P8515906705852432262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351114 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103889 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A076484.P8515906705852432262

namespace A076484

/-- `A103889(lt[A351114(2*(n+1)), A351114(n+1)])` -/
def P8515906705852432262.Spec : Prop :=
  ∀ n, P8515906705852432262.a n = A076484 (n + 1)

end A076484

/-! ## A076484.P15452633367907167973

`A020492(lt[A196028(n+1), A316428(3*n+4)])`
-/

namespace A076484.P15452633367907167973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316428 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020492 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A076484.P15452633367907167973

namespace A076484

/-- `A020492(lt[A196028(n+1), A316428(3*n+4)])` -/
def P15452633367907167973.Spec : Prop :=
  ∀ n, P15452633367907167973.a n = A076484 (n + 1)

end A076484

/-!
# A076485: Solutions to gcd(sigma(x), phi(x)) > gcd(sigma(core(x)), phi(core(x))), i.e., when A009223(x) > A066086(x) or if A066087(x) > 0.

The programs for A076485, the canonical program `A076485.P11010209865824294629` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076485 has offset 1).

The definition of A076485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1711 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076485.P11010209865824294629

`lt[0, A066087(n+1)]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A076485

/-- `lt[0, A066087(n+1)]+1` -/
def P11010209865824294629.Spec : Prop :=
  ∀ n, (P11010209865824294629.a n : ℤ) = A076485 (n + 1)

theorem P11010209865824294629.correct : P11010209865824294629.Spec := by
  intro n
  simp only [A076485, Nat.add_sub_cancel]

end A076485

/-! ## A076485.P3499932437585306150

`lt[0, A066087(A028310(n))]`
-/

namespace A076485.P3499932437585306150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A076485.P3499932437585306150

namespace A076485

/-- `lt[0, A066087(A028310(n))]` -/
def P3499932437585306150.Spec : Prop :=
  ∀ n, (P3499932437585306150.a n : ℤ) = A076485 (n + 1)

end A076485

/-! ## A076485.P8471180575517499623

`A020725(lt[0, A066087(n+1)])`
-/

namespace A076485.P8471180575517499623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A076485.P8471180575517499623

namespace A076485

/-- `A020725(lt[0, A066087(n+1)])` -/
def P8471180575517499623.Spec : Prop :=
  ∀ n, P8471180575517499623.a n = A076485 (n + 1)

end A076485

/-! ## A076485.P6048722175935410906

`lt[A066086(n+1), A009223(n+1)]+1`
-/

namespace A076485.P6048722175935410906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A076485.P6048722175935410906

namespace A076485

/-- `lt[A066086(n+1), A009223(n+1)]+1` -/
def P6048722175935410906.Spec : Prop :=
  ∀ n, (P6048722175935410906.a n : ℤ) = A076485 (n + 1)

end A076485

/-! ## A076485.P6655797160609733867

`lt[A066086(n+1), A062354(n+1)/A009286(n+1)]+1`
-/

namespace A076485.P6655797160609733867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066086 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062354 (n + 1) : ℚ) / (A009286 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A076485.P6655797160609733867

namespace A076485

/-- `lt[A066086(n+1), A062354(n+1)/A009286(n+1)]+1` -/
def P6655797160609733867.Spec : Prop :=
  ∀ n, (P6655797160609733867.a n : ℤ) = A076485 (n + 1)

end A076485

/-!
# A076486: Solutions to gcd(sigma(x), phi(x)) < gcd(sigma(core(x)), phi(core(x))), i.e., when A009223(x) < A066086(x) or if A066087(x) < 0.

The programs for A076486, the canonical program `A076486.P4890063333090486517` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076486 has offset 1).

The definition of A076486 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076486.P4890063333090486517

`lt[A066087(n+1), 0]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A076486

/-- `lt[A066087(n+1), 0]+1` -/
def P4890063333090486517.Spec : Prop :=
  ∀ n, (P4890063333090486517.a n : ℤ) = A076486 (n + 1)

theorem P4890063333090486517.correct : P4890063333090486517.Spec := by
  intro n
  simp only [A076486, Nat.add_sub_cancel]

end A076486

/-! ## A076486.P15245736598802701029

`lt[A066087(A028310(n)), 0]`
-/

namespace A076486.P15245736598802701029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A076486.P15245736598802701029

namespace A076486

/-- `lt[A066087(A028310(n)), 0]` -/
def P15245736598802701029.Spec : Prop :=
  ∀ n, (P15245736598802701029.a n : ℤ) = A076486 (n + 1)

end A076486

/-! ## A076486.P3621186908741820748

`A020725(lt[A066087(n+1), 0])`
-/

namespace A076486.P3621186908741820748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A076486.P3621186908741820748

namespace A076486

/-- `A020725(lt[A066087(n+1), 0])` -/
def P3621186908741820748.Spec : Prop :=
  ∀ n, P3621186908741820748.a n = A076486 (n + 1)

end A076486

/-! ## A076486.P13139689051440597902

`lt[A009223(n+1), A066086(n+1)]+1`
-/

namespace A076486.P13139689051440597902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A076486.P13139689051440597902

namespace A076486

/-- `lt[A009223(n+1), A066086(n+1)]+1` -/
def P13139689051440597902.Spec : Prop :=
  ∀ n, (P13139689051440597902.a n : ℤ) = A076486 (n + 1)

end A076486

/-! ## A076486.P16509999344997820474

`lt[A066087(A000007(n)+n), 0]`
-/

namespace A076486.P16509999344997820474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A076486.P16509999344997820474

namespace A076486

/-- `lt[A066087(A000007(n)+n), 0]` -/
def P16509999344997820474.Spec : Prop :=
  ∀ n, (P16509999344997820474.a n : ℤ) = A076486 (n + 1)

end A076486

/-!
# A076487: Solutions to gcd(sigma(x), phi(x)) = gcd(sigma(core(x)), phi(core(x))), i.e., when A009223(x) = A066086(x) or if A066087(x) = 0.

The programs for A076487, the canonical program `A076487.P7768883942015088144` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076487 has offset 1).

The definition of A076487 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7060 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076487.P13515941494864378434

`∪[A005117(n+1), A076488(n+1)]`
-/

namespace A076487.P13515941494864378434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076488 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A076487.P13515941494864378434

namespace A076487

/-- `∪[A005117(n+1), A076488(n+1)]` -/
def P13515941494864378434.Spec : Prop :=
  ∀ n, (P13515941494864378434.a n : ℤ) = A076487 (n + 1)

end A076487

/-! ## A076487.P7768883942015088144

`eq[0, A066087(1+n)]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A076487

/-- `eq[0, A066087(1+n)]+1` -/
def P7768883942015088144.Spec : Prop :=
  ∀ n, (P7768883942015088144.a n : ℤ) = A076487 (n + 1)

theorem P7768883942015088144.correct : P7768883942015088144.Spec := by
  intro n
  simp only [A076487, Nat.add_sub_cancel]

end A076487

/-! ## A076487.P3788814859373750715

`record[gcd(A000027(n+1), A066087(n+1))]`
-/

namespace A076487.P3788814859373750715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A066087 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076487.P3788814859373750715

namespace A076487

/-- `record[gcd(A000027(n+1), A066087(n+1))]` -/
def P3788814859373750715.Spec : Prop :=
  ∀ n, (P3788814859373750715.a n : ℤ) = A076487 (n + 1)

end A076487

/-! ## A076487.P5287115524506795315

`eq[A009223(1+n), A066086(n+1)]+1`
-/

namespace A076487.P5287115524506795315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009223 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066086 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A076487.P5287115524506795315

namespace A076487

/-- `eq[A009223(1+n), A066086(n+1)]+1` -/
def P5287115524506795315.Spec : Prop :=
  ∀ n, (P5287115524506795315.a n : ℤ) = A076487 (n + 1)

end A076487

/-! ## A076487.P6315484707698223757

`record[n+1-∑{d}[A066087(n+1), A000203(#+1)]]`
-/

namespace A076487.P6315484707698223757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ d ∈ Nat.divisors (f2 n).natAbs, A000203 (d + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076487.P6315484707698223757

namespace A076487

/-- `record[n+1-∑{d}[A066087(n+1), A000203(#+1)]]` -/
def P6315484707698223757.Spec : Prop :=
  ∀ n, P6315484707698223757.a n = A076487 (n + 1)

end A076487

/-! ## A076487.P10266385932724616665

`record[n+1-∑{d}[A066087(n+1), A001157(#+1)]]`
-/

namespace A076487.P10266385932724616665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ d ∈ Nat.divisors (f2 n).natAbs, A001157 (d + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076487.P10266385932724616665

namespace A076487

/-- `record[n+1-∑{d}[A066087(n+1), A001157(#+1)]]` -/
def P10266385932724616665.Spec : Prop :=
  ∀ n, P10266385932724616665.a n = A076487 (n + 1)

end A076487

/-! ## A076487.P11964013364324767277

`record[n+1-∑{d}[A066087(n+1), A048250(#+1)]]`
-/

namespace A076487.P11964013364324767277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ d ∈ Nat.divisors (f2 n).natAbs, A048250 (d + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076487.P11964013364324767277

namespace A076487

/-- `record[n+1-∑{d}[A066087(n+1), A048250(#+1)]]` -/
def P11964013364324767277.Spec : Prop :=
  ∀ n, P11964013364324767277.a n = A076487 (n + 1)

end A076487

/-!
# A076488: Nonsquarefree solutions to gcd(sigma(x), phi(x)) = gcd(sigma(core(x)), Phi(core(x))), i.e., when A009223(x) = A066086(x) or if A066087(x)=0 and mu(x)=0.

The programs for A076488, the canonical program `A076488.P10336001382820436641` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A076488 has offset 1).

The definition of A076488 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1372 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A076488.P10336001382820436641

`record[A105570(A076487(n+4))]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A076488

/-- `record[A105570(A076487(n+4))]` -/
def P10336001382820436641.Spec : Prop :=
  ∀ n, P10336001382820436641.a n = A076488 (n + 1)

theorem P10336001382820436641.correct : P10336001382820436641.Spec := by
  intro n
  simp only [A076488, Nat.add_sub_cancel]

end A076488

/-! ## A076488.P10165843430837049030

`filter[A076487(2+n), A087049(#)]`
-/

namespace A076488.P10165843430837049030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076487 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A076488.P10165843430837049030

namespace A076488

/-- `filter[A076487(2+n), A087049(#)]` -/
def P10165843430837049030.Spec : Prop :=
  ∀ n, P10165843430837049030.a n = A076488 (n + 1)

end A076488

/-! ## A076488.P3897596155841647358

`∩[A013929(n+1), A076487(n+1)]`
-/

namespace A076488.P3897596155841647358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A076488.P3897596155841647358

namespace A076488

/-- `∩[A013929(n+1), A076487(n+1)]` -/
def P3897596155841647358.Spec : Prop :=
  ∀ n, (P3897596155841647358.a n : ℤ) = A076488 (n + 1)

end A076488

/-! ## A076488.P1241016028414113138

`filter[A076487(n+1), A107078(#)]`
-/

namespace A076488.P1241016028414113138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076487 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A107078 (f1 j).toNat = 1) n)

end

end A076488.P1241016028414113138

namespace A076488

/-- `filter[A076487(n+1), A107078(#)]` -/
def P1241016028414113138.Spec : Prop :=
  ∀ n, P1241016028414113138.a n = A076488 (n + 1)

end A076488

/-! ## A076488.P9274163133557307441

`eq[A008966(n+1), A066087(n+1)]+1`
-/

namespace A076488.P9274163133557307441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A076488.P9274163133557307441

namespace A076488

/-- `eq[A008966(n+1), A066087(n+1)]+1` -/
def P9274163133557307441.Spec : Prop :=
  ∀ n, (P9274163133557307441.a n : ℤ) = A076488 (n + 1)

end A076488

/-! ## A076488.P12158111747323083992

`eq[A066087(n+1), A097945(n+1)]+1`
-/

namespace A076488.P12158111747323083992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097945 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A076488.P12158111747323083992

namespace A076488

/-- `eq[A066087(n+1), A097945(n+1)]+1` -/
def P12158111747323083992.Spec : Prop :=
  ∀ n, (P12158111747323083992.a n : ℤ) = A076488 (n + 1)

end A076488

/-! ## A076488.P16007143495438645600

`eq[cos(A066087(n+1)), A249442(n+1)]+1`
-/

namespace A076488.P16007143495438645600
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (A066087 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249442 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n + 1

end

end A076488.P16007143495438645600

namespace A076488

/-- `eq[cos(A066087(n+1)), A249442(n+1)]+1` -/
def P16007143495438645600.Spec : Prop :=
  ∀ n, (P16007143495438645600.a n : ℤ) = A076488 (n + 1)

end A076488

/-! ## A076488.P8909494425404611880

`A113484(eq[A008966(n+1), A066087(n+1)])`
-/

namespace A076488.P8909494425404611880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113484 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A076488.P8909494425404611880

namespace A076488

/-- `A113484(eq[A008966(n+1), A066087(n+1)])` -/
def P8909494425404611880.Spec : Prop :=
  ∀ n, P8909494425404611880.a n = A076488 (n + 1)

end A076488

/-!
# A076489: Number of common (distinct) digits of consecutive natural numbers.

The programs for A076489, there is no canonical definition to state claims against.
-/

/-! ## A076489.P6407539227188806713

`A000120(and(A086066(1+n), A086066(n)))`
-/

namespace A076489.P6407539227188806713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (A086066 (1 + n)) (A086066 n)).toNat

end

end A076489.P6407539227188806713

/-! ## A076489.P16629040358938425762

`A207328(and(A086066(1+n), A086066(n)))`
-/

namespace A076489.P16629040358938425762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207328 (Int.land (A086066 (1 + n)) (A086066 n)).toNat

end

end A076489.P16629040358938425762

/-! ## A076489.P12030323403889943997

`A048881(2*and(A086066(n+1), A086066(n)))`
-/

namespace A076489.P12030323403889943997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (2 * Int.land (A086066 (n + 1)) (A086066 n)).toNat

end

end A076489.P12030323403889943997

/-! ## A076489.P2205294752417671191

`A004216(or(A004151(n+1), A111616(n+1)))`
-/

namespace A076489.P2205294752417671191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (Int.lor (A004151 (n + 1)) (A111616 (n + 1))).toNat

end

end A076489.P2205294752417671191

/-! ## A076489.P14598241623799199040

`A004216(or(A004151(n+1), A088951(n)))`
-/

namespace A076489.P14598241623799199040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (Int.lor (A004151 (n + 1)) (A088951 n)).toNat

end

end A076489.P14598241623799199040

/-! ## A076489.P7661389727103018897

`A060576(A111633(n))`
-/

namespace A076489.P7661389727103018897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A111633 n).toNat

end

end A076489.P7661389727103018897

/-! ## A076489.P12024925845533287174

`A075059(n)%A111633(n)`
-/

namespace A076489.P12024925845533287174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075059 n) (A111633 n)

end

end A076489.P12024925845533287174

/-! ## A076489.P9133929685251122399

`A174692(n)%A111633(n)`
-/

namespace A076489.P9133929685251122399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A174692 n) (A111633 n)

end

end A076489.P9133929685251122399

/-! ## A076489.P13489585906451152672

`A178334(n)%A111633(n)`
-/

namespace A076489.P13489585906451152672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A178334 n) (A111633 n)

end

end A076489.P13489585906451152672

/-!
# A076490: Number of common (distinct) digits of consecutive prime numbers.

The programs for A076490, there is no canonical definition to state claims against.
-/

/-! ## A076490.P12434161939521771803

`A179081(A063008(n+4)/2)`
-/

namespace A076490.P12434161939521771803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179081 (SequenceMachineLib.roundAway ((A063008 (n + 4) : ℚ) / 2)).toNat

end

end A076490.P12434161939521771803

/-! ## A076490.P12750022553626421271

`A130845(A182709(n+1))%2`
-/

namespace A076490.P12750022553626421271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130845 (A182709 (n + 1)).toNat) 2

end

end A076490.P12750022553626421271

/-! ## A076490.P13884241207569791338

`A007953(A063008(n+4)/2)%2`
-/

namespace A076490.P13884241207569791338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007953 (SequenceMachineLib.roundAway ((A063008 (n + 4) : ℚ) / 2)).toNat) 2

end

end A076490.P13884241207569791338

/-! ## A076490.P1291997290108953125

`A092196(A063008(n+4)/2)%2`
-/

namespace A076490.P1291997290108953125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092196 (SequenceMachineLib.roundAway ((A063008 (n + 4) : ℚ) / 2)).toNat) 2

end

end A076490.P1291997290108953125

/-! ## A076490.P1406533506280363058

`A011673(A005900(n)-A011696(n))`
-/

namespace A076490.P1406533506280363058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011673 (A005900 n - A011696 n).toNat

end

end A076490.P1406533506280363058

/-!
# A076491: a(2*n), a(2*n+1) is the smallest consecutive prime pairs with at least n distinct common decimal digits.

The programs for A076491, there is no canonical definition to state claims against.
-/

/-! ## A076491.P12710492969456989886

`A085306(∑[A237765(n)!])`
-/

namespace A076491.P12710492969456989886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A237765 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085306 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A076491.P12710492969456989886

/-! ## A076491.P8945405682465562607

`p?[A061909(∑[A344912(n)])]`
-/

namespace A076491.P8945405682465562607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344912 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061909 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A076491.P8945405682465562607

/-!
# A076492: Number of common decimal digits of n! and (n+1)!.

The programs for A076492, there is no canonical definition to state claims against.
-/

/-! ## A076492.P13509191454966884316

`A001222(lcm(A002596(n), A034871(n)))`
-/

namespace A076492.P13509191454966884316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lcm (A002596 n) (A034871 n))

end

end A076492.P13509191454966884316

/-!
# A076493: Number of common (distinct) decimal digits of n and n^2.

The programs for A076493, there is no canonical definition to state claims against.
-/

/-! ## A076493.P15504244609135976711

`A000120(and(A086066(n²), A086066(n)))`
-/

namespace A076493.P15504244609135976711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (A086066 (n ^ 2)) (A086066 n)).toNat

end

end A076493.P15504244609135976711

/-! ## A076493.P991774031967557462

`A207328(and(A086066(n²), A086066(n)))`
-/

namespace A076493.P991774031967557462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207328 (Int.land (A086066 (n ^ 2)) (A086066 n)).toNat

end

end A076493.P991774031967557462

/-! ## A076493.P6417450306449805865

`A124768(and(A086066(n²), A086066(n)))`
-/

namespace A076493.P6417450306449805865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 (Int.land (A086066 (n ^ 2)) (A086066 n)).toNat

end

end A076493.P6417450306449805865

/-!
# A076497: Number of primes corresponding to n-th primeval number A072857(n).

The programs for A076497, there is no canonical definition to state claims against.
-/

/-! ## A076497.P6479252909900635317

`A039993(A072857(n+1))`
-/

namespace A076497.P6479252909900635317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039993 (A072857 (n + 1)).toNat

end

end A076497.P6479252909900635317

/-! ## A076497.P15514656359063746505

`record[A328516(n)]`
-/

namespace A076497.P15514656359063746505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328516 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076497.P15514656359063746505

/-! ## A076497.P15189919531635573256

`record[A039993(n+1)]`
-/

namespace A076497.P15189919531635573256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076497.P15189919531635573256

/-! ## A076497.P17285512671444661085

`record[A347337(n+1)%A052938(n)]`
-/

namespace A076497.P17285512671444661085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A347337 (n + 1)) (A052938 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A076497.P17285512671444661085

/-!
# A076498: Class number h(p) of real quadratic field Q(sqrt(p)) where p is n-th prime == 1 mod 4.

The programs for A076498, there is no canonical definition to state claims against.
-/

/-! ## A076498.P14625780094172494568

`A355879(A080147(1+n))`
-/

namespace A076498.P14625780094172494568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355879 (A080147 (1 + n)).toNat

end

end A076498.P14625780094172494568

/-! ## A076498.P5585508581839422566

`runs[fp[A076499(n+1)]]`
-/

namespace A076498.P5585508581839422566
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076499 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A076498.P5585508581839422566

/-! ## A076498.P17792142476364522557

`A202053(p?[4*n+1])`
-/

namespace A076498.P17792142476364522557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A076498.P17792142476364522557

/-! ## A076498.P15820449644637650784

`abs(A039958(p?[A039955(n+1)]))`
-/

namespace A076498.P15820449644637650784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039955 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A039958 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat|

end

end A076498.P15820449644637650784

/-! ## A076498.P18224913903538251963

`gcd(A014344(n), A238476(n+1))`
-/

namespace A076498.P18224913903538251963
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014344 n) (A238476 (n + 1))

end

end A076498.P18224913903538251963

/-!
# A076499: Partial sums of A076498.

The programs for A076499, there is no canonical definition to state claims against.
-/

/-! ## A076499.P197366945386388217

`∑[A076498(1+n)]`
-/

namespace A076499.P197366945386388217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076498 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076499.P197366945386388217

/-! ## A076499.P7892810057459490666

`A076498(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A076499.P7892810057459490666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076498 (n + 1) + a (n - 1)

end

end A076499.P7892810057459490666

/-! ## A076499.P7737569718477958444

`∑[A355879(A080147(1+n))]`
-/

namespace A076499.P7737569718477958444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355879 (A080147 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076499.P7737569718477958444

/-! ## A076499.P7588664171468972547

`∑[A202053(p?[4*n+1])]`
-/

namespace A076499.P7588664171468972547
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076499.P7588664171468972547

/-! ## A076499.P11393320273560323168

`∑[A202053(A002144(1+n))]`
-/

namespace A076499.P11393320273560323168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (A002144 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076499.P11393320273560323168

/-! ## A076499.P943436906285963308

`∑[A202053(A152680(n+1)+1)]`
-/

namespace A076499.P943436906285963308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (A152680 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A076499.P943436906285963308

