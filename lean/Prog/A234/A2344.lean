import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C046
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C003
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A234400: Number of (n+1)X(1+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12.

The programs for A234400, there is no canonical definition to state claims against.
-/

/-! ## A234400.P2236681665874232381

`A234405(∑[n]+1)`
-/

namespace A234400.P2236681665874232381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234405 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234400.P2236681665874232381

/-! ## A234400.P11775714365816106621

`record[gcd(A004247(n), A234405(n+1))]`
-/

namespace A234400.P11775714365816106621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004247 n) (A234405 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234400.P11775714365816106621

/-! ## A234400.P6841479953643167905

`record[root(A234405(n+1), A211836(n+1))]`
-/

namespace A234400.P6841479953643167905
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234405 (n + 1) : ℝ) ^ (1 / (A211836 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234400.P6841479953643167905

/-! ## A234400.P7745525178570359169

`record[root(A234405(n+1), A284949(n+1))]`
-/

namespace A234400.P7745525178570359169
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234405 (n + 1) : ℝ) ^ (1 / (A284949 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234400.P7745525178570359169

/-!
# A234401: Number of (n+1)X(2+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12.

The programs for A234401, there is no canonical definition to state claims against.
-/

/-! ## A234401.P7330679079474638900

`A234405(∑[n+1]+2)`
-/

namespace A234401.P7330679079474638900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234405 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234401.P7330679079474638900

/-! ## A234401.P7141995727348935619

`record[root(A234405(n+2), A211836(n+1))]`
-/

namespace A234401.P7141995727348935619
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234405 (n + 2) : ℝ) ^ (1 / (A211836 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234401.P7141995727348935619

/-!
# A234402: Number of (n+1)X(3+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12.

The programs for A234402, there is no canonical definition to state claims against.
-/

/-! ## A234402.P2039818844546975491

`A234405(∑[n+2]+4)`
-/

namespace A234402.P2039818844546975491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234405 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234402.P2039818844546975491

/-!
# A234403: Number of (n+1)X(4+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12.

The programs for A234403, there is no canonical definition to state claims against.
-/

/-! ## A234403.P4329411696047347307

`A234405(A141214(n)+7)`
-/

namespace A234403.P4329411696047347307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234405 (A141214 n + 7).toNat

end

end A234403.P4329411696047347307

/-! ## A234403.P319174486734564964

`A234405(A141214(n+1))`
-/

namespace A234403.P319174486734564964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234405 (A141214 (n + 1)).toNat

end

end A234403.P319174486734564964

/-!
# A234406: Number of (n+1)X(1+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12 and no adjacent elements equal.

The programs for A234406, there is no canonical definition to state claims against.
-/

/-! ## A234406.P18165981759528137150

`A234412(∑[n]+1)`
-/

namespace A234406.P18165981759528137150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234406.P18165981759528137150

/-! ## A234406.P2875534493515734309

`record[A010054(n)*A234412(n+1)]`
-/

namespace A234406.P2875534493515734309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A234412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234406.P2875534493515734309

/-! ## A234406.P12448093114754990859

`record[A103451(n)*A234412(n+1)]`
-/

namespace A234406.P12448093114754990859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A234412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234406.P12448093114754990859

/-! ## A234406.P15285360374583518932

`record[A234412(n+1)/A168551(n)]`
-/

namespace A234406.P15285360374583518932
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234412 (n + 1) : ℚ) / (A168551 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234406.P15285360374583518932

/-!
# A234407: Number of (n+1)X(2+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12 and no adjacent elements equal.

The programs for A234407, there is no canonical definition to state claims against.
-/

/-! ## A234407.P13695473130846311108

`A234412(∑[n+1]+2)`
-/

namespace A234407.P13695473130846311108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234407.P13695473130846311108

/-! ## A234407.P489270739832856676

`record[A010054(n)*A234412(n+2)]`
-/

namespace A234407.P489270739832856676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A234412 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234407.P489270739832856676

/-! ## A234407.P12396776847874601565

`record[A234412(Δ[A003453(n+5)])]`
-/

namespace A234407.P12396776847874601565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234407.P12396776847874601565

/-!
# A234408: Number of (n+1)X(3+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12 and no adjacent elements equal.

The programs for A234408, there is no canonical definition to state claims against.
-/

/-! ## A234408.P5085108240674412241

`A234412(∑[n+2]+4)`
-/

namespace A234408.P5085108240674412241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234408.P5085108240674412241

/-!
# A234409: Number of (n+1)X(4+1) 0..6 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 12 and no adjacent elements equal.

The programs for A234409, there is no canonical definition to state claims against.
-/

/-! ## A234409.P17964964066184991443

`A234412(A141214(n)+7)`
-/

namespace A234409.P17964964066184991443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (A141214 n + 7).toNat

end

end A234409.P17964964066184991443

/-! ## A234409.P14849385742940784246

`A234412(A055998(n+2))`
-/

namespace A234409.P14849385742940784246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (A055998 (n + 2)).toNat

end

end A234409.P14849385742940784246

/-!
# A234410: Number of (n+1) X (5+1) 0..6 arrays with every 2 X 2 subblock having the sum of the absolute values of the edge differences equal to 12 and no adjacent elements equal.

The programs for A234410, there is no canonical definition to state claims against.
-/

/-! ## A234410.P12847085799039516544

`A234412(A374005(n+1))`
-/

namespace A234410.P12847085799039516544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234412 (A374005 (n + 1)).toNat

end

end A234410.P12847085799039516544

/-!
# A234413: Number of (n+1)X(n+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234413, there is no canonical definition to state claims against.
-/

/-! ## A234413.P16981193664194858484

`A234421((n+1)²+n²)`
-/

namespace A234413.P16981193664194858484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 ((n + 1) ^ 2 + n ^ 2)

end

end A234413.P16981193664194858484

/-!
# A234414: Number of (n+1) X (1+1) 0..7 arrays with every 2 X 2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234414, there is no canonical definition to state claims against.
-/

/-! ## A234414.P10988382092630260943

`A234421(∑[n]+1)`
-/

namespace A234414.P10988382092630260943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234414.P10988382092630260943

/-! ## A234414.P7110522910363651447

`record[A176270(n)*A234421(n+1)]`
-/

namespace A234414.P7110522910363651447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176270 n * A234421 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234414.P7110522910363651447

/-! ## A234414.P10309944759674210281

`record[gcd(A002262(n), A234421(n+1))]`
-/

namespace A234414.P10309944759674210281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234421 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234414.P10309944759674210281

/-!
# A234415: Number of (n+1)X(2+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234415, there is no canonical definition to state claims against.
-/

/-! ## A234415.P18254505621367482415

`A234421(∑[n+1]+2)`
-/

namespace A234415.P18254505621367482415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234415.P18254505621367482415

/-! ## A234415.P9263951519811580075

`record[gcd(A002262(n), A234421(n+2))]`
-/

namespace A234415.P9263951519811580075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234421 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234415.P9263951519811580075

/-! ## A234415.P17978754920986588264

`record[A234421(abs(A201163(n)))]`
-/

namespace A234415.P17978754920986588264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234415.P17978754920986588264

/-! ## A234415.P11769269803185659395

`record[A234421(Δ[A003453(n+5)])]`
-/

namespace A234415.P11769269803185659395
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234415.P11769269803185659395

/-!
# A234416: Number of (n+1)X(3+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234416, there is no canonical definition to state claims against.
-/

/-! ## A234416.P2253520374196274225

`A234421(∑[n+2]+4)`
-/

namespace A234416.P2253520374196274225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234416.P2253520374196274225

/-!
# A234417: Number of (n+1)X(4+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234417, there is no canonical definition to state claims against.
-/

/-! ## A234417.P15196654183742822109

`A234421(A141214(n)+7)`
-/

namespace A234417.P15196654183742822109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (A141214 n + 7).toNat

end

end A234417.P15196654183742822109

/-! ## A234417.P6139285564643404321

`A234421(A141214(n+1))`
-/

namespace A234417.P6139285564643404321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (A141214 (n + 1)).toNat

end

end A234417.P6139285564643404321

/-!
# A234418: Number of (n+1)X(5+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234418, there is no canonical definition to state claims against.
-/

/-! ## A234418.P10689015494249481478

`A234421(eq[7, A066657(n)])`
-/

namespace A234418.P10689015494249481478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A234418.P10689015494249481478

/-! ## A234418.P330080196170956951

`A234421(A374005(n+1))`
-/

namespace A234418.P330080196170956951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (A374005 (n + 1)).toNat

end

end A234418.P330080196170956951

/-!
# A234419: Number of (n+1)X(6+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234419, there is no canonical definition to state claims against.
-/

/-! ## A234419.P3702076024078946475

`A234421(A167499(n+4)+1)`
-/

namespace A234419.P3702076024078946475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (A167499 (n + 4) + 1).toNat

end

end A234419.P3702076024078946475

/-! ## A234419.P9525075999438793302

`A234421(A374007(n+1))`
-/

namespace A234419.P9525075999438793302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (A374007 (n + 1)).toNat

end

end A234419.P9525075999438793302

/-!
# A234420: Number of (n+1)X(7+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234420, there is no canonical definition to state claims against.
-/

/-! ## A234420.P14102214328635365885

`A234421(eq[6, A193592(n)])`
-/

namespace A234420.P14102214328635365885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234421 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A234420.P14102214328635365885

/-!
# A234421: T(n,k)=Number of (n+1)X(k+1) 0..7 arrays with every 2X2 subblock having the absolute values of all six edge and diagonal differences no larger than 1.

The programs for A234421, there is no canonical definition to state claims against.
-/

/-! ## A234421.P18116312426561601523

`A234131(n+1)+A060747(A209829(n+1))`
-/

namespace A234421.P18116312426561601523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234131 (n + 1) + A060747 (A209829 (n + 1)).toNat

end

end A234421.P18116312426561601523

/-! ## A234421.P4488679908503744077

`A302032(A234131(n+1)-A234036(n+1))+A234131(n+1)`
-/

namespace A234421.P4488679908503744077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302032 (A234131 (n + 1) - A234036 (n + 1)).toNat + A234131 (n + 1)

end

end A234421.P4488679908503744077

/-! ## A234421.P1360996971660488021

`A234184(n+1)+A004277(A234184(n+1)-A234036(n+1))`
-/

namespace A234421.P1360996971660488021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234184 (n + 1) + A004277 (A234184 (n + 1) - A234036 (n + 1)).toNat

end

end A234421.P1360996971660488021

/-!
# A234422: Number of primes <= 123...n.

The programs for A234422, the canonical program `A234422.P3597506736073895590` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234422 has offset 1).

The definition of A234422 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A234422.P3597506736073895590

`A000720(A007908(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A234422

/-- `A000720(A007908(n+1))` -/
def P3597506736073895590.Spec : Prop :=
  ∀ n, P3597506736073895590.a n = A234422 (n + 1)

theorem P3597506736073895590.correct : P3597506736073895590.Spec := by
  intro n
  simp only [A234422, Nat.add_sub_cancel]

end A234422

/-!
# A234423: a(n) = the smallest multiple of prime(n) such that a(n) == j-1 (mod j) for each integer j with 1 <= j < prime(n).

The programs for A234423, there is no canonical definition to state claims against.
-/

/-! ## A234423.P1209699958699650311

`or(2, A254939(n+1)-1)`
-/

namespace A234423.P1209699958699650311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A254939 (n + 1) - 1)

end

end A234423.P1209699958699650311

/-! ## A234423.P9393208637002393153

`A254939(n+1)+A077979(n²%(n+1))`
-/

namespace A234423.P9393208637002393153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254939 (n + 1) + A077979 (n ^ 2 % (n + 1))

end

end A234423.P9393208637002393153

/-! ## A234423.P8880115661726698979

`A254939(n+1)+A033999(A000225(n))`
-/

namespace A234423.P8880115661726698979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254939 (n + 1) + A033999 (A000225 n).toNat

end

end A234423.P8880115661726698979

/-! ## A234423.P7797572585296232509

`A254939(n+1)+A062157(A320153(n))`
-/

namespace A234423.P7797572585296232509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254939 (n + 1) + A062157 (A320153 n).toNat

end

end A234423.P7797572585296232509

/-! ## A234423.P8938267078721920655

`A254939(n+1)-A033999(A005897(n))`
-/

namespace A234423.P8938267078721920655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254939 (n + 1) - A033999 (A005897 n).toNat

end

end A234423.P8938267078721920655

/-!
# A234424: Number of (n+1)X(1+1) 0..7 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 14 and no adjacent elements equal.

The programs for A234424, there is no canonical definition to state claims against.
-/

/-! ## A234424.P1107045918500223691

`A234428(∑[n]+1)`
-/

namespace A234424.P1107045918500223691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234424.P1107045918500223691

/-! ## A234424.P17529606145382539189

`record[A010054(n)*A234428(n+1)]`
-/

namespace A234424.P17529606145382539189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A234428 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234424.P17529606145382539189

/-! ## A234424.P9929466986340595147

`record[root(A234428(n+1), A034932(n))]`
-/

namespace A234424.P9929466986340595147
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234428 (n + 1) : ℝ) ^ (1 / (A034932 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234424.P9929466986340595147

/-! ## A234424.P8773628135704580347

`record[gcd(A002262(n), A234428(n+1))]`
-/

namespace A234424.P8773628135704580347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234428 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234424.P8773628135704580347

/-!
# A234425: Number of (n+1)X(2+1) 0..7 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 14 and no adjacent elements equal.

The programs for A234425, there is no canonical definition to state claims against.
-/

/-! ## A234425.P13973755918458264711

`A234428(∑[n+1]+2)`
-/

namespace A234425.P13973755918458264711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234425.P13973755918458264711

/-! ## A234425.P15983473699685167878

`record[gcd(A002262(n), A234428(n+2))]`
-/

namespace A234425.P15983473699685167878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234428 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234425.P15983473699685167878

/-! ## A234425.P7416702637071092104

`record[A234428(abs(A201163(n)))]`
-/

namespace A234425.P7416702637071092104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234425.P7416702637071092104

/-! ## A234425.P18321444108725328501

`record[A234428(A198455(n+1))]`
-/

namespace A234425.P18321444108725328501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234425.P18321444108725328501

/-!
# A234426: Number of (n+1)X(3+1) 0..7 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 14 and no adjacent elements equal.

The programs for A234426, there is no canonical definition to state claims against.
-/

/-! ## A234426.P6143785540618474047

`A234428(∑[n+1]+5+n)`
-/

namespace A234426.P6143785540618474047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 (∑ j ∈ Finset.range (n + 1), f1 j + 5 + n)

end

end A234426.P6143785540618474047

/-! ## A234426.P15773315349509321675

`record[A010054(n+1)*A234428(n+4)]`
-/

namespace A234426.P15773315349509321675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A234428 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234426.P15773315349509321675

/-!
# A234427: Number of (n+1)X(4+1) 0..7 arrays with every 2X2 subblock having the sum of the absolute values of the edge differences equal to 14 and no adjacent elements equal.

The programs for A234427, there is no canonical definition to state claims against.
-/

/-! ## A234427.P5938618411343669572

`A234428(∑[n+3]+7)`
-/

namespace A234427.P5938618411343669572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234428 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A234427.P5938618411343669572

/-!
# A234429: Numbers which are the digital sum of the square of some prime.

The programs for A234429, the canonical program `A234429.P16096563538261635708` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234429 has offset 1).

The definition of A234429 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A234429.P16096563538261635708

`ogf((4-x-x^2-x^3+2x^4)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234429

/-- `ogf((4-x-x^2-x^3+2x^4)/(1-2x+x^2))` -/
def P16096563538261635708.Spec : Prop :=
  ∀ n, P16096563538261635708.a n = A234429 (n + 1)

theorem P16096563538261635708.correct : P16096563538261635708.Spec := by
  intro n
  simp only [A234429, Nat.add_sub_cancel]

end A234429

/-!
# A234431: Numbers that are the sum of 2 successive evil numbers (A001969).

The programs for A234431, the canonical program `A234431.P6979625768694921759` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234431 has offset 1).

The definition of A234431 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A234431.P15596202771646012868

`4*(n+1)+A000120(n)%2+A000120(n+1)%2-2`
-/

namespace A234431.P15596202771646012868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) + Int.tmod (A000120 n) 2 + Int.tmod (A000120 (n + 1)) 2 - 2

end

end A234431.P15596202771646012868

namespace A234431

/-- `4*(n+1)+A000120(n)%2+A000120(n+1)%2-2` -/
def P15596202771646012868.Spec : Prop :=
  ∀ n, P15596202771646012868.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P6979625768694921759

`A001969(n+1)+A001969(n+2)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A234431

/-- `A001969(n+1)+A001969(n+2)` -/
def P6979625768694921759.Spec : Prop :=
  ∀ n, P6979625768694921759.a n = A234431 (n + 1)

theorem P6979625768694921759.correct : P6979625768694921759.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel]

end A234431

/-! ## A234431.P17645808594432208750

`lt[1, -(2*a(and(n, n-1)))]+A341916(n)%2+2*n` with `a(0)=1`
-/

namespace A234431.P17645808594432208750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  -(2 * f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) + (Int.tmod (A341916 n) 2 + (2 * n : ℤ))

end

end A234431.P17645808594432208750

namespace A234431

/-- `lt[1, -(2*a(and(n, n-1)))]+A341916(n)%2+2*n` -/
def P17645808594432208750.Spec : Prop :=
  ∀ n, P17645808594432208750.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P13719728389755994362

`A017137(n)-A234011(n+1)`
-/

namespace A234431.P13719728389755994362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017137 n - A234011 (n + 1)

end

end A234431.P13719728389755994362

namespace A234431

/-- `A017137(n)-A234011(n+1)` -/
def P13719728389755994362.Spec : Prop :=
  ∀ n, P13719728389755994362.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P1336176474085108597

`A092246(n+1)+A036577(n+1)`
-/

namespace A234431.P1336176474085108597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092246 (n + 1) + A036577 (n + 1)

end

end A234431.P1336176474085108597

namespace A234431

/-- `A092246(n+1)+A036577(n+1)` -/
def P1336176474085108597.Spec : Prop :=
  ∀ n, P1336176474085108597.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1336176474085108597.correct : P1336176474085108597.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P1336176474085108597.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A036577, A036577.P861720372246105226.a, A092246, A092246.P10064573919626078015.a, A010060, A010060.P3080921269106500717.a, A029883, A029883.P16402799982168113119.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A007413, A007413.P5220170299432131247.a, A005187, A005187.P3874015513960485494.a, A036585, A036585.P17220132576541787484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P2264256800451757166

`A125592(n+1)+A036585(n+1)`
-/

namespace A234431.P2264256800451757166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1) + A036585 (n + 1)

end

end A234431.P2264256800451757166

namespace A234431

/-- `A125592(n+1)+A036585(n+1)` -/
def P2264256800451757166.Spec : Prop :=
  ∀ n, P2264256800451757166.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P2391253853213794728

`A029883(n+1)+2*A026147(n+1)`
-/

namespace A234431.P2391253853213794728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029883 (n + 1) + 2 * A026147 (n + 1)

end

end A234431.P2391253853213794728

namespace A234431

/-- `A029883(n+1)+2*A026147(n+1)` -/
def P2391253853213794728.Spec : Prop :=
  ∀ n, P2391253853213794728.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2391253853213794728.correct : P2391253853213794728.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P2391253853213794728.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A026147, A026147.P16575442085374687038.a, A029883, A029883.P16402799982168113119.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A036585, A036585.P17220132576541787484.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P6849363936218297113

`2*A140592(n+1)-A007413(n+1)`
-/

namespace A234431.P6849363936218297113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140592 (n + 1) - A007413 (n + 1)

end

end A234431.P6849363936218297113

namespace A234431

/-- `2*A140592(n+1)-A007413(n+1)` -/
def P6849363936218297113.Spec : Prop :=
  ∀ n, P6849363936218297113.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6849363936218297113.correct : P6849363936218297113.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P6849363936218297113.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A007413, A007413.P5220170299432131247.a, A140592, A140592.P9802847602468291615.a, A010060, A010060.P3080921269106500717.a, A036585, A036585.P17220132576541787484.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P11536561948662299484

`A001285(n)+4*n+A001285(n+1)`
-/

namespace A234431.P11536561948662299484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n + ((4 * n : ℤ) + A001285 (n + 1))

end

end A234431.P11536561948662299484

namespace A234431

/-- `A001285(n)+4*n+A001285(n+1)` -/
def P11536561948662299484.Spec : Prop :=
  ∀ n, P11536561948662299484.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11536561948662299484.correct : P11536561948662299484.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P11536561948662299484.a, A234431.P6979625768694921759.a, A001285, A001285.P11616636227895161122.a, A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P11271865344914648977

`4*(n+1)-(A010059(n)+A010059(n+1))`
-/

namespace A234431.P11271865344914648977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - (A010059 n + A010059 (n + 1))

end

end A234431.P11271865344914648977

namespace A234431

/-- `4*(n+1)-(A010059(n)+A010059(n+1))` -/
def P11271865344914648977.Spec : Prop :=
  ∀ n, P11271865344914648977.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11271865344914648977.correct : P11271865344914648977.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P11271865344914648977.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P2022554704828357472

`4*n+2+A010060(n)+A010060(n+1)`
-/

namespace A234431.P2022554704828357472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 2 : ℤ) + (A010060 n + A010060 (n + 1))

end

end A234431.P2022554704828357472

namespace A234431

/-- `4*n+2+A010060(n)+A010060(n+1)` -/
def P2022554704828357472.Spec : Prop :=
  ∀ n, P2022554704828357472.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2022554704828357472.correct : P2022554704828357472.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P2022554704828357472.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P15434930378627130504

`A010060(n+1)+A092246(n+1)+A010059(n)`
-/

namespace A234431.P15434930378627130504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (n + 1) + (A092246 (n + 1) + A010059 n)

end

end A234431.P15434930378627130504

namespace A234431

/-- `A010060(n+1)+A092246(n+1)+A010059(n)` -/
def P15434930378627130504.Spec : Prop :=
  ∀ n, P15434930378627130504.a n = A234431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15434930378627130504.correct : P15434930378627130504.Spec := by
  intro n
  simp only [A234431, Nat.add_sub_cancel, A234431.P15434930378627130504.a, A234431.P6979625768694921759.a, A001969, A001969.P9139304774861292784.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A092246, A092246.P10064573919626078015.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A234431

/-! ## A234431.P12394196434726119988

`A001969(n+2)+comp[xor(n, 2*n+1)]`
-/

namespace A234431.P12394196434726119988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 2) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A234431.P12394196434726119988

namespace A234431

/-- `A001969(n+2)+comp[xor(n, 2*n+1)]` -/
def P12394196434726119988.Spec : Prop :=
  ∀ n, P12394196434726119988.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P13763350515795054656

`A125592(n+1)+A026147(n+2)-A026147(n+1)`
-/

namespace A234431.P13763350515795054656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125592 (n + 1) + (A026147 (n + 2) - A026147 (n + 1))

end

end A234431.P13763350515795054656

namespace A234431

/-- `A125592(n+1)+A026147(n+2)-A026147(n+1)` -/
def P13763350515795054656.Spec : Prop :=
  ∀ n, P13763350515795054656.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P11635626847474105495

`A048724(A006068(n))+A001969(n+2)`
-/

namespace A234431.P11635626847474105495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048724 (A006068 n).toNat + A001969 (n + 2)

end

end A234431.P11635626847474105495

namespace A234431

/-- `A048724(A006068(n))+A001969(n+2)` -/
def P11635626847474105495.Spec : Prop :=
  ∀ n, P11635626847474105495.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P16741116864900068071

`A038556(A038558(n))+A001969(n+2)`
-/

namespace A234431.P16741116864900068071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038556 (A038558 n).toNat + A001969 (n + 2)

end

end A234431.P16741116864900068071

namespace A234431

/-- `A038556(A038558(n))+A001969(n+2)` -/
def P16741116864900068071.Spec : Prop :=
  ∀ n, P16741116864900068071.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P8742907944504680269

`A005681(n+1)+A000069(2*n+1)`
-/

namespace A234431.P8742907944504680269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005681 (n + 1) + A000069 (2 * n + 1)

end

end A234431.P8742907944504680269

namespace A234431

/-- `A005681(n+1)+A000069(2*n+1)` -/
def P8742907944504680269.Spec : Prop :=
  ∀ n, P8742907944504680269.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P502013195040141744

`A029883(2*(n+1))+4*n+3`
-/

namespace A234431.P502013195040141744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029883 (2 * (n + 1)) + (4 * n + 3 : ℤ)

end

end A234431.P502013195040141744

namespace A234431

/-- `A029883(2*(n+1))+4*n+3` -/
def P502013195040141744.Spec : Prop :=
  ∀ n, P502013195040141744.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P16645660376230861365

`A036577(2*(n+1))+2*(2*n+1)`
-/

namespace A234431.P16645660376230861365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036577 (2 * (n + 1)) + (2 * (2 * n + 1) : ℤ)

end

end A234431.P16645660376230861365

namespace A234431

/-- `A036577(2*(n+1))+2*(2*n+1)` -/
def P16645660376230861365.Spec : Prop :=
  ∀ n, P16645660376230861365.a n = A234431 (n + 1)

end A234431

/-! ## A234431.P8463989361124452608

`A010060(n+1)+A000069(2*(n+1))`
-/

namespace A234431.P8463989361124452608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (n + 1) + A000069 (2 * (n + 1))

end

end A234431.P8463989361124452608

namespace A234431

/-- `A010060(n+1)+A000069(2*(n+1))` -/
def P8463989361124452608.Spec : Prop :=
  ∀ n, P8463989361124452608.a n = A234431 (n + 1)

end A234431

/-!
# A234435: Number of (n+1) X (n+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234435, there is no canonical definition to state claims against.
-/

/-! ## A234435.P12638345570910653391

`A234443(∑[4*n]+1)`
-/

namespace A234435.P12638345570910653391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234435.P12638345570910653391

/-! ## A234435.P17568346457602330114

`record[A003982(n)*A234443(n+1)]`
-/

namespace A234435.P17568346457602330114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A234443 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234435.P17568346457602330114

/-! ## A234435.P6279358864194160069

`record[gcd(A037012(n), A234443(n+1))]`
-/

namespace A234435.P6279358864194160069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A234443 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234435.P6279358864194160069

/-! ## A234435.P5816983487887019631

`record[A010052(2*n+1)*A234443(n+1)]`
-/

namespace A234435.P5816983487887019631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * n + 1) * A234443 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234435.P5816983487887019631

/-!
# A234436: Number of (n+1) X (1+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234436, the canonical program `A234436.P8512712558864129574` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234436 has offset 1).

The definition of A234436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 172 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A234436.P8512712558864129574

`14*a(n-2)` with `a(0)=32, a(1)=120`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234436

/-- `14*a(n-2)` -/
def P8512712558864129574.Spec : Prop :=
  ∀ n, (P8512712558864129574.a n : ℤ) = A234436 (n + 1)

theorem P8512712558864129574.correct : P8512712558864129574.Spec := by
  intro n
  simp only [A234436, Nat.add_sub_cancel]

end A234436

/-! ## A234436.P16220662882538431978

`A237368(2*(n+1))/sqrt(A237368(2*n+1))`
-/

namespace A234436.P16220662882538431978
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A237368 (2 * (n + 1)) : ℝ) / Real.sqrt (A237368 (2 * n + 1) : ℝ)

end

end A234436.P16220662882538431978

namespace A234436

/-- `A237368(2*(n+1))/sqrt(A237368(2*n+1))` -/
def P16220662882538431978.Spec : Prop :=
  ∀ n, P16220662882538431978.a n = (A234436 (n + 1) : ℝ)

end A234436

/-! ## A234436.P17635036290148708415

`sqrt(A237368(2*n+3))`
-/

namespace A234436.P17635036290148708415
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A237368 (2 * n + 3) : ℝ)

end

end A234436.P17635036290148708415

namespace A234436

/-- `sqrt(A237368(2*n+3))` -/
def P17635036290148708415.Spec : Prop :=
  ∀ n, P17635036290148708415.a n = (A234436 (n + 1) : ℝ)

end A234436

/-! ## A234436.P13613866121904660014

`A234443(∑[n]+1)`
-/

namespace A234436.P13613866121904660014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234436.P13613866121904660014

namespace A234436

/-- `A234443(∑[n]+1)` -/
def P13613866121904660014.Spec : Prop :=
  ∀ n, P13613866121904660014.a n = A234436 (n + 1)

end A234436

/-!
# A234437: Number of (n+1) X (2+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234437, there is no canonical definition to state claims against.
-/

/-! ## A234437.P3457220752695032832

`A234443(∑[n+1]+2)`
-/

namespace A234437.P3457220752695032832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234437.P3457220752695032832

/-! ## A234437.P11718890460259173861

`record[A234443(A133263(abs(1-n)))]`
-/

namespace A234437.P11718890460259173861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (A133263 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234437.P11718890460259173861

/-! ## A234437.P15084226781030746128

`record[A234443(abs(A201163(n)))]`
-/

namespace A234437.P15084226781030746128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234437.P15084226781030746128

/-! ## A234437.P18427309001357527871

`record[A234443(Δ[A003453(n+5)])]`
-/

namespace A234437.P18427309001357527871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234437.P18427309001357527871

/-! ## A234437.P3804580182237176947

`record[A234443(A000096(val(n+1, 2)+1))]`
-/

namespace A234437.P3804580182237176947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (A000096 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234437.P3804580182237176947

/-!
# A234438: Number of (n+1) X (3+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234438, there is no canonical definition to state claims against.
-/

/-! ## A234438.P5791760480165401706

`A234443(∑[n+2]+4)`
-/

namespace A234438.P5791760480165401706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234438.P5791760480165401706

/-!
# A234439: Number of (n+1) X (4+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234439, there is no canonical definition to state claims against.
-/

/-! ## A234439.P3396704997564930926

`A234443(∑[n+3]+7)`
-/

namespace A234439.P3396704997564930926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A234439.P3396704997564930926

/-!
# A234440: Number of (n+1) X (5+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234440, there is no canonical definition to state claims against.
-/

/-! ## A234440.P1574606990668562958

`A234443(A374005(n+1))`
-/

namespace A234440.P1574606990668562958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (A374005 (n + 1)).toNat

end

end A234440.P1574606990668562958

/-! ## A234440.P8099832291256106032

`A234443(Δ[A264443(n)])`
-/

namespace A234440.P8099832291256106032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (f1 (n + 1) - f1 n).toNat

end

end A234440.P8099832291256106032

/-!
# A234441: Number of (n+1) X (6+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234441, there is no canonical definition to state claims against.
-/

/-! ## A234441.P12312587069508140710

`A234443(A374007(n+1))`
-/

namespace A234441.P12312587069508140710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (A374007 (n + 1)).toNat

end

end A234441.P12312587069508140710

/-!
# A234442: Number of (n+1) X (7+1) 0..2 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234442, there is no canonical definition to state claims against.
-/

/-! ## A234442.P17296766969507035972

`A234443(A374008(n+1))`
-/

namespace A234442.P17296766969507035972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234443 (A374008 (n + 1)).toNat

end

end A234442.P17296766969507035972

/-!
# A234444: Number of (n+1) X (1+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234444, there is no canonical definition to state claims against.
-/

/-! ## A234444.P13027644940372564742

`A234450(∑[n]+1)`
-/

namespace A234444.P13027644940372564742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234444.P13027644940372564742

/-! ## A234444.P16915330063885008679

`record[A234450(n+1)/A176080(n)]`
-/

namespace A234444.P16915330063885008679
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234450 (n + 1) : ℚ) / (A176080 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234444.P16915330063885008679

/-! ## A234444.P10213671228996847957

`record[gcd(A002262(n), A234450(n+1))]`
-/

namespace A234444.P10213671228996847957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234450 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234444.P10213671228996847957

/-! ## A234444.P14927630681216546942

`record[root(A234450(n+1), A143327(n+1))]`
-/

namespace A234444.P14927630681216546942
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234450 (n + 1) : ℝ) ^ (1 / (A143327 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234444.P14927630681216546942

/-! ## A234444.P12215599930528276991

`record[A234450(n+1)/A199704(n+1)²]`
-/

namespace A234444.P12215599930528276991
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234450 (n + 1) : ℚ) / (A199704 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234444.P12215599930528276991

/-!
# A234445: Number of (n+1) X (2+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234445, there is no canonical definition to state claims against.
-/

/-! ## A234445.P9730519627865610399

`A234450(∑[n+1]+2)`
-/

namespace A234445.P9730519627865610399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234445.P9730519627865610399

/-! ## A234445.P13696899563648653671

`record[gcd(A002262(n), A234450(n+2))]`
-/

namespace A234445.P13696899563648653671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234450 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234445.P13696899563648653671

/-! ## A234445.P13587527703022641882

`record[A234450(A133263(∑[(-1)^(n%3)]))]`
-/

namespace A234445.P13587527703022641882
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A133263 (∑ j ∈ Finset.range (n + 1), f2 j).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234445.P13587527703022641882

/-! ## A234445.P14196759168984423731

`record[A234450(abs(A201163(n)))]`
-/

namespace A234445.P14196759168984423731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234445.P14196759168984423731

/-! ## A234445.P3282545005740527342

`record[root(A234450(n+2), A033185(n+2))]`
-/

namespace A234445.P3282545005740527342
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A234450 (n + 2) : ℝ) ^ (1 / (A033185 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234445.P3282545005740527342

/-!
# A234446: Number of (n+1) X (3+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234446, there is no canonical definition to state claims against.
-/

/-! ## A234446.P10138702913550302046

`A234450(∑[n+2]+4)`
-/

namespace A234446.P10138702913550302046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234446.P10138702913550302046

/-!
# A234447: Number of (n+1) X (4+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234447, there is no canonical definition to state claims against.
-/

/-! ## A234447.P5644601865685754717

`A234450(A052905(n)+9)`
-/

namespace A234447.P5644601865685754717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A052905 n + 9).toNat

end

end A234447.P5644601865685754717

/-! ## A234447.P8986713425757893640

`A234450(A141214(n+1))`
-/

namespace A234447.P8986713425757893640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A141214 (n + 1)).toNat

end

end A234447.P8986713425757893640

/-!
# A234448: Number of (n+1) X (5+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234448, there is no canonical definition to state claims against.
-/

/-! ## A234448.P3615149925840619458

`A234450(A155212(n)+13)`
-/

namespace A234448.P3615149925840619458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A155212 n + 13).toNat

end

end A234448.P3615149925840619458

/-! ## A234448.P13701003831806064636

`A234450(A374005(n+1))`
-/

namespace A234448.P13701003831806064636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A374005 (n + 1)).toNat

end

end A234448.P13701003831806064636

/-!
# A234449: Number of (n+1) X (6+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234449, there is no canonical definition to state claims against.
-/

/-! ## A234449.P3072047433416962258

`A234450(eq[7, A131818(n+1)])`
-/

namespace A234449.P3072047433416962258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A234449.P3072047433416962258

/-! ## A234449.P16101367496041147294

`A234450(A374007(n+1))`
-/

namespace A234449.P16101367496041147294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234450 (A374007 (n + 1)).toNat

end

end A234449.P16101367496041147294

/-!
# A234452: Number of (n+1) X (1+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234452, there is no canonical definition to state claims against.
-/

/-! ## A234452.P13684556854998716460

`A234458(∑[n]+1)`
-/

namespace A234452.P13684556854998716460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234452.P13684556854998716460

/-! ## A234452.P7814026569509294220

`record[A234458(n+1)/A226234(n)]`
-/

namespace A234452.P7814026569509294220
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234458 (n + 1) : ℚ) / (A226234 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234452.P7814026569509294220

/-! ## A234452.P9839650260503701762

`record[gcd(A002262(n), A234458(n+1))]`
-/

namespace A234452.P9839650260503701762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234458 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234452.P9839650260503701762

/-! ## A234452.P7993232463615935575

`record[A234458(n+1)/A081581(n)²]`
-/

namespace A234452.P7993232463615935575
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234458 (n + 1) : ℚ) / (A081581 n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234452.P7993232463615935575

/-!
# A234453: Number of (n+1) X (2+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234453, there is no canonical definition to state claims against.
-/

/-! ## A234453.P14877470492312476719

`A234458(∑[n+1]+2)`
-/

namespace A234453.P14877470492312476719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234453.P14877470492312476719

/-! ## A234453.P2795785155844659118

`record[A234458(A008795(n)+2)]`
-/

namespace A234453.P2795785155844659118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234453.P2795785155844659118

/-! ## A234453.P6813045471623342244

`record[A234458(A286237(n+1)+1)]`
-/

namespace A234453.P6813045471623342244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A286237 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234453.P6813045471623342244

/-! ## A234453.P17716777814992891038

`record[A234458(A286238(n+1)+1)]`
-/

namespace A234453.P17716777814992891038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A286238 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234453.P17716777814992891038

/-! ## A234453.P1652067974829639159

`record[gcd(A002262(n), A234458(n+2))]`
-/

namespace A234453.P1652067974829639159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A234458 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234453.P1652067974829639159

/-!
# A234454: Number of (n+1) X (3+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234454, there is no canonical definition to state claims against.
-/

/-! ## A234454.P6131493960024791668

`A234458(∑[n+2]+4)`
-/

namespace A234454.P6131493960024791668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234454.P6131493960024791668

/-! ## A234454.P3012684834681038745

`record[A234458(A008795(n)+3)]`
-/

namespace A234454.P3012684834681038745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234454.P3012684834681038745

/-!
# A234455: Number of (n+1) X (4+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234455, there is no canonical definition to state claims against.
-/

/-! ## A234455.P1201824159566149282

`A234458(A374004(n+1))`
-/

namespace A234455.P1201824159566149282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A374004 (n + 1)).toNat

end

end A234455.P1201824159566149282

/-! ## A234455.P9339568557088290361

`A234458(A141214(n+1))`
-/

namespace A234455.P9339568557088290361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A141214 (n + 1)).toNat

end

end A234455.P9339568557088290361

/-!
# A234456: Number of (n+1) X (5+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234456, there is no canonical definition to state claims against.
-/

/-! ## A234456.P17846907499654556478

`A234458(A374005(n+1))`
-/

namespace A234456.P17846907499654556478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A374005 (n + 1)).toNat

end

end A234456.P17846907499654556478

/-!
# A234457: Number of (n+1) X (6+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234457, there is no canonical definition to state claims against.
-/

/-! ## A234457.P11584668836203261522

`A234458(A374007(n+1))`
-/

namespace A234457.P11584668836203261522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234458 (A374007 (n + 1)).toNat

end

end A234457.P11584668836203261522

/-!
# A234461: a(n) = binomial(8*n+2,n)/(4*n+1).

The programs for A234461, the canonical program `A234461.P2777526272986179006` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234461 has offset 0).

The definition of A234461 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234461.anchor (n : ℕ) : (A234461 n : ℚ) = (Nat.choose (8 * n + 2) n : ℚ) / (4 * n + 1 : ℚ)` in `Proof.A234.A234461`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234461.P2777526272986179006

`C(8*n+2, n)/(4*n+1)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234461

/-- `C(8*n+2, n)/(4*n+1)` -/
def P2777526272986179006.Spec : Prop :=
  ∀ n, P2777526272986179006.a n = (A234461 n : ℚ)

end A234461

/-! ## A234461.P16905212027980967076

`A386396(7*n+1)`
-/

namespace A234461.P16905212027980967076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (7 * n + 1)

end

end A234461.P16905212027980967076

namespace A234461

/-- `A386396(7*n+1)` -/
def P16905212027980967076.Spec : Prop :=
  ∀ n, P16905212027980967076.a n = A234461 n

end A234461

/-!
# A234462: a(n) = 3*binomial(8*n+3,n)/(8*n+3).

The programs for A234462, the canonical program `A234462.P3320381882171532416` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234462 has offset 0).

The definition of A234462 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234462.anchor (n : ℕ) : (A234462 n : ℚ) = (3 * Nat.choose (8 * n + 3) n : ℚ) / (8 * n + 3 : ℚ)` in `Proof.A234.A234462`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234462.P3320381882171532416

`3*C(8*n+3, n)/(8*n+3)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234462

/-- `3*C(8*n+3, n)/(8*n+3)` -/
def P3320381882171532416.Spec : Prop :=
  ∀ n, P3320381882171532416.a n = (A234462 n : ℚ)

end A234462

/-! ## A234462.P2404170712208041707

`A386396(A017005(n))`
-/

namespace A234462.P2404170712208041707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (A017005 n).toNat

end

end A234462.P2404170712208041707

namespace A234462

/-- `A386396(A017005(n))` -/
def P2404170712208041707.Spec : Prop :=
  ∀ n, P2404170712208041707.a n = A234462 n

end A234462

/-!
# A234463: a(n) = binomial(8*n+4,n)/(2*n+1).

The programs for A234463, the canonical program `A234463.P1069547442113230402` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234463 has offset 0).

The definition of A234463 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234463.anchor (n : ℕ) : (A234463 n : ℚ) = (Nat.choose (8 * n + 4) n : ℚ) / (2 * n + 1 : ℚ)` in `Proof.A234.A234463`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234463.P1069547442113230402

`C(8*n+4, n)/(2*n+1)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234463

/-- `C(8*n+4, n)/(2*n+1)` -/
def P1069547442113230402.Spec : Prop :=
  ∀ n, P1069547442113230402.a n = (A234463 n : ℚ)

end A234463

/-! ## A234463.P9947848205026927448

`A386396(6*n+3+n)`
-/

namespace A234463.P9947848205026927448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (6 * n + 3 + n)

end

end A234463.P9947848205026927448

namespace A234463

/-- `A386396(6*n+3+n)` -/
def P9947848205026927448.Spec : Prop :=
  ∀ n, P9947848205026927448.a n = A234463 n

end A234463

/-! ## A234463.P2744709729442915816

`A370062(A052905(2*(n+2))-1)`
-/

namespace A234463.P2744709729442915816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370062 (A052905 (2 * (n + 2)) - 1).toNat

end

end A234463.P2744709729442915816

namespace A234463

/-- `A370062(A052905(2*(n+2))-1)` -/
def P2744709729442915816.Spec : Prop :=
  ∀ n, P2744709729442915816.a n = A234463 n

end A234463

/-!
# A234464: a(n) = 5*binomial(8*n+5, n)/(8*n+5).

The programs for A234464, the canonical program `A234464.P17843916058202830921` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234464 has offset 0).

The definition of A234464 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234464.anchor (n : ℕ) : (A234464 n : ℚ) = (5 * Nat.choose (8 * n + 5) n : ℚ) / (8 * n + 5 : ℚ)` in `Proof.A234.A234464`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234464.P17843916058202830921

`5*C(8*n+5, n)/(8*n+5)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234464

/-- `5*C(8*n+5, n)/(8*n+5)` -/
def P17843916058202830921.Spec : Prop :=
  ∀ n, P17843916058202830921.a n = (A234464 n : ℚ)

end A234464

/-! ## A234464.P14665160416161475604

`A386396(A017029(n))`
-/

namespace A234464.P14665160416161475604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (A017029 n).toNat

end

end A234464.P14665160416161475604

namespace A234464

/-- `A386396(A017029(n))` -/
def P14665160416161475604.Spec : Prop :=
  ∀ n, P14665160416161475604.a n = A234464 n

end A234464

/-!
# A234465: a(n) = 3*binomial(8*n+6,n)/(4*n+3).

The programs for A234465, the canonical program `A234465.P17549893966879213526` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234465 has offset 0).

The definition of A234465 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234465.anchor (n : ℕ) : (A234465 n : ℚ) = (3 * Nat.choose (8 * n + 6) n : ℚ) / (4 * n + 3 : ℚ)` in `Proof.A234.A234465`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234465.P17549893966879213526

`3*C(8*n+6, n)/(4*n+3)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234465

/-- `3*C(8*n+6, n)/(4*n+3)` -/
def P17549893966879213526.Spec : Prop :=
  ∀ n, P17549893966879213526.a n = (A234465 n : ℚ)

end A234465

/-! ## A234465.P10838227644419572390

`A386396(A017041(n))`
-/

namespace A234465.P10838227644419572390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (A017041 n).toNat

end

end A234465.P10838227644419572390

namespace A234465

/-- `A386396(A017041(n))` -/
def P10838227644419572390.Spec : Prop :=
  ∀ n, P10838227644419572390.a n = A234465 n

end A234465

/-!
# A234466: a(n) = 7*binomial(8*n+7,n)/(8*n+7).

The programs for A234466, the canonical program `A234466.P5422403043252799257` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234466 has offset 0).

The definition of A234466 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234466.anchor (n : ℕ) : (A234466 n : ℚ) = (7 * Nat.choose (8 * n + 7) n : ℚ) / (8 * n + 7 : ℚ)` in `Proof.A234.A234466`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234466.P5422403043252799257

`7*C(8*n+7, n)/(8*n+7)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234466

/-- `7*C(8*n+7, n)/(8*n+7)` -/
def P5422403043252799257.Spec : Prop :=
  ∀ n, P5422403043252799257.a n = (A234466 n : ℚ)

end A234466

/-! ## A234466.P4060020507638793054

`C(8*n+6, n+1)/(7*n+6)`
-/

namespace A234466.P4060020507638793054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (8 * n + 6) (n + 1) : ℚ) / (7 * n + 6 : ℚ)

end

end A234466.P4060020507638793054

namespace A234466

/-- `C(8*n+6, n+1)/(7*n+6)` -/
def P4060020507638793054.Spec : Prop :=
  ∀ n, P4060020507638793054.a n = (A234466 n : ℚ)

end A234466

/-! ## A234466.P10668797955076312733

`A386396(A017053(n))`
-/

namespace A234466.P10668797955076312733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386396 (A017053 n).toNat

end

end A234466.P10668797955076312733

namespace A234466

/-- `A386396(A017053(n))` -/
def P10668797955076312733.Spec : Prop :=
  ∀ n, P10668797955076312733.a n = A234466 n

end A234466

/-! ## A234466.P3539611369900154430

`A047996(A139274(2*(n+1))-(n+1))`
-/

namespace A234466.P3539611369900154430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047996 (A139274 (2 * (n + 1)) - (n + 1 : ℤ)).toNat

end

end A234466.P3539611369900154430

namespace A234466

/-- `A047996(A139274(2*(n+1))-(n+1))` -/
def P3539611369900154430.Spec : Prop :=
  ∀ n, P3539611369900154430.a n = A234466 n

end A234466

/-! ## A234466.P8956668865503362559

`A037306(C(A004741((4*(n+1))²+1), 2)-(n+1))`
-/

namespace A234466.P8956668865503362559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037306 (Nat.choose (A004741 ((4 * (n + 1)) ^ 2 + 1)).toNat 2 - (n + 1))

end

end A234466.P8956668865503362559

namespace A234466

/-- `A037306(C(A004741((4*(n+1))²+1), 2)-(n+1))` -/
def P8956668865503362559.Spec : Prop :=
  ∀ n, P8956668865503362559.a n = A234466 n

end A234466

/-!
# A234467: a(n) = 9*binomial(8*n + 9,n)/(8*n + 9).

The programs for A234467, the canonical program `A234467.P13819058097301829321` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234467 has offset 0).

The definition of A234467 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A234467.anchor (n : ℕ) : (A234467 n : ℚ) = (9 * Nat.choose (8 * n + 9) n : ℚ) / (8 * n + 9 : ℚ)` in `Proof.A234.A234467`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A234467.P13819058097301829321

`9*C(8*n+9, n)/(8*n+9)`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234467

/-- `9*C(8*n+9, n)/(8*n+9)` -/
def P13819058097301829321.Spec : Prop :=
  ∀ n, P13819058097301829321.a n = (A234467 n : ℚ)

end A234467

/-! ## A234467.P3146648761071937325

`A234461(1+n)-A007556(n+1)`
-/

namespace A234467.P3146648761071937325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234461 (1 + n) - A007556 (n + 1)

end

end A234467.P3146648761071937325

namespace A234467

/-- `A234461(1+n)-A007556(n+1)` -/
def P3146648761071937325.Spec : Prop :=
  ∀ n, P3146648761071937325.a n = A234467 n

end A234467

/-! ## A234467.P657903047047411226

`A234462(n+1)-(A230390(n)+A007556(n+1))`
-/

namespace A234467.P657903047047411226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234462 (n + 1) - (A230390 n + A007556 (n + 1))

end

end A234467.P657903047047411226

namespace A234467

/-- `A234462(n+1)-(A230390(n)+A007556(n+1))` -/
def P657903047047411226.Spec : Prop :=
  ∀ n, P657903047047411226.a n = A234467 n

end A234467

/-!
# A234471: Number of sets of 4 distinct collinear points in an n X n permutation array in which leftmost pair has same spacing as rightmost pair.

The programs for A234471, there is no canonical definition to state claims against.
-/

/-! ## A234471.P1822198983532400578

`A070218(n+1)-A123318(A123324(n+1))`
-/

namespace A234471.P1822198983532400578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070218 (n + 1) - A123318 (A123324 (n + 1)).toNat

end

end A234471.P1822198983532400578

/-!
# A234472: Numbers that when raised to the fourth power and written backwards give squares.

The programs for A234472, there is no canonical definition to state claims against.
-/

/-! ## A234472.P8748033779800859758

`floor(A052216(comp[∑[n+2]]+1)/10)`
-/

namespace A234472.P8748033779800859758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A052216 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) : ℚ) / 10⌋

end

end A234472.P8748033779800859758

/-! ## A234472.P2942601729455069529

`A007088(lt[a(and(n, n-1))+1, 3])` with `a(0)=0`
-/

namespace A234472.P2942601729455069529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A234472.P2942601729455069529

/-! ## A234472.P11076585952860668245

`∩[A007088(n), A048792(n)]`
-/

namespace A234472.P11076585952860668245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048792 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234472.P11076585952860668245

/-! ## A234472.P5467888290850921929

`∩[A007089(n), A048792(n)]`
-/

namespace A234472.P5467888290850921929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048792 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234472.P5467888290850921929

/-! ## A234472.P16114951731199060551

`∩[A007284(n), A048792(n)]`
-/

namespace A234472.P16114951731199060551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007284 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048792 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234472.P16114951731199060551

/-!
# A234474: Numbers that are divisible by their digital sum and digital root.

The programs for A234474, the canonical program `A234474.P6254020789503827840` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234474 has offset 1).

The definition of A234474 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A234474.P9740684468489401298

`record[A360074(A064807(1+n))]`
-/

namespace A234474.P9740684468489401298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360074 (A064807 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234474.P9740684468489401298

namespace A234474

/-- `record[A360074(A064807(1+n))]` -/
def P9740684468489401298.Spec : Prop :=
  ∀ n, P9740684468489401298.a n = A234474 (n + 1)

end A234474

/-! ## A234474.P6254020789503827840

`filter[A064807(1+n), A188641(#)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A234474

/-- `filter[A064807(1+n), A188641(#)]` -/
def P6254020789503827840.Spec : Prop :=
  ∀ n, P6254020789503827840.a n = A234474 (n + 1)

theorem P6254020789503827840.correct : P6254020789503827840.Spec := by
  intro n
  simp only [A234474, Nat.add_sub_cancel]

end A234474

/-! ## A234474.P1123343703567599356

`∩[A005349(n+1), A064807(n+1)]`
-/

namespace A234474.P1123343703567599356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064807 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234474.P1123343703567599356

namespace A234474

/-- `∩[A005349(n+1), A064807(n+1)]` -/
def P1123343703567599356.Spec : Prop :=
  ∀ n, (P1123343703567599356.a n : ℤ) = A234474 (n + 1)

end A234474

/-! ## A234474.P1801522950886585082

`∩[A064807(n+1), A082516(n)+a(n-1)]` with `a(0)=1`
-/

namespace A234474.P1801522950886585082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A082516 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234474.P1801522950886585082

namespace A234474

/-- `∩[A064807(n+1), A082516(n)+a(n-1)]` -/
def P1801522950886585082.Spec : Prop :=
  ∀ n, (P1801522950886585082.a n : ℤ) = A234474 (n + 1)

end A234474

/-! ## A234474.P12037390284291129419

`∩[A064807(n+1), A113315(n+1)*A325454(n+1)]`
-/

namespace A234474.P12037390284291129419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113315 (n + 1) * A325454 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A234474.P12037390284291129419

namespace A234474

/-- `∩[A064807(n+1), A113315(n+1)*A325454(n+1)]` -/
def P12037390284291129419.Spec : Prop :=
  ∀ n, (P12037390284291129419.a n : ℤ) = A234474 (n + 1)

end A234474

/-!
# A234476: Number of (n+1) X (1+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234476, there is no canonical definition to state claims against.
-/

/-! ## A234476.P12613312065040237852

`A234481(∑[n]+1)`
-/

namespace A234476.P12613312065040237852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234476.P12613312065040237852

/-! ## A234476.P3648129445623956178

`record[A234481(n+1)/A022166(n)]`
-/

namespace A234476.P3648129445623956178
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234481 (n + 1) : ℚ) / (A022166 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234476.P3648129445623956178

/-! ## A234476.P11857019480981220977

`record[A234481(n+1)/A022167(n)]`
-/

namespace A234476.P11857019480981220977
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234481 (n + 1) : ℚ) / (A022167 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234476.P11857019480981220977

/-! ## A234476.P17864003205271791713

`record[A234481(n+1)/A110107(n)]`
-/

namespace A234476.P17864003205271791713
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234481 (n + 1) : ℚ) / (A110107 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234476.P17864003205271791713

/-! ## A234476.P12136606167871020855

`record[A234481(n+1)/A321163(n+1)]`
-/

namespace A234476.P12136606167871020855
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234481 (n + 1) : ℚ) / (A321163 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234476.P12136606167871020855

/-!
# A234477: Number of (n+1) X (2+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234477, there is no canonical definition to state claims against.
-/

/-! ## A234477.P4751079142299918541

`A234481(∑[n+1]+2)`
-/

namespace A234477.P4751079142299918541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234477.P4751079142299918541

/-! ## A234477.P17171075659832358461

`record[A234481(A133263(∑[(-1)^(n%3)]))]`
-/

namespace A234477.P17171075659832358461
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (A133263 (∑ j ∈ Finset.range (n + 1), f2 j).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234477.P17171075659832358461

/-!
# A234478: Number of (n+1) X (3+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234478, there is no canonical definition to state claims against.
-/

/-! ## A234478.P9875139972782097483

`A234481(∑[n+2]+4)`
-/

namespace A234478.P9875139972782097483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234478.P9875139972782097483

/-!
# A234479: Number of (n+1) X (4+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234479, there is no canonical definition to state claims against.
-/

/-! ## A234479.P15772317813206942063

`A234481(∑[n+3]+7)`
-/

namespace A234479.P15772317813206942063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A234479.P15772317813206942063

/-!
# A234480: Number of (n+1) X (5+1) 0..7 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 1 (constant-stress 1 X 1 tilings).

The programs for A234480, there is no canonical definition to state claims against.
-/

/-! ## A234480.P4346956533812808867

`A234481(A374005(n+1))`
-/

namespace A234480.P4346956533812808867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (A374005 (n + 1)).toNat

end

end A234480.P4346956533812808867

/-! ## A234480.P2049666121173026764

`A234481(Δ[A264443(n)])`
-/

namespace A234480.P2049666121173026764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234481 (f1 (n + 1) - f1 n).toNat

end

end A234480.P2049666121173026764

/-!
# A234482: Number of (n+1) X (n+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234482, there is no canonical definition to state claims against.
-/

/-! ## A234482.P13977749737618236347

`A234490(∑[4*n]+1)`
-/

namespace A234482.P13977749737618236347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234482.P13977749737618236347

/-! ## A234482.P5956405310218598487

`record[A234490(A330613(n+1))]`
-/

namespace A234482.P5956405310218598487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234482.P5956405310218598487

/-! ## A234482.P8344003317832816249

`record[A234490(A001844(val(n+1, 2)))]`
-/

namespace A234482.P8344003317832816249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A001844 (SequenceMachineLib.valuation (n + 1) 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234482.P8344003317832816249

/-! ## A234482.P17031232779212840357

`record[A003982(n)*A234490(n+1)]`
-/

namespace A234482.P17031232779212840357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A234490 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234482.P17031232779212840357

/-!
# A234483: Number of (n+1) X (1+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234483, the canonical program `A234483.P15806752830530674786` is in `Seq.B000.C037`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A234483 has offset 1).

The definition of A234483 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A234483.P9893226884230448054

`ogf((62-192x-192x^2)/(1-7x+9x^2+12x^3))`
-/

namespace A234483.P9893226884230448054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [62, -192, -192] [1, -7, 9, 12] n

end

end A234483.P9893226884230448054

namespace A234483

/-- `ogf((62-192x-192x^2)/(1-7x+9x^2+12x^3))` -/
def P9893226884230448054.Spec : Prop :=
  ∀ n, P9893226884230448054.a n = A234483 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9893226884230448054.correct : P9893226884230448054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A234483, Nat.add_sub_cancel, A234483.P9893226884230448054.a, A234483.P15806752830530674786.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A234483

/-! ## A234483.P15806752830530674786

`7*a(n-1)-9*a(n-2)-12*a(n-3)` with `a(0)=62, a(1)=242, a(2)=944`

The canonical program, it is in `Seq.B000.C037`.
-/

namespace A234483

/-- `7*a(n-1)-9*a(n-2)-12*a(n-3)` -/
def P15806752830530674786.Spec : Prop :=
  ∀ n, P15806752830530674786.a n = A234483 (n + 1)

theorem P15806752830530674786.correct : P15806752830530674786.Spec := by
  intro n
  simp only [A234483, Nat.add_sub_cancel]

end A234483

/-! ## A234483.P352041019674164530

`A155116(n+3)+A004171(n+2)`
-/

namespace A234483.P352041019674164530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155116 (n + 3) + A004171 (n + 2)

end

end A234483.P352041019674164530

namespace A234483

/-- `A155116(n+3)+A004171(n+2)` -/
def P352041019674164530.Spec : Prop :=
  ∀ n, P352041019674164530.a n = A234483 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P352041019674164530.correct : P352041019674164530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A234483] [A234483.P352041019674164530.a, A234483.P15806752830530674786.a] [A004171, A004171.P4825528214568774058.a, A155116, A155116.P6846200436500610728.a]

end A234483

/-! ## A234483.P13517071402380139919

`A155116(n+3)+A000079(2*n+5)`
-/

namespace A234483.P13517071402380139919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155116 (n + 3) + A000079 (2 * n + 5)

end

end A234483.P13517071402380139919

namespace A234483

/-- `A155116(n+3)+A000079(2*n+5)` -/
def P13517071402380139919.Spec : Prop :=
  ∀ n, P13517071402380139919.a n = A234483 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13517071402380139919.correct : P13517071402380139919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A234483] [A234483.P13517071402380139919.a, A234483.P15806752830530674786.a] [A000079, A000079.P10855139691139572931.a, A155116, A155116.P6846200436500610728.a]

end A234483

/-! ## A234483.P10646181927427436595

`A155116(n+3)+Δ[A077925(2*(n+2))]`
-/

namespace A234483.P10646181927427436595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077925 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155116 (n + 3) + (f1 (n + 1) - f1 n)

end

end A234483.P10646181927427436595

namespace A234483

/-- `A155116(n+3)+Δ[A077925(2*(n+2))]` -/
def P10646181927427436595.Spec : Prop :=
  ∀ n, P10646181927427436595.a n = A234483 (n + 1)

end A234483

/-! ## A234483.P15583215189826741844

`A331595(A000040(2*n+5))+A155116(n+3)`
-/

namespace A234483.P15583215189826741844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331595 (A000040 (2 * n + 5)).toNat + A155116 (n + 3)

end

end A234483.P15583215189826741844

namespace A234483

/-- `A331595(A000040(2*n+5))+A155116(n+3)` -/
def P15583215189826741844.Spec : Prop :=
  ∀ n, P15583215189826741844.a n = A234483 (n + 1)

end A234483

/-!
# A234484: Number of (n+1) X (2+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234484, there is no canonical definition to state claims against.
-/

/-! ## A234484.P15909373115079003914

`A234490(∑[n+1]+2)`
-/

namespace A234484.P15909373115079003914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234484.P15909373115079003914

/-! ## A234484.P1465199824935058843

`record[A234490(A008795(n)+2)]`
-/

namespace A234484.P1465199824935058843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234484.P1465199824935058843

/-! ## A234484.P10528363150439376878

`record[gcd(A053615(2*n), A234490(n+2))]`
-/

namespace A234484.P10528363150439376878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053615 (2 * n)) (A234490 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234484.P10528363150439376878

/-!
# A234485: Number of (n+1) X (3+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234485, there is no canonical definition to state claims against.
-/

/-! ## A234485.P17579619716808428943

`A234490(∑[n+2]+4)`
-/

namespace A234485.P17579619716808428943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234485.P17579619716808428943

/-! ## A234485.P14662874704175440254

`record[A234490(A008795(n)+3)]`
-/

namespace A234485.P14662874704175440254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234485.P14662874704175440254

/-!
# A234486: Number of (n+1) X (4+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234486, there is no canonical definition to state claims against.
-/

/-! ## A234486.P18144392678408058665

`A234490(∑[n+5]+5-n-n)`
-/

namespace A234486.P18144392678408058665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (((∑ j ∈ Finset.range (n + 1), f1 j + 5 : ℕ) : ℤ) - (n : ℤ) - (n : ℤ)).toNat

end

end A234486.P18144392678408058665

/-!
# A234487: Number of (n+1) X (5+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234487, there is no canonical definition to state claims against.
-/

/-! ## A234487.P14076872394680947776

`A234490(A374005(n+1))`
-/

namespace A234487.P14076872394680947776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A374005 (n + 1)).toNat

end

end A234487.P14076872394680947776

/-!
# A234488: Number of (n+1) X (6+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234488, there is no canonical definition to state claims against.
-/

/-! ## A234488.P13222519305548372465

`A234490(A374007(n+1))`
-/

namespace A234488.P13222519305548372465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (A374007 (n + 1)).toNat

end

end A234488.P13222519305548372465

/-!
# A234489: Number of (n+1) X (7+1) 0..3 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234489, there is no canonical definition to state claims against.
-/

/-! ## A234489.P13994745568557828067

`A234490(∑[n+6]+22)`
-/

namespace A234489.P13994745568557828067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234490 (∑ j ∈ Finset.range (n + 1), f1 j + 22)

end

end A234489.P13994745568557828067

/-!
# A234491: Number of (n+1) X (1+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234491, there is no canonical definition to state claims against.
-/

/-! ## A234491.P14759418877457879688

`A234497(∑[n]+1)`
-/

namespace A234491.P14759418877457879688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A234491.P14759418877457879688

/-! ## A234491.P1714395460165262652

`record[A234497(A286235(n+1))]`
-/

namespace A234491.P1714395460165262652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A286235 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234491.P1714395460165262652

/-! ## A234491.P14201054994706095580

`record[A010054(n)*A234497(n+1)]`
-/

namespace A234491.P14201054994706095580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A234497 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234491.P14201054994706095580

/-! ## A234491.P4173082196510815037

`record[A234497(n+1)/A103141(n)]`
-/

namespace A234491.P4173082196510815037
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234497 (n + 1) : ℚ) / (A103141 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234491.P4173082196510815037

/-!
# A234492: Number of (n+1) X (2+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234492, there is no canonical definition to state claims against.
-/

/-! ## A234492.P11939820816296268640

`A234497(∑[n+1]+2)`
-/

namespace A234492.P11939820816296268640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A234492.P11939820816296268640

/-! ## A234492.P13317608579872181002

`record[A234497(A008795(n)+2)]`
-/

namespace A234492.P13317608579872181002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234492.P13317608579872181002

/-! ## A234492.P3031450238359198220

`record[A234497(A286235(n+1)+1)]`
-/

namespace A234492.P3031450238359198220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A286235 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234492.P3031450238359198220

/-! ## A234492.P5715471445248898167

`record[A010054(n)*A234497(n+2)]`
-/

namespace A234492.P5715471445248898167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A234497 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234492.P5715471445248898167

/-!
# A234493: Number of (n+1) X (3+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234493, there is no canonical definition to state claims against.
-/

/-! ## A234493.P4276210525817341403

`A234497(∑[n+2]+4)`
-/

namespace A234493.P4276210525817341403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A234493.P4276210525817341403

/-! ## A234493.P4051225176535371551

`record[A234497(A008795(n)+3)]`
-/

namespace A234493.P4051225176535371551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234493.P4051225176535371551

/-! ## A234493.P6664285510882545213

`record[gcd(A122283(n), A234497(n+4))]`
-/

namespace A234493.P6664285510882545213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122283 n) (A234497 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234493.P6664285510882545213

/-!
# A234494: Number of (n+1) X (4+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234494, there is no canonical definition to state claims against.
-/

/-! ## A234494.P1345365376576372607

`A234497(A374004(n+1))`
-/

namespace A234494.P1345365376576372607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A374004 (n + 1)).toNat

end

end A234494.P1345365376576372607

/-! ## A234494.P11427077633507627461

`A234497(A141214(n+1))`
-/

namespace A234494.P11427077633507627461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A141214 (n + 1)).toNat

end

end A234494.P11427077633507627461

/-!
# A234495: Number of (n+1) X (5+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234495, there is no canonical definition to state claims against.
-/

/-! ## A234495.P184007853684055004

`A234497(A374005(n+1))`
-/

namespace A234495.P184007853684055004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A374005 (n + 1)).toNat

end

end A234495.P184007853684055004

/-!
# A234496: Number of (n+1) X (6+1) 0..5 arrays with every 2 X 2 subblock having its diagonal sum differing from its antidiagonal sum by 2 (constant-stress 1 X 1 tilings).

The programs for A234496, there is no canonical definition to state claims against.
-/

/-! ## A234496.P11287353218829480506

`A234497(A374007(n+1))`
-/

namespace A234496.P11287353218829480506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234497 (A374007 (n + 1)).toNat

end

end A234496.P11287353218829480506

/-!
# A234498: Products p*q*r*s of distinct primes for which (p*q*r*s - 1)/2 is prime.

The programs for A234498, there is no canonical definition to state claims against.
-/

/-! ## A234498.P7853733114755636304

`1+2*A234499(n+1)`
-/

namespace A234498.P7853733114755636304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A234499 (n + 1)

end

end A234498.P7853733114755636304

/-! ## A234498.P8886111860201240002

`A234499(n+1)+A000027(A234499(n+1)+1)`
-/

namespace A234498.P8886111860201240002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234499 (n + 1) + A000027 (A234499 (n + 1) + 1).toNat

end

end A234498.P8886111860201240002

/-! ## A234498.P10133011308543371513

`2*p?[floor(A046390(n+1)/2)]+1`
-/

namespace A234498.P10133011308543371513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046390 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A234498.P10133011308543371513

/-! ## A234498.P16913141380306454019

`filter[A076153(n+1), A359465(#)]`
-/

namespace A234498.P16913141380306454019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359465 (f1 j).toNat = 1) n)

end

end A234498.P16913141380306454019

/-! ## A234498.P15604868417703229873

`filter[A076153(n+2), A323239(#)]`
-/

namespace A234498.P15604868417703229873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076153 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A234498.P15604868417703229873

/-! ## A234498.P5516678868479604173

`A002659(A234499(n+1))`
-/

namespace A234498.P5516678868479604173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002659 (A234499 (n + 1)).toNat

end

end A234498.P5516678868479604173

/-!
# A234499: Primes of the form (p*q*r*s - 1)/2, where p, q, r,s are distinct primes.

The programs for A234499, there is no canonical definition to state claims against.
-/

/-! ## A234499.P10396551581047724285

`floor(A234498(1+n)/2)`
-/

namespace A234499.P10396551581047724285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A234498 (1 + n) : ℚ) / 2⌋

end

end A234499.P10396551581047724285

/-! ## A234499.P4135025782956859816

`(A234498(n+1)-1)/2`
-/

namespace A234499.P4135025782956859816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234498 (n + 1) - 1 : ℚ) / 2

end

end A234499.P4135025782956859816

/-! ## A234499.P4053246777799320695

`p?[A234105(n+1)]`
-/

namespace A234499.P4053246777799320695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A234499.P4053246777799320695

/-! ## A234499.P15163541633688242812

`p?[floor(A046390(n+1)/2)]`
-/

namespace A234499.P15163541633688242812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A046390 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A234499.P15163541633688242812

/-! ## A234499.P16106303923978097083

`filter[A234105(n+1), A010051(#)]`
-/

namespace A234499.P16106303923978097083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A234499.P16106303923978097083

/-! ## A234499.P5110527007831281912

`record[A006530(floor(A046390(n+1)/2))]`
-/

namespace A234499.P5110527007831281912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ⌊(A046390 (n + 1) : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234499.P5110527007831281912

/-! ## A234499.P11276250366277706613

`record[A020639(floor(A046390(n+1)/2))]`
-/

namespace A234499.P11276250366277706613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ⌊(A046390 (n + 1) : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234499.P11276250366277706613

/-! ## A234499.P13084347715793025224

`record[A020639((A046390(n+1)-1)/2)]`
-/

namespace A234499.P13084347715793025224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.roundAway ((A046390 (n + 1) - 1 : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234499.P13084347715793025224

/-! ## A234499.P2225291964141515604

`filter[A234105(n+1), A323152(#)]`
-/

namespace A234499.P2225291964141515604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A234499.P2225291964141515604

/-! ## A234499.P12896120184389036661

`filter[A234105(n+1), A323153(#)]`
-/

namespace A234499.P12896120184389036661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A234499.P12896120184389036661

/-! ## A234499.P3341428020748952276

`filter[A234105(n+1), A351957(#)]`
-/

namespace A234499.P3341428020748952276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351957 (f1 j).toNat = 1) n)

end

end A234499.P3341428020748952276

/-! ## A234499.P15062721740499362405

`filter[A234105(n+1), A353817(#)]`
-/

namespace A234499.P15062721740499362405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353817 (f1 j).toNat = 1) n)

end

end A234499.P15062721740499362405

/-! ## A234499.P10150260678537658884

`p?[A273943(A046390(n+1)-1)]`
-/

namespace A234499.P10150260678537658884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A046390 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A234499.P10150260678537658884

/-! ## A234499.P6006238311620319296

`p?[A273943(xor(1, A046390(n+1)))]`
-/

namespace A234499.P6006238311620319296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (Int.xor 1 (A046390 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A234499.P6006238311620319296

/-! ## A234499.P17275420596051817238

`A006530(A234498(n+1)-1)`
-/

namespace A234499.P17275420596051817238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A234498 (n + 1) - 1).toNat

end

end A234499.P17275420596051817238

/-! ## A234499.P14498403168518897468

`A014682(A234498(n+1)-1)`
-/

namespace A234499.P14498403168518897468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A234498 (n + 1) - 1).toNat

end

end A234499.P14498403168518897468

/-! ## A234499.P1908963380695082755

`record[A006530(A046390(n+1)-1)]`
-/

namespace A234499.P1908963380695082755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A046390 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234499.P1908963380695082755

/-! ## A234499.P14935981330770754711

`record[A006530(xor(1, A046390(n+1)))]`
-/

namespace A234499.P14935981330770754711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.xor 1 (A046390 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A234499.P14935981330770754711

/-! ## A234499.P8892134626581397819

`A340089(A234498(n+1))`
-/

namespace A234499.P8892134626581397819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340089 (A234498 (n + 1)).toNat

end

end A234499.P8892134626581397819

