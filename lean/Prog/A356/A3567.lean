import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A356700: Numbers k such that Mordell's equation y^2 = x^3 - k has a record number of integral solutions.

The programs for A356700, there is no canonical definition to state claims against.
-/

/-! ## A356700.P5283708885364555505

`A179175(record[A075526(n)])`
-/

namespace A356700.P5283708885364555505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179175 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A356700.P5283708885364555505

/-!
# A356703: Numbers k such that Mordell elliptic curve y^2 = x^3 + k has a number of integral points that is both odd and > 1.

The programs for A356703, there is no canonical definition to state claims against.
-/

/-! ## A356703.P4090246536779716800

`A356720(n+1)^3`
-/

namespace A356703.P4090246536779716800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1) ^ 3

end

end A356703.P4090246536779716800

/-! ## A356703.P1527032018888465811

`A000578(A356720(n+1))`
-/

namespace A356703.P1527032018888465811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A356720 (n + 1)).toNat

end

end A356703.P1527032018888465811

/-! ## A356703.P6848240610943730392

`A034828(2*A356720(1+n))`
-/

namespace A356703.P6848240610943730392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 (2 * A356720 (1 + n)).toNat

end

end A356703.P6848240610943730392

/-! ## A356703.P4908705513678449424

`A356720(n+1)²*and(A083420(n), A356720(n+1))`
-/

namespace A356703.P4908705513678449424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1) ^ 2 * Int.land (A083420 n) (A356720 (n + 1))

end

end A356703.P4908705513678449424

/-! ## A356703.P2801812188340185093

`A356720(n+1)²*and(A103454(n), A356720(n+1))`
-/

namespace A356703.P2801812188340185093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1) ^ 2 * Int.land (A103454 n) (A356720 (n + 1))

end

end A356703.P2801812188340185093

/-! ## A356703.P9245248419662619701

`(comp[A356709(n+1)-1]+1)^3`
-/

namespace A356703.P9245248419662619701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356709 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) ^ 3

end

end A356703.P9245248419662619701

/-!
# A356704: a(n) is the least k such that Mordell's equation y^2 = x^3 + k^3 has exactly 2*n+1 integral solutions.

The programs for A356704, there is no canonical definition to state claims against.
-/

/-! ## A356704.P10786912054665948937

`A179162(2*n+1)^(1/3)`
-/

namespace A356704.P10786912054665948937
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179162 (2 * n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A356704.P10786912054665948937

/-! ## A356704.P7519986236668312355

`root(A179162(2*n+1), 3)`
-/

namespace A356704.P7519986236668312355
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179162 (2 * n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A356704.P7519986236668312355

/-!
# A356705: a(n) is the least k such that Mordell's equation y^2 = x^3 - k^3 has exactly 2*n+1 integral solutions.

The programs for A356705, there is no canonical definition to state claims against.
-/

/-! ## A356705.P14543330142274327707

`A179175(2*n+1)^(1/3)`
-/

namespace A356705.P14543330142274327707
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179175 (2 * n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A356705.P14543330142274327707

/-! ## A356705.P13284828055655213782

`root(A179175(Δ[n²]), 3)`
-/

namespace A356705.P13284828055655213782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179175 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ) ^ (1 / (3 : ℝ))

end

end A356705.P13284828055655213782

/-!
# A356706: Number of integral solutions to Mordell's equation y^2 = x^3 + n^3.

The programs for A356706, there is no canonical definition to state claims against.
-/

/-! ## A356706.P6627739900969043817

`A081119((n+1)^3)`
-/

namespace A356706.P6627739900969043817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081119 ((n + 1) ^ 3)

end

end A356706.P6627739900969043817

/-! ## A356706.P12947463436494130731

`1+2*A356707(n+1)`
-/

namespace A356706.P12947463436494130731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A356707 (n + 1)

end

end A356706.P12947463436494130731

/-! ## A356706.P2138172539899301508

`2*A356708(n+1)-1`
-/

namespace A356706.P2138172539899301508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A356708 (n + 1) - 1

end

end A356706.P2138172539899301508

/-! ## A356706.P10033073925490538654

`A356708(n+1)+A356707(n+1)`
-/

namespace A356706.P10033073925490538654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (n + 1) + A356707 (n + 1)

end

end A356706.P10033073925490538654

/-! ## A356706.P16255571219910197392

`2*A198277(n)%A356708(n+1)+1`
-/

namespace A356706.P16255571219910197392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (A198277 n) (A356708 (n + 1)) + 1

end

end A356706.P16255571219910197392

/-!
# A356707: Number of integral solutions to Mordell's equation y^2 = x^3 + n^3 with y positive.

The programs for A356707, there is no canonical definition to state claims against.
-/

/-! ## A356707.P15456506245406551516

`(A356706(n+1)-1)/2`
-/

namespace A356707.P15456506245406551516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356706 (n + 1) - 1 : ℚ) / 2

end

end A356707.P15456506245406551516

/-! ## A356707.P628673026218975922

`A356706(n+1)-A356708(n+1)`
-/

namespace A356707.P628673026218975922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356706 (n + 1) - A356708 (n + 1)

end

end A356707.P628673026218975922

/-! ## A356707.P14975305300557928837

`(A081119((n+1)^3)-1)/2`
-/

namespace A356707.P14975305300557928837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081119 ((n + 1) ^ 3) - 1 : ℚ) / 2

end

end A356707.P14975305300557928837

/-! ## A356707.P10016754133362038995

`A356708(1+n)-1`
-/

namespace A356707.P10016754133362038995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (1 + n) - 1

end

end A356707.P10016754133362038995

/-! ## A356707.P7865165537821056815

`floor(A356706(n+1)/2)`
-/

namespace A356707.P7865165537821056815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A356706 (n + 1) : ℚ) / 2⌋

end

end A356707.P7865165537821056815

/-! ## A356707.P15998486858542318017

`A004526(A356706(n+1))`
-/

namespace A356707.P15998486858542318017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A356706 (n + 1)).toNat

end

end A356707.P15998486858542318017

/-! ## A356707.P2102666628216585373

`A174344(A356706(n+1)²)`
-/

namespace A356707.P2102666628216585373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174344 (A356706 (n + 1) ^ 2).toNat

end

end A356707.P2102666628216585373

/-! ## A356707.P4295636599592646975

`A189638(A356706(n+1)+1)`
-/

namespace A356707.P4295636599592646975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189638 (A356706 (n + 1) + 1).toNat

end

end A356707.P4295636599592646975

/-! ## A356707.P18032042116237102697

`A004525(A356706(n+1)-1)`
-/

namespace A356707.P18032042116237102697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A356706 (n + 1) - 1).toNat

end

end A356707.P18032042116237102697

/-! ## A356707.P10432705122082870880

`A006370(A356706(n+1)-1)`
-/

namespace A356707.P10432705122082870880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A356706 (n + 1) - 1).toNat

end

end A356707.P10432705122082870880

/-! ## A356707.P6097572422716678711

`A110654(A356706(n+1)-1)`
-/

namespace A356707.P6097572422716678711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A356706 (n + 1) - 1).toNat

end

end A356707.P6097572422716678711

/-! ## A356707.P900737092982027909

`A198277(n)%A356708(n+1)`
-/

namespace A356707.P900737092982027909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A356708 (n + 1))

end

end A356707.P900737092982027909

/-! ## A356707.P5566842144607368110

`A123108(A356706(n+1)-char[1])`
-/

namespace A356707.P5566842144607368110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A356706 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A356707.P5566842144607368110

/-! ## A356707.P4606153201388087898

`A083685(n+1)%A356708(n+1)`
-/

namespace A356707.P4606153201388087898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A356708 (n + 1))

end

end A356707.P4606153201388087898

/-! ## A356707.P9410425964718166595

`A091291(n+1)%A356706(n+1)`
-/

namespace A356707.P9410425964718166595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091291 (n + 1)) (A356706 (n + 1))

end

end A356707.P9410425964718166595

/-! ## A356707.P12363544348688127092

`A127229(n+5)%A356708(n+1)`
-/

namespace A356707.P12363544348688127092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A127229 (n + 5)) (A356708 (n + 1))

end

end A356707.P12363544348688127092

/-!
# A356708: Number of integral solutions to Mordell's equation y^2 = x^3 + n^3 with y nonnegative.

The programs for A356708, there is no canonical definition to state claims against.
-/

/-! ## A356708.P4404764881036799257

`A356707(n+1)+1`
-/

namespace A356708.P4404764881036799257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356707 (n + 1) + 1

end

end A356708.P4404764881036799257

/-! ## A356708.P7763989753071071526

`(A356706(n+1)+1)/2`
-/

namespace A356708.P7763989753071071526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356706 (n + 1) + 1 : ℚ) / 2

end

end A356708.P7763989753071071526

/-! ## A356708.P9796297738210390243

`A134108((n+1)^3)`
-/

namespace A356708.P9796297738210390243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134108 ((n + 1) ^ 3)

end

end A356708.P9796297738210390243

/-! ## A356708.P11711693049832311355

`(A081119((n+1)^3)+1)/2`
-/

namespace A356708.P11711693049832311355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081119 ((n + 1) ^ 3) + 1 : ℚ) / 2

end

end A356708.P11711693049832311355

/-! ## A356708.P6045062937163424277

`ceil(A356706(n+1)/2)`
-/

namespace A356708.P6045062937163424277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A356706 (n + 1) : ℚ) / 2⌉

end

end A356708.P6045062937163424277

/-! ## A356708.P5116364090512025359

`A000463(A356706(n+1))`
-/

namespace A356708.P5116364090512025359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A356706 (n + 1)).toNat

end

end A356708.P5116364090512025359

/-! ## A356708.P14290776218940088831

`A004525(A356706(n+1)+1)`
-/

namespace A356708.P14290776218940088831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A356706 (n + 1) + 1).toNat

end

end A356708.P14290776218940088831

/-! ## A356708.P1366410073811524606

`A004526(A356706(n+1)+1)`
-/

namespace A356708.P1366410073811524606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A356706 (n + 1) + 1).toNat

end

end A356708.P1366410073811524606

/-! ## A356708.P2363636050384772145

`A006370(A356706(n+1)+1)`
-/

namespace A356708.P2363636050384772145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A356706 (n + 1) + 1).toNat

end

end A356708.P2363636050384772145

/-! ## A356708.P4084277568950638066

`A110654(A356706(n+1)+1)`
-/

namespace A356708.P4084277568950638066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A356706 (n + 1) + 1).toNat

end

end A356708.P4084277568950638066

/-! ## A356708.P5241884154445284319

`A123108(A356706(n+1)+1)`
-/

namespace A356708.P5241884154445284319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A356706 (n + 1) + 1).toNat

end

end A356708.P5241884154445284319

/-! ## A356708.P6851480195490885117

`A336936(2*A356706(n+1))`
-/

namespace A356708.P6851480195490885117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336936 (2 * A356706 (n + 1)).toNat

end

end A356708.P6851480195490885117

/-! ## A356708.P16018287685394241677

`A174344(A356706(n+1)²+1)`
-/

namespace A356708.P16018287685394241677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174344 (A356706 (n + 1) ^ 2 + 1).toNat

end

end A356708.P16018287685394241677

/-! ## A356708.P6570461967060566375

`A034888(A356706(n+1)+C(n, n²))`
-/

namespace A356708.P6570461967060566375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (A356706 (n + 1) + (Nat.choose n (n ^ 2) : ℤ)).toNat

end

end A356708.P6570461967060566375

/-!
# A356709: Numbers k such that Mordell's equation y^2 = x^3 + k^3 has exactly 1 integral solution.

The programs for A356709, there is no canonical definition to state claims against.
-/

/-! ## A356709.P3924341236488140800

`root(A179145(1+n), 3)`
-/

namespace A356709.P3924341236488140800
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179145 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

end

end A356709.P3924341236488140800

/-! ## A356709.P2353740713036045211

`A179145(n+1)^(1/3)`
-/

namespace A356709.P2353740713036045211
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179145 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A356709.P2353740713036045211

/-! ## A356709.P16237084805026062286

`comp[∪[A356720(1+n), n²]]`
-/

namespace A356709.P16237084805026062286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356709.P16237084805026062286

/-! ## A356709.P15934435349609209224

`1+comp[A356720(n+1)-1]`
-/

namespace A356709.P15934435349609209224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356709.P15934435349609209224

/-! ## A356709.P10486665182717195573

`comp[∪[A000290(n), A356720(n+1)]]`
-/

namespace A356709.P10486665182717195573
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356709.P10486665182717195573

/-! ## A356709.P3839228475624955318

`comp[∪[A001014(n), A356720(n+1)]]`
-/

namespace A356709.P3839228475624955318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001014 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356709.P3839228475624955318

/-! ## A356709.P11883904148072533267

`comp[∪[A001105(n), A356720(n+1)]]`
-/

namespace A356709.P11883904148072533267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356720 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356709.P11883904148072533267

/-! ## A356709.P13823450725496162014

`eq[1, A356706(n+1)]+1`
-/

namespace A356709.P13823450725496162014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356709.P13823450725496162014

/-! ## A356709.P5525029741529283798

`eq[1, A356708(n+1)]+1`
-/

namespace A356709.P5525029741529283798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356709.P5525029741529283798

/-! ## A356709.P9011525277742965318

`eq[1, A356708(A028310(n))]`
-/

namespace A356709.P9011525277742965318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356709.P9011525277742965318

/-!
# A356710: Numbers k such that Mordell's equation y^2 = x^3 + k^3 has exactly 3 integral solutions.

The programs for A356710, there is no canonical definition to state claims against.
-/

/-! ## A356710.P11198106682917080410

`root(A179147(n+1), 3)`
-/

namespace A356710.P11198106682917080410
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179147 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A356710.P11198106682917080410

/-! ## A356710.P2099422251954767864

`eq[1, A356707(n+1)]+1`
-/

namespace A356710.P2099422251954767864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356710.P2099422251954767864

/-! ## A356710.P4683267998347495221

`eq[2, A356708(n+1)]+1`
-/

namespace A356710.P4683267998347495221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356710.P4683267998347495221

/-! ## A356710.P13299222932225413567

`eq[3, A356706(n+1)]+1`
-/

namespace A356710.P13299222932225413567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356710.P13299222932225413567

/-! ## A356710.P18410515368650744457

`eq[1, A356707(A028310(n))]`
-/

namespace A356710.P18410515368650744457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356707 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356710.P18410515368650744457

/-!
# A356711: Numbers k such that Mordell's equation y^2 = x^3 + k^3 has exactly 5 integral solutions.

The programs for A356711, there is no canonical definition to state claims against.
-/

/-! ## A356711.P13845441641946216787

`root(A179149(n+1), 3)`
-/

namespace A356711.P13845441641946216787
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179149 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A356711.P13845441641946216787

/-! ## A356711.P2407746044424091181

`eq[2, A356707(n+1)]+1`
-/

namespace A356711.P2407746044424091181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356711.P2407746044424091181

/-! ## A356711.P6084640966413074194

`eq[3, A356708(n+1)]+1`
-/

namespace A356711.P6084640966413074194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356711.P6084640966413074194

/-! ## A356711.P7845502691873943994

`eq[5, A356706(n+1)]+1`
-/

namespace A356711.P7845502691873943994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356711.P7845502691873943994

/-! ## A356711.P2905217000854963168

`lt[A259029(A356706(n+1)+1), 1]+1`
-/

namespace A356711.P2905217000854963168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259029 (A356706 (n + 1) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A356711.P2905217000854963168

/-!
# A356712: Numbers k such that Mordell's equation y^2 = x^3 + k^3 has exactly 7 integral solutions.

The programs for A356712, there is no canonical definition to state claims against.
-/

/-! ## A356712.P3278840085467193016

`root(A179151(n+1), 3)`
-/

namespace A356712.P3278840085467193016
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179151 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A356712.P3278840085467193016

/-!
# A356713: Numbers k such that Mordell's equation y^2 = x^3 - k^3 has exactly 1 integral solution.

The programs for A356713, there is no canonical definition to state claims against.
-/

/-! ## A356713.P8928876204513285124

`root(A179163(1+n), 3)`
-/

namespace A356713.P8928876204513285124
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179163 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

end

end A356713.P8928876204513285124

/-! ## A356713.P14506366785202700106

`A179163(n+1)^(1/3)`
-/

namespace A356713.P14506366785202700106
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A179163 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A356713.P14506366785202700106

/-! ## A356713.P3362870524245805011

`comp[A228948(1+n)-1]+1`
-/

namespace A356713.P3362870524245805011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228948 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A356713.P3362870524245805011

/-! ## A356713.P15047960663891932228

`-xor(comp[A228948(-xor(n, -1))-1], -1)`
-/

namespace A356713.P15047960663891932228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228948 (-Int.xor (n : ℤ) (-1)).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (-1)

end

end A356713.P15047960663891932228

/-! ## A356713.P13123859421978311432

`-xor(comp[A228948(A028310(n))-1], -1)`
-/

namespace A356713.P13123859421978311432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228948 (A028310 n).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (-1)

end

end A356713.P13123859421978311432

/-!
# A356714: Cardinality of the set{a_1+a_2+a_3+a_4: -floor((n-1)/2) <= a_1,a_2,a_3,a_4 <= floor(n/2), and a_1^2,a_2^2,a_3^2,a_4^2 are pairwise distinct}.

The programs for A356714, the canonical program `A356714.P9574002013095686969` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356714 has offset 1).

The definition of A356714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356714.P9574002013095686969

`ogf((4x^5-x^6+5x^7-2x^8-2x^9)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356714

/-- `ogf((4x^5-x^6+5x^7-2x^8-2x^9)/(1-2x+x^2))` -/
def P9574002013095686969.Spec : Prop :=
  ∀ n, P9574002013095686969.a n = A356714 (n + 1)

theorem P9574002013095686969.correct : P9574002013095686969.Spec := by
  intro n
  simp only [A356714, Nat.add_sub_cancel]

end A356714

/-!
# A356715: Total number of distinct numbers that can be obtained by starting with 1 and applying the "Choix de Bruxelles", version 2 operation at most n times in ternary (base 3).

The programs for A356715, there is no canonical definition to state claims against.
-/

/-! ## A356715.P3824141494930740316

`∑[A162229(A155020(n))]`
-/

namespace A356715.P3824141494930740316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162229 (A155020 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356715.P3824141494930740316

/-! ## A356715.P7826165633747215024

`A276008(n)+A005041(n!-1)`
-/

namespace A356715.P7826165633747215024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 n + A005041 (Nat.factorial n - 1)

end

end A356715.P7826165633747215024

/-! ## A356715.P5422210067560449840

`A276008(n)+A005041(xor(-n!, -1))`
-/

namespace A356715.P5422210067560449840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 n + A005041 (Int.xor (-(Nat.factorial n : ℤ)) (-1)).toNat

end

end A356715.P5422210067560449840

/-! ## A356715.P7828381054868573855

`A276008(n)+A005041(atan(-tan(1))+n!)`
-/

namespace A356715.P7828381054868573855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 n + A005041 (SequenceMachineLib.roundAway (Real.arctan (-Real.tan (1 : ℝ)) + (Nat.factorial n : ℝ))).toNat

end

end A356715.P7828381054868573855

/-!
# A356716: a(n) is the integer w such that (c(n)^2, -d(n)^2, -w) is a primitive solution to the Diophantine equation 2*x^3 + 2*y^3 + z^3 = 11^3, where c(n) = F(n+2) + (-1)^n * F(n-3), d(n) = F(n+1) + (-1)^n * F(n-4) and F(n) is the n-th Fibonacci number (A000045).

The programs for A356716, the canonical program `A356716.P11171103755935343877` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356716 has offset 1).

The definition of A356716 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356716.P17841927983904768076

`ogf((5+14x-23x^2-28x^3-x^4)/(1-x-7x^2+7x^3+x^4-x^5))`
-/

namespace A356716.P17841927983904768076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 14, -23, -28, -1] [1, -1, -7, 7, 1, -1] n

end

end A356716.P17841927983904768076

namespace A356716

/-- `ogf((5+14x-23x^2-28x^3-x^4)/(1-x-7x^2+7x^3+x^4-x^5))` -/
def P17841927983904768076.Spec : Prop :=
  ∀ n, P17841927983904768076.a n = A356716 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17841927983904768076.correct : P17841927983904768076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356716, Nat.add_sub_cancel, A356716.P17841927983904768076.a, A356716.P11171103755935343877.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356716

/-! ## A356716.P11171103755935343877

`a(n-1)+7*a(n-2)-7*a(n-3)-a(n-4)+a(n-5)` with `a(0)=5, a(1)=19, a(2)=31, a(3)=101, a(4)=179`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356716

/-- `a(n-1)+7*a(n-2)-7*a(n-3)-a(n-4)+a(n-5)` -/
def P11171103755935343877.Spec : Prop :=
  ∀ n, P11171103755935343877.a n = A356716 (n + 1)

theorem P11171103755935343877.correct : P11171103755935343877.Spec := by
  intro n
  simp only [A356716, Nat.add_sub_cancel]

end A356716

/-!
# A356717: a(n) is the integer w such that (c(n)^2, -d(n)^2, w) is a primitive solution to the Diophantine equation 2*x^3 + 2*y^3 + z^3 = 11^3, where c(n) = F(n+2) + (-1)^n * F(n-3), d(n) = F(n+3) + (-1)^n * F(n-2) and F(n) is the n-th Fibonacci number (A000045).

The programs for A356717, the canonical program `A356717.P9566418642918276526` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356717 has offset 1).

The definition of A356717 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356717.P16328553589424589766

`ogf((1+28x+23x^2-14x^3-5x^4)/(1-x-7x^2+7x^3+x^4-x^5))`
-/

namespace A356717.P16328553589424589766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 28, 23, -14, -5] [1, -1, -7, 7, 1, -1] n

end

end A356717.P16328553589424589766

namespace A356717

/-- `ogf((1+28x+23x^2-14x^3-5x^4)/(1-x-7x^2+7x^3+x^4-x^5))` -/
def P16328553589424589766.Spec : Prop :=
  ∀ n, P16328553589424589766.a n = A356717 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16328553589424589766.correct : P16328553589424589766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356717, Nat.add_sub_cancel, A356717.P16328553589424589766.a, A356717.P9566418642918276526.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356717

/-! ## A356717.P9566418642918276526

`a(n-1)+7*a(n-2)-7*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=29, a(2)=59, a(3)=241, a(4)=445`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356717

/-- `a(n-1)+7*a(n-2)-7*a(n-3)-a(n-4)+a(n-5)` -/
def P9566418642918276526.Spec : Prop :=
  ∀ n, P9566418642918276526.a n = A356717 (n + 1)

theorem P9566418642918276526.correct : P9566418642918276526.Spec := by
  intro n
  simp only [A356717, Nat.add_sub_cancel]

end A356717

/-!
# A356718: T(n,k) is the total number of prime factors, counted with multiplicity, of k!*(n-k)!, for 0 <= k <= n. Triangle read by rows.

The programs for A356718, the canonical program `A356718.P16571254407735215926` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356718 has offset 0).

The definition of A356718 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356718.P16571254407735215926

`A001222(col(n)!*(row(n)-col(n))!)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356718

/-- `A001222(col(n)!*(row(n)-col(n))!)` -/
def P16571254407735215926.Spec : Prop :=
  ∀ n, P16571254407735215926.a n = A356718 n

theorem P16571254407735215926.correct : P16571254407735215926.Spec := by
  intro n
  simp only [A356718]

end A356718

/-! ## A356718.P2125032670734564125

`A022559(A003056(n))-∑{e}[A278218(n), #]`
-/

namespace A356718.P2125032670734564125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A003056 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A356718.P2125032670734564125

namespace A356718

/-- `A022559(A003056(n))-∑{e}[A278218(n), #]` -/
def P2125032670734564125.Spec : Prop :=
  ∀ n, P2125032670734564125.a n = A356718 n

end A356718

/-! ## A356718.P14080570996686417227

`A022559(A003056(n))-∑{e}[A007318(n), #]`
-/

namespace A356718.P14080570996686417227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A003056 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A356718.P14080570996686417227

namespace A356718

/-- `A022559(A003056(n))-∑{e}[A007318(n), #]` -/
def P14080570996686417227.Spec : Prop :=
  ∀ n, P14080570996686417227.a n = A356718 n

end A356718

/-! ## A356718.P15510876113696138684

`A022559(A003056(n))-∑{e}[A108086(n), #]`
-/

namespace A356718.P15510876113696138684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A003056 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A356718.P15510876113696138684

namespace A356718

/-- `A022559(A003056(n))-∑{e}[A108086(n), #]` -/
def P15510876113696138684.Spec : Prop :=
  ∀ n, P15510876113696138684.a n = A356718 n

end A356718

/-! ## A356718.P8319843361487187460

`A022559(A003056(n))-∑{e}[A206735(n), #]`
-/

namespace A356718.P8319843361487187460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A003056 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A356718.P8319843361487187460

namespace A356718

/-- `A022559(A003056(n))-∑{e}[A206735(n), #]` -/
def P8319843361487187460.Spec : Prop :=
  ∀ n, P8319843361487187460.a n = A356718 n

end A356718

/-! ## A356718.P15397837776316422661

`A022559(A003056(n))-∑{e}[A014473(n)+1, #]`
-/

namespace A356718.P15397837776316422661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 (A003056 n).toNat - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A356718.P15397837776316422661

namespace A356718

/-- `A022559(A003056(n))-∑{e}[A014473(n)+1, #]` -/
def P15397837776316422661.Spec : Prop :=
  ∀ n, P15397837776316422661.a n = A356718 n

end A356718

/-! ## A356718.P18036514407351665788

`∑{e}[A098361(n), #]`
-/

namespace A356718.P18036514407351665788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A356718.P18036514407351665788

namespace A356718

/-- `∑{e}[A098361(n), #]` -/
def P18036514407351665788.Spec : Prop :=
  ∀ n, (P18036514407351665788.a n : ℤ) = A356718 n

end A356718

/-! ## A356718.P18101381137158184402

`∑{e}[A246660(A089633(n)), #]`
-/

namespace A356718.P18101381137158184402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246660 (A089633 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A356718.P18101381137158184402

namespace A356718

/-- `∑{e}[A246660(A089633(n)), #]` -/
def P18101381137158184402.Spec : Prop :=
  ∀ n, (P18101381137158184402.a n : ℤ) = A356718 n

end A356718

/-! ## A356718.P4420513706119744507

`∑{e}[A112624(A036561(n)), #]`
-/

namespace A356718.P4420513706119744507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112624 (A036561 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A356718.P4420513706119744507

namespace A356718

/-- `∑{e}[A112624(A036561(n)), #]` -/
def P4420513706119744507.Spec : Prop :=
  ∀ n, (P4420513706119744507.a n : ℤ) = A356718 n

end A356718

/-!
# A356719: a(n) = Sum_{k=0..n} k^binomial(n,k).

The programs for A356719, the canonical program `A356719.P13050566079027059859` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356719 has offset 0).

The definition of A356719 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, #^C(n, #)]` (program `A356719.P13050566079027059859`, by `A356719.P13050566079027059859.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356719.P13050566079027059859

`∑{#}[n, #^C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356719

/-- `∑{#}[n, #^C(n, #)]` -/
def P13050566079027059859.Spec : Prop :=
  ∀ n, (P13050566079027059859.a n : ℤ) = A356719 n

theorem P13050566079027059859.correct : P13050566079027059859.Spec := by
  intro n
  simp only [A356719]

end A356719

/-!
# A356720: Numbers k such that Mordell's equation y^2 = x^3 + k^3 has more than 1 integral solution.

The programs for A356720, there is no canonical definition to state claims against.
-/

/-! ## A356720.P1612421219588687590

`root(A356703(1+n), 3)`
-/

namespace A356720.P1612421219588687590
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A356703 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

end

end A356720.P1612421219588687590

/-! ## A356720.P17692595151308568729

`A356703(n+1)^(1/3)`
-/

namespace A356720.P17692595151308568729
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A356703 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A356720.P17692595151308568729

/-! ## A356720.P8698025678319732617

`∪[A094906(1+n), A103254(n+1)]`
-/

namespace A356720.P8698025678319732617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094906 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356720.P8698025678319732617

/-! ## A356720.P15931283526708614652

`∪[A103254(n+1), A228946(n+1)]`
-/

namespace A356720.P15931283526708614652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356720.P15931283526708614652

/-! ## A356720.P4008495994897869725

`∪[A103254(n+1), A356710(n+1)]`
-/

namespace A356720.P4008495994897869725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356720.P4008495994897869725

/-! ## A356720.P15552214633240099329

`comp[A356709(n+1)-1]+1`
-/

namespace A356720.P15552214633240099329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356709 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A356720.P15552214633240099329

/-! ## A356720.P4345924833537054689

`lt[1, A356706(n+1)]+1`
-/

namespace A356720.P4345924833537054689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A356720.P4345924833537054689

/-!
# A356721: Numbers written using exactly two distinct Roman numerals.

The programs for A356721, there is no canonical definition to state claims against.
-/

/-! ## A356721.P14959015360701384342

`eq[2, A057226(A233583(n+1))]`
-/

namespace A356721.P14959015360701384342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057226 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356721.P14959015360701384342

/-! ## A356721.P2074404823685860601

`lt[A398084(A206889(n+1)), A225387(n+1)]`
-/

namespace A356721.P2074404823685860601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398084 (A206889 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225387 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356721.P2074404823685860601

/-! ## A356721.P590969477757417098

`lt[A398084(A206889(n+1)), A399167(n+4)]`
-/

namespace A356721.P590969477757417098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398084 (A206889 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399167 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356721.P590969477757417098

/-!
# A356722: Number of n X n tables where each row represents a permutation of { 1, 2, ..., n } and the column sums are equal.

The programs for A356722, there is no canonical definition to state claims against.
-/

/-! ## A356722.P315466385331809957

`A356723(n+1)*(n+1)!`
-/

namespace A356722.P315466385331809957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356723 (n + 1) * (Nat.factorial (n + 1) : ℤ)

end

end A356722.P315466385331809957

/-!
# A356723: Number of n X n tables where each row represents a permutation of { 1, 2, ..., n } and the column sums are equal, with the first row being the identity permutation.

The programs for A356723, there is no canonical definition to state claims against.
-/

/-! ## A356723.P9836518184138612732

`A356722(n+1)/(n+1)!`
-/

namespace A356723.P9836518184138612732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356722 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A356723.P9836518184138612732

/-! ## A356723.P11335017204280592407

`A356722(n+1)/record[A084938(n)]`
-/

namespace A356723.P11335017204280592407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084938 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356722 (n + 1) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A356723.P11335017204280592407

/-! ## A356723.P7650624266891357566

`A356722(n+1)/A000142(n+1)`
-/

namespace A356723.P7650624266891357566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356722 (n + 1) : ℚ) / (A000142 (n + 1) : ℚ)

end

end A356723.P7650624266891357566

/-!
# A356725: Number of n X n tables where each row represents a permutation of { 1, 2, ..., n } and the column sums are equal, up to permutation of rows and columns.

The programs for A356725, there is no canonical definition to state claims against.
-/

/-! ## A356725.P4353278807378064392

`A008619(C(∑[n], 5)*n)`
-/

namespace A356725.P4353278807378064392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 5 * n)

end

end A356725.P4353278807378064392

/-!
# A356726: Integers which have in Roman numerals more distinct symbols than any smaller number.

The programs for A356726, there is no canonical definition to state claims against.
-/

/-! ## A356726.P5848373351790821356

`record[4+10*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A356726.P5848373351790821356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 + 10 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356726.P5848373351790821356

/-! ## A356726.P4205637783447436729

`record[10*T(n-2,k)+4]` with `a(0)=1`
-/

namespace A356726.P4205637783447436729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  10 * SequenceMachineLib.triUp2 f1 n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356726.P4205637783447436729

/-! ## A356726.P17569752659411910102

`∑[record[10*T(n-2,k)]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A356726.P17569752659411910102
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  10 * SequenceMachineLib.triUp2 f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356726.P17569752659411910102

/-!
# A356727: Primes of the form 4*k^2 + 84*k + 43.

The programs for A356727, the canonical program `A356727.P16365836359497930272` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356727 has offset 1).

The definition of A356727 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 303 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356727.P16365836359497930272

`p?[(n+41)*(n+1)+2]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356727

/-- `p?[(n+41)*(n+1)+2]` -/
def P16365836359497930272.Spec : Prop :=
  ∀ n, (P16365836359497930272.a n : ℤ) = A356727 (n + 1)

theorem P16365836359497930272.correct : P16365836359497930272.Spec := by
  intro n
  simp only [A356727, Nat.add_sub_cancel]

end A356727

/-! ## A356727.P1234292480086811770

`record[A006530((n+41)*(n+1)+2)]`
-/

namespace A356727.P1234292480086811770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((n + 41) * (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356727.P1234292480086811770

namespace A356727

/-- `record[A006530((n+41)*(n+1)+2)]` -/
def P1234292480086811770.Spec : Prop :=
  ∀ n, P1234292480086811770.a n = A356727 (n + 1)

end A356727

/-!
# A356728: The number of 3-permutations that avoid the patterns 132 and 213.

The programs for A356728, the canonical program `A356728.P11203820675646910882` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356728 has offset 1).

The definition of A356728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356728.P2651902436026309437

`ogf((1-x+x^2-3x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A356728.P2651902436026309437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, -3] [1, -5, 9, -7, 2] n

end

end A356728.P2651902436026309437

namespace A356728

/-- `ogf((1-x+x^2-3x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P2651902436026309437.Spec : Prop :=
  ∀ n, P2651902436026309437.a n = A356728 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2651902436026309437.correct : P2651902436026309437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356728, Nat.add_sub_cancel, A356728.P2651902436026309437.a, A356728.P11203820675646910882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A356728

/-! ## A356728.P11203820675646910882

`3*2^n+(n+1)²-3*(n+1)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356728

/-- `3*2^n+(n+1)²-3*(n+1)` -/
def P11203820675646910882.Spec : Prop :=
  ∀ n, P11203820675646910882.a n = A356728 (n + 1)

theorem P11203820675646910882.correct : P11203820675646910882.Spec := by
  intro n
  simp only [A356728, Nat.add_sub_cancel]

end A356728

/-! ## A356728.P9492655200340300422

`a(n-1)+3*2^(n-1)+2*(n-1)` with `a(0)=1`
-/

namespace A356728.P9492655200340300422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 3 * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (2 * ((n : ℤ) - 1) : ℚ)

end

end A356728.P9492655200340300422

namespace A356728

/-- `a(n-1)+3*2^(n-1)+2*(n-1)` -/
def P9492655200340300422.Spec : Prop :=
  ∀ n, P9492655200340300422.a n = (A356728 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P9492655200340300422.correct : P9492655200340300422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A356728, Nat.add_sub_cancel, A356728.P9492655200340300422.a, A356728.P11203820675646910882.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A356728, Nat.add_sub_cancel, A356728.P9492655200340300422.a, A356728.P11203820675646910882.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A356728

/-! ## A356728.P7478524978165872898

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=12, a(3)=28`
-/

namespace A356728.P7478524978165872898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 12, 28] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A356728.P7478524978165872898

namespace A356728

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P7478524978165872898.Spec : Prop :=
  ∀ n, P7478524978165872898.a n = A356728 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7478524978165872898.correct : P7478524978165872898.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A356728, Nat.add_sub_cancel, A356728.P7478524978165872898.a, A356728.P11203820675646910882.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A356728, Nat.add_sub_cancel, A356728.P7478524978165872898.a, A356728.P11203820675646910882.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A356728

/-! ## A356728.P9641123238668772449

`∑[∑[2*(a(n-1)-1)]]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A356728.P9641123238668772449
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n f2 =>
  2 * (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356728.P9641123238668772449

namespace A356728

/-- `∑[∑[2*(a(n-1)-1)]]` -/
def P9641123238668772449.Spec : Prop :=
  ∀ n, P9641123238668772449.a n = A356728 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9641123238668772449.correct : P9641123238668772449.Spec := by
  sequence_tactic Tactics.keepers_merged [A356728] [A356728.P9641123238668772449.f2, A356728.P9641123238668772449.f1, A356728.P9641123238668772449.a, A356728.P11203820675646910882.a] []

end A356728

/-! ## A356728.P12191782459870295816

`abs(2-or(n²-n, 3*2^n))`
-/

namespace A356728.P12191782459870295816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - Int.lor ((n ^ 2 : ℤ) - (n : ℤ)) (3 * 2 ^ n : ℤ)|

end

end A356728.P12191782459870295816

namespace A356728

/-- `abs(2-or(n²-n, 3*2^n))` -/
def P12191782459870295816.Spec : Prop :=
  ∀ n, P12191782459870295816.a n = A356728 (n + 1)

end A356728

/-! ## A356728.P11992264838245771317

`abs(2-xor(n²-n, 3*2^n))`
-/

namespace A356728.P11992264838245771317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - Int.xor ((n ^ 2 : ℤ) - (n : ℤ)) (3 * 2 ^ n : ℤ)|

end

end A356728.P11992264838245771317

namespace A356728

/-- `abs(2-xor(n²-n, 3*2^n))` -/
def P11992264838245771317.Spec : Prop :=
  ∀ n, P11992264838245771317.a n = A356728 (n + 1)

end A356728

/-! ## A356728.P11027813227968793408

`∑[∑[a(n-1)+a(n-1)-2]]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A356728.P11027813227968793408
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356728.P11027813227968793408

namespace A356728

/-- `∑[∑[a(n-1)+a(n-1)-2]]` -/
def P11027813227968793408.Spec : Prop :=
  ∀ n, P11027813227968793408.a n = A356728 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11027813227968793408.correct : P11027813227968793408.Spec := by
  sequence_tactic Tactics.keepers_merged [A356728] [A356728.P11027813227968793408.f2, A356728.P11027813227968793408.f1, A356728.P11027813227968793408.a, A356728.P11203820675646910882.a] []

end A356728

/-! ## A356728.P1707856789005345367

`∑[∑[a(n-1)-(2-a(n-1))]]` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A356728.P1707856789005345367
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n f2 =>
  f2 (n - 1) - (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356728.P1707856789005345367

namespace A356728

/-- `∑[∑[a(n-1)-(2-a(n-1))]]` -/
def P1707856789005345367.Spec : Prop :=
  ∀ n, P1707856789005345367.a n = A356728 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1707856789005345367.correct : P1707856789005345367.Spec := by
  sequence_tactic Tactics.keepers_merged [A356728] [A356728.P1707856789005345367.f2, A356728.P1707856789005345367.f1, A356728.P1707856789005345367.a, A356728.P11203820675646910882.a] []

end A356728

/-! ## A356728.P16457914157543778744

`∑[record[A072946(n)+n]]`
-/

namespace A356728.P16457914157543778744
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072946 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356728.P16457914157543778744

namespace A356728

/-- `∑[record[A072946(n)+n]]` -/
def P16457914157543778744.Spec : Prop :=
  ∀ n, P16457914157543778744.a n = A356728 (n + 1)

end A356728

/-!
# A356729: Numbers having at least 4 distinct partitions into exactly 3 parts with the same product.

The programs for A356729, there is no canonical definition to state claims against.
-/

/-! ## A356729.P3084178102874932510

`A194299(A345187(3*n+5)+A274435(n+1))`
-/

namespace A356729.P3084178102874932510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194299 (A345187 (3 * n + 5) + A274435 (n + 1)).toNat

end

end A356729.P3084178102874932510

/-! ## A356729.P1079170849008297663

`A002024(A345187(3*n+5)+A287400(2*(n+2)))`
-/

namespace A356729.P1079170849008297663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A345187 (3 * n + 5) + A287400 (2 * (n + 2))).toNat

end

end A356729.P1079170849008297663

/-!
# A356730: Conductor of the elliptic curve y^2 = x^3 + n.

The programs for A356730, there is no canonical definition to state claims against.
-/

/-! ## A356730.P15555495124011482058

`A356731(A305548(1+n))`
-/

namespace A356730.P15555495124011482058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356731 (A305548 (1 + n)).toNat

end

end A356730.P15555495124011482058

/-!
# A356731: Conductor of the elliptic curve y^2 = x^3 - n.

The programs for A356731, there is no canonical definition to state claims against.
-/

/-! ## A356731.P4625535499864535060

`A356730(A305548(1+n))`
-/

namespace A356731.P4625535499864535060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356730 (A305548 (1 + n)).toNat

end

end A356731.P4625535499864535060

/-!
# A356733: Number of neighborless parts in the integer partition with Heinz number n.

The programs for A356733, the canonical program `A356733.P2832013835477743224` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356733 has offset 1).

The definition of A356733 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356733.P7484498446147208610

`A001221(n+1)-A356735(n+1)`
-/

namespace A356733.P7484498446147208610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A356735 (n + 1)

end

end A356733.P7484498446147208610

namespace A356733

/-- `A001221(n+1)-A356735(n+1)` -/
def P7484498446147208610.Spec : Prop :=
  ∀ n, P7484498446147208610.a n = A356733 (n + 1)

end A356733

/-! ## A356733.P18196638472405068736

`A287170(n+1)-A287170(A322361(n+1))`
-/

namespace A356733.P18196638472405068736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287170 (n + 1) - A287170 (A322361 (n + 1)).toNat

end

end A356733.P18196638472405068736

namespace A356733

/-- `A287170(n+1)-A287170(A322361(n+1))` -/
def P18196638472405068736.Spec : Prop :=
  ∀ n, P18196638472405068736.a n = A356733 (n + 1)

end A356733

/-! ## A356733.P2832013835477743224

`A287170(n+1)-A287170(A330749(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356733

/-- `A287170(n+1)-A287170(A330749(n+1))` -/
def P2832013835477743224.Spec : Prop :=
  ∀ n, P2832013835477743224.a n = A356733 (n + 1)

theorem P2832013835477743224.correct : P2832013835477743224.Spec := by
  intro n
  simp only [A356733, Nat.add_sub_cancel]

end A356733

/-! ## A356733.P2446877625926038488

`∑{e}[∏{p}[n+1, #], #]-A061498(A322361(n+1)²)`
-/

namespace A356733.P2446877625926038488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A061498 (A322361 (n + 1) ^ 2).toNat

end

end A356733.P2446877625926038488

namespace A356733

/-- `∑{e}[∏{p}[n+1, #], #]-A061498(A322361(n+1)²)` -/
def P2446877625926038488.Spec : Prop :=
  ∀ n, P2446877625926038488.a n = A356733 (n + 1)

end A356733

/-! ## A356733.P6100792167210588996

`∑{e}[∏{p}[n+1, #], #]-A061498(A322361((n+1)²))`
-/

namespace A356733.P6100792167210588996
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - A061498 (A322361 ((n + 1) ^ 2)).toNat

end

end A356733.P6100792167210588996

namespace A356733

/-- `∑{e}[∏{p}[n+1, #], #]-A061498(A322361((n+1)²))` -/
def P6100792167210588996.Spec : Prop :=
  ∀ n, P6100792167210588996.a n = A356733 (n + 1)

end A356733

/-! ## A356733.P144885448815678203

`A000523(A034444(n+1))-A323014(A322361((n+1)²)²)`
-/

namespace A356733.P144885448815678203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A034444 (n + 1)).toNat - A323014 (A322361 ((n + 1) ^ 2) ^ 2).toNat

end

end A356733.P144885448815678203

namespace A356733

/-- `A000523(A034444(n+1))-A323014(A322361((n+1)²)²)` -/
def P144885448815678203.Spec : Prop :=
  ∀ n, P144885448815678203.a n = A356733 (n + 1)

end A356733

/-! ## A356733.P15974201403681373302

`val(A356231(∏{p}[n+1, #]), 2)`
-/

namespace A356733.P15974201403681373302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A356231 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat 2

end

end A356733.P15974201403681373302

namespace A356733

/-- `val(A356231(∏{p}[n+1, #]), 2)` -/
def P15974201403681373302.Spec : Prop :=
  ∀ n, (P15974201403681373302.a n : ℤ) = A356733 (n + 1)

end A356733

/-! ## A356733.P7924334572319166170

`val(A356231(A007947(n+1)), 2)`
-/

namespace A356733.P7924334572319166170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A356231 (A007947 (n + 1)).toNat).toNat 2

end

end A356733.P7924334572319166170

namespace A356733

/-- `val(A356231(A007947(n+1)), 2)` -/
def P7924334572319166170.Spec : Prop :=
  ∀ n, (P7924334572319166170.a n : ℤ) = A356733 (n + 1)

end A356733

/-!
# A356734: Heinz numbers of integer partitions with at least one neighborless part.

The programs for A356734, there is no canonical definition to state claims against.
-/

/-! ## A356734.P9360910196983582470

`lt[0, A356733(n+2)]+2`
-/

namespace A356734.P9360910196983582470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356733 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A356734.P9360910196983582470

/-! ## A356734.P13534983578158081281

`lt[8, 8*a(A356733(n))]` with `a(0)=1`
-/

namespace A356734.P13534983578158081281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  8 * f2 (A356733 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356734.P13534983578158081281

/-! ## A356734.P3751264593699688948

`comp[A356736(1+n)-1]+1`
-/

namespace A356734.P3751264593699688948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356736 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A356734.P3751264593699688948

/-! ## A356734.P9735171645586965444

`comp[A066312(1+n)-2]+2`
-/

namespace A356734.P9735171645586965444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A356734.P9735171645586965444

/-! ## A356734.P4928158768340917877

`lt[2, A083420(a(A356733(n)))]` with `a(0)=0`
-/

namespace A356734.P4928158768340917877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A083420 (f2 (A356733 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356734.P4928158768340917877

/-! ## A356734.P16432616098530192208

`lt[2, A155630(a(A356733(n)))]` with `a(0)=0`
-/

namespace A356734.P16432616098530192208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A155630 (f2 (A356733 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356734.P16432616098530192208

/-! ## A356734.P5754804397136693688

`lt[42, A008725(a(A356733(n)))]` with `a(0)=13, a(1)=22`
-/

namespace A356734.P5754804397136693688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  42

def f2 : ℕ → ℤ := SequenceMachineLib.rec [13, 22] fun n f2 =>
  A008725 (f2 (A356733 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356734.P5754804397136693688

/-! ## A356734.P5172315751815836291

`lt[42, A018900(a(A356733(n)))]` with `a(0)=13, a(1)=22`
-/

namespace A356734.P5172315751815836291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  42

def f2 : ℕ → ℤ := SequenceMachineLib.rec [13, 22] fun n f2 =>
  A018900 (f2 (A356733 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356734.P5172315751815836291

/-! ## A356734.P14913955664328241755

`comp[A023443(A356736(n+1))]+1`
-/

namespace A356734.P14913955664328241755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A356736 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A356734.P14913955664328241755

/-! ## A356734.P14913488773937006565

`comp[A356736(n+1)%A356690(n)]`
-/

namespace A356734.P14913488773937006565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356736 (n + 1)) (A356690 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356734.P14913488773937006565

/-!
# A356735: Number of distinct parts that have neighbors in the integer partition with Heinz number n.

The programs for A356735, the canonical program `A356735.P13560131192145601515` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356735 has offset 1).

The definition of A356735 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356735.P13560131192145601515

`∑{p}[n+1, gcd(n, #)]-A356733(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A356735

/-- `∑{p}[n+1, gcd(n, #)]-A356733(n+1)` -/
def P13560131192145601515.Spec : Prop :=
  ∀ n, P13560131192145601515.a n = A356735 (n + 1)

theorem P13560131192145601515.correct : P13560131192145601515.Spec := by
  intro n
  simp only [A356735, Nat.add_sub_cancel]

end A356735

/-! ## A356735.P7687815608249478241

`A001221(n+1)-A356733(n+1)`
-/

namespace A356735.P7687815608249478241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A356733 (n + 1)

end

end A356735.P7687815608249478241

namespace A356735

/-- `A001221(n+1)-A356733(n+1)` -/
def P7687815608249478241.Spec : Prop :=
  ∀ n, P7687815608249478241.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P3296969660794235035

`A001222(A007947(1+n))-A356733(n+1)`
-/

namespace A356735.P3296969660794235035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007947 (1 + n)).toNat - A356733 (n + 1)

end

end A356735.P3296969660794235035

namespace A356735

/-- `A001222(A007947(1+n))-A356733(n+1)` -/
def P3296969660794235035.Spec : Prop :=
  ∀ n, P3296969660794235035.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P1209560028688462299

`A356227(A034444(n+1))-A356733(n+1)`
-/

namespace A356735.P1209560028688462299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356227 (A034444 (n + 1)).toNat - A356733 (n + 1)

end

end A356735.P1209560028688462299

namespace A356735

/-- `A356227(A034444(n+1))-A356733(n+1)` -/
def P1209560028688462299.Spec : Prop :=
  ∀ n, P1209560028688462299.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P6624949094692176740

`A049298(A322361(n+1)²)`
-/

namespace A356735.P6624949094692176740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049298 (A322361 (n + 1) ^ 2).toNat

end

end A356735.P6624949094692176740

namespace A356735

/-- `A049298(A322361(n+1)²)` -/
def P6624949094692176740.Spec : Prop :=
  ∀ n, P6624949094692176740.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P10351436775853621321

`A061498(A322361(n+1)²)`
-/

namespace A356735.P10351436775853621321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061498 (A322361 (n + 1) ^ 2).toNat

end

end A356735.P10351436775853621321

namespace A356735

/-- `A061498(A322361(n+1)²)` -/
def P10351436775853621321.Spec : Prop :=
  ∀ n, P10351436775853621321.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P13946339393955992867

`A049298(A322361((n+1)²))`
-/

namespace A356735.P13946339393955992867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049298 (A322361 ((n + 1) ^ 2)).toNat

end

end A356735.P13946339393955992867

namespace A356735

/-- `A049298(A322361((n+1)²))` -/
def P13946339393955992867.Spec : Prop :=
  ∀ n, P13946339393955992867.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P14550256956808338752

`A384890(A087207(n+1)*A296210(n+1))`
-/

namespace A356735.P14550256956808338752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384890 (A087207 (n + 1) * A296210 (n + 1)).toNat

end

end A356735.P14550256956808338752

namespace A356735

/-- `A384890(A087207(n+1)*A296210(n+1))` -/
def P14550256956808338752.Spec : Prop :=
  ∀ n, P14550256956808338752.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P13533351425067950815

`A323014(A322361((n+1)²)²)`
-/

namespace A356735.P13533351425067950815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (A322361 ((n + 1) ^ 2) ^ 2).toNat

end

end A356735.P13533351425067950815

namespace A356735

/-- `A323014(A322361((n+1)²)²)` -/
def P13533351425067950815.Spec : Prop :=
  ∀ n, P13533351425067950815.a n = A356735 (n + 1)

end A356735

/-! ## A356735.P4169822683636522980

`8%A356231(A007947(n+1))`
-/

namespace A356735.P4169822683636522980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 8 (A356231 (A007947 (n + 1)).toNat)

end

end A356735.P4169822683636522980

namespace A356735

/-- `8%A356231(A007947(n+1))` -/
def P4169822683636522980.Spec : Prop :=
  ∀ n, P4169822683636522980.a n = A356735 (n + 1)

end A356735

/-!
# A356736: Heinz numbers of integer partitions with no neighborless parts.

The programs for A356736, there is no canonical definition to state claims against.
-/

/-! ## A356736.P13091400728271266991

`eq[0, A356733(n+1)]+1`
-/

namespace A356736.P13091400728271266991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356733 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356736.P13091400728271266991

/-! ## A356736.P2013410124640707686

`eq[8, 8*a(A356733(n))]` with `a(0)=1`
-/

namespace A356736.P2013410124640707686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  8 * f2 (A356733 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356736.P2013410124640707686

/-! ## A356736.P13607302412517429745

`eq[8, A143942(a(A356733(n)))]` with `a(0)=3, a(1)=8`
-/

namespace A356736.P13607302412517429745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n f2 =>
  A143942 (f2 (A356733 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356736.P13607302412517429745

/-! ## A356736.P17714019087967912052

`eq[A001221(n+1), A356735(n+1)]+1`
-/

namespace A356736.P17714019087967912052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356735 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A356736.P17714019087967912052

/-! ## A356736.P10960046707862437710

`∪[A000389(A348931(n+1)), A066312(n+1)]`
-/

namespace A356736.P10960046707862437710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 (A348931 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356736.P10960046707862437710

/-! ## A356736.P16353724044493416731

`∪[A066312(n+1), A111696(A023855(3*n+2))]`
-/

namespace A356736.P16353724044493416731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111696 (A023855 (3 * n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356736.P16353724044493416731

/-!
# A356737: Number of integer partitions of n into odd parts covering an interval of odd numbers.

The programs for A356737, there is no canonical definition to state claims against.
-/

/-! ## A356737.P4817091459913492272

`A309683(n)+A245656(A200935(n+1))`
-/

namespace A356737.P4817091459913492272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309683 n + A245656 (A200935 (n + 1)).toNat

end

end A356737.P4817091459913492272

/-! ## A356737.P11527687995998911013

`A309683(n)+A249351(A228754(n+1))`
-/

namespace A356737.P11527687995998911013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309683 n + A249351 (A228754 (n + 1)).toNat

end

end A356737.P11527687995998911013

/-! ## A356737.P18236812180292304927

`A261585(A131613(n+1)+A000040(n+1))`
-/

namespace A356737.P18236812180292304927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 (A131613 (n + 1) + A000040 (n + 1)).toNat

end

end A356737.P18236812180292304927

/-! ## A356737.P8802278581214529850

`A065033(lt[A302680(n+1), A001462(2*n+3)])`
-/

namespace A356737.P8802278581214529850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A356737.P8802278581214529850

/-!
# A356741: a(n) is the least prime(m) such that prime(n) + prime(m)# is prime, where prime(m)# denotes the product of the first m primes, or -1 if no such prime(m) exists.

The programs for A356741, there is no canonical definition to state claims against.
-/

/-! ## A356741.P12577305689177083681

`A000040(A100380(n+2))`
-/

namespace A356741.P12577305689177083681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A100380 (n + 2)).toNat

end

end A356741.P12577305689177083681

/-! ## A356741.P2692837797145076738

`1+A006093(A100380(2+n))`
-/

namespace A356741.P2692837797145076738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A006093 (A100380 (2 + n)).toNat

end

end A356741.P2692837797145076738

/-! ## A356741.P1281745733772485552

`A100484(A100380(n+2))%(A046315(n+1)+2)/2`
-/

namespace A356741.P1281745733772485552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A100484 (A100380 (n + 2)).toNat) (A046315 (n + 1) + 2) : ℚ) / 2

end

end A356741.P1281745733772485552

/-! ## A356741.P9168340703562181240

`A100370(A100380(n+2)%A100348(n+1))`
-/

namespace A356741.P9168340703562181240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100370 (Int.tmod (A100380 (n + 2)) (A100348 (n + 1))).toNat

end

end A356741.P9168340703562181240

/-! ## A356741.P16838851861251434164

`A087040(A282302(n+1))`
-/

namespace A356741.P16838851861251434164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087040 (A282302 (n + 1)).toNat

end

end A356741.P16838851861251434164

/-!
# A356742: Numbers k such that k and k+2 both have exactly 4 divisors.

The programs for A356742, there is no canonical definition to state claims against.
-/

/-! ## A356742.P2143993481583923214

`A189974(1+n)-1`
-/

namespace A356742.P2143993481583923214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189974 (1 + n) - 1

end

end A356742.P2143993481583923214

/-! ## A356742.P16924519014149503022

`filter[A062832(1+n), A354927(#)]`
-/

namespace A356742.P16924519014149503022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A356742.P16924519014149503022

/-! ## A356742.P4079175395020205855

`∩[A007422(1+n), A062832(n+1)]`
-/

namespace A356742.P4079175395020205855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P4079175395020205855

/-! ## A356742.P4102818299821740664

`∩[A030513(n+1), A062832(n+1)]`
-/

namespace A356742.P4102818299821740664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P4102818299821740664

/-! ## A356742.P2468480599027069459

`∩[A007422(n+2)-2, A007422(n+2)]`
-/

namespace A356742.P2468480599027069459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P2468480599027069459

/-! ## A356742.P4600032489974505073

`∩[A062832(n+1), A332269(n+1)]`
-/

namespace A356742.P4600032489974505073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332269 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P4600032489974505073

/-! ## A356742.P2864419318709047252

`∩[A062832(n+1), A323644(n+1)]`
-/

namespace A356742.P2864419318709047252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P2864419318709047252

/-! ## A356742.P11794128479407444458

`∩[A067888(n+1)-1, A323644(n+1)]`
-/

namespace A356742.P11794128479407444458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067888 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P11794128479407444458

/-! ## A356742.P9798667509553017201

`A023443(A189974(n+1))`
-/

namespace A356742.P9798667509553017201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A189974 (n + 1)).toNat

end

end A356742.P9798667509553017201

/-! ## A356742.P2588002609797751054

`A289207(A189974(n+1)+1)`
-/

namespace A356742.P2588002609797751054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A189974 (n + 1) + 1).toNat

end

end A356742.P2588002609797751054

/-! ## A356742.P11216920308464690902

`eq[A100577(n+1), A189827(n+2)]+1`
-/

namespace A356742.P11216920308464690902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189827 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A356742.P11216920308464690902

/-! ## A356742.P2576637500814726520

`eq[A000108(A032741(n)), A334954(n+2)]`
-/

namespace A356742.P2576637500814726520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A032741 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334954 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356742.P2576637500814726520

/-! ## A356742.P7564871263405450155

`eq[A286002(n+2)², A034714(A059292(n+2))]`
-/

namespace A356742.P7564871263405450155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286002 (n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034714 (A059292 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356742.P7564871263405450155

/-! ## A356742.P16998959033747098087

`∩[A062832(n+1), A130763(n+1)]`
-/

namespace A356742.P16998959033747098087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356742.P16998959033747098087

/-!
# A356743: Numbers k such that k and k+2 both have exactly 6 divisors.

The programs for A356743, there is no canonical definition to state claims against.
-/

/-! ## A356743.P14795004395894681421

`A190267(1+n)-1`
-/

namespace A356743.P14795004395894681421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190267 (1 + n) - 1

end

end A356743.P14795004395894681421

/-! ## A356743.P9138749230932179897

`∩[A030515(n+1)-2, A030515(n+1)]`
-/

namespace A356743.P9138749230932179897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356743.P9138749230932179897

/-! ## A356743.P1048918977497782013

`∩[A030515(n+1), A062832(n+1)]`
-/

namespace A356743.P1048918977497782013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356743.P1048918977497782013

/-! ## A356743.P16630330312864162803

`∩[A062832(n+1), A253388(n+1)]`
-/

namespace A356743.P16630330312864162803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253388 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356743.P16630330312864162803

/-! ## A356743.P1141560940528827677

`∩[A062832(n+1), A393940(n+1)]`
-/

namespace A356743.P1141560940528827677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393940 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356743.P1141560940528827677

/-! ## A356743.P6342629297538973153

`A066182(A190267(n+1))`
-/

namespace A356743.P6342629297538973153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (A190267 (n + 1)).toNat

end

end A356743.P6342629297538973153

/-!
# A356744: Numbers k such that both k and k+2 have exactly 8 divisors.

The programs for A356744, the canonical program `A356744.P10025507909788214387` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356744 has offset 1).

The definition of A356744 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1489 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356744.P10025507909788214387

`∩[A030626(n+1), A062832(n+1)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356744

/-- `∩[A030626(n+1), A062832(n+1)]` -/
def P10025507909788214387.Spec : Prop :=
  ∀ n, (P10025507909788214387.a n : ℤ) = A356744 (n + 1)

theorem P10025507909788214387.correct : P10025507909788214387.Spec := by
  intro n
  simp only [A356744, Nat.add_sub_cancel]

end A356744

/-! ## A356744.P5072741277600524598

`∩[A062832(n+1), A111398(n+1)]`
-/

namespace A356744.P5072741277600524598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111398 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P5072741277600524598

namespace A356744

/-- `∩[A062832(n+1), A111398(n+1)]` -/
def P5072741277600524598.Spec : Prop :=
  ∀ n, (P5072741277600524598.a n : ℤ) = A356744 (n + 1)

end A356744

/-! ## A356744.P9349173498961823624

`∩[A030626(n+2)-2, A030626(n+2)]`
-/

namespace A356744.P9349173498961823624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030626 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030626 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P9349173498961823624

namespace A356744

/-- `∩[A030626(n+2)-2, A030626(n+2)]` -/
def P9349173498961823624.Spec : Prop :=
  ∀ n, (P9349173498961823624.a n : ℤ) = A356744 (n + 1)

end A356744

/-! ## A356744.P10425528178271360051

`∩[A111398(n+2)-2, A111398(n+2)]`
-/

namespace A356744.P10425528178271360051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111398 (n + 2) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111398 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P10425528178271360051

namespace A356744

/-- `∩[A111398(n+2)-2, A111398(n+2)]` -/
def P10425528178271360051.Spec : Prop :=
  ∀ n, (P10425528178271360051.a n : ℤ) = A356744 (n + 1)

end A356744

/-! ## A356744.P7220482470969011219

`∩[A030626(n+2), A171950(A030626(n+2))]`
-/

namespace A356744.P7220482470969011219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030626 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171950 (A030626 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P7220482470969011219

namespace A356744

/-- `∩[A030626(n+2), A171950(A030626(n+2))]` -/
def P7220482470969011219.Spec : Prop :=
  ∀ n, (P7220482470969011219.a n : ℤ) = A356744 (n + 1)

end A356744

/-! ## A356744.P16985145982587362348

`∩[A111398(n+2), A171950(A111398(n+2))]`
-/

namespace A356744.P16985145982587362348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111398 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171950 (A111398 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P16985145982587362348

namespace A356744

/-- `∩[A111398(n+2), A171950(A111398(n+2))]` -/
def P16985145982587362348.Spec : Prop :=
  ∀ n, (P16985145982587362348.a n : ℤ) = A356744 (n + 1)

end A356744

/-! ## A356744.P15188409025072990738

`∩[A062832(n+1), A139588(n+1)]`
-/

namespace A356744.P15188409025072990738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062832 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356744.P15188409025072990738

namespace A356744

/-- `∩[A062832(n+1), A139588(n+1)]` -/
def P15188409025072990738.Spec : Prop :=
  ∀ n, (P15188409025072990738.a n : ℤ) = A356744 (n + 1)

end A356744

/-!
# A356746: Number of 2-colored labeled directed acyclic graphs on n nodes such that all black nodes are sources.

The programs for A356746, there is no canonical definition to state claims against.
-/

/-! ## A356746.P6847530986003619538

`A002131(A394492(n)+n)`
-/

namespace A356746.P6847530986003619538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002131 (A394492 n + (n : ℤ)).toNat

end

end A356746.P6847530986003619538

/-!
# A356748: Numbers k such that k and k+1 are both products of 2 triangular numbers.

The programs for A356748, there is no canonical definition to state claims against.
-/

/-! ## A356748.P4988037287934538097

`∩[A085780(n+1)-1, A085780(n+1)]`
-/

namespace A356748.P4988037287934538097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356748.P4988037287934538097

/-! ## A356748.P4751917929373573027

`∩[A085780(n+1), A023443(A085780(n+1))]`
-/

namespace A356748.P4751917929373573027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A085780 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356748.P4751917929373573027

/-! ## A356748.P10368091487193738424

`filter[A085780(n+1), A209434(#)]`
-/

namespace A356748.P10368091487193738424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209434 (f1 j).toNat = 1) n)

end

end A356748.P10368091487193738424

/-!
# A356749: a(n) is the number of trailing 1's in the dual Zeckendorf representation of n (A104326).

The programs for A356749, the canonical program `A356749.P7001661797573302836` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356749 has offset 0).

The definition of A356749 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356749.P12025394089159112424

`Δ[a(floor(n/ϕ))+n]-1` with `a(0)=0`
-/

namespace A356749.P12025394089159112424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℝ) / Real.goldenRatio⌋.toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A356749.P12025394089159112424

namespace A356749

/-- `Δ[a(floor(n/ϕ))+n]-1` -/
def P12025394089159112424.Spec : Prop :=
  ∀ n, P12025394089159112424.a n = A356749 n

end A356749

/-! ## A356749.P15642928079356560734

`val(A052499(n), 2)`
-/

namespace A356749.P15642928079356560734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A052499 n).toNat 2

end

end A356749.P15642928079356560734

namespace A356749

/-- `val(A052499(n), 2)` -/
def P15642928079356560734.Spec : Prop :=
  ∀ n, (P15642928079356560734.a n : ℤ) = A356749 n

end A356749

/-! ## A356749.P16309926220813349122

`A083368(1+n)-1`
-/

namespace A356749.P16309926220813349122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083368 (1 + n) - 1

end

end A356749.P16309926220813349122

namespace A356749

/-- `A083368(1+n)-1` -/
def P16309926220813349122.Spec : Prop :=
  ∀ n, P16309926220813349122.a n = A356749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16309926220813349122.correct : P16309926220813349122.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356749] [A356749.P16309926220813349122.a, A356749.P7001661797573302836.a] [A035614, A035614.P10309424226365457496.a, A083368, A083368.P5965228121584232260.a, A361989, A361989.P2689510740431827614.a, A035612, A035612.P10790304675127339633.a, A130312, A130312.P4153789337100935269.a, A194029, A194029.P3923932250120237143.a, A000045, A000045.P11838749114346432762.a, A022340, A022340.P3334581410869230776.a, A066628, A066628.P4571683134443220888.f1, A066628.P4571683134443220888.a, A072649, A072649.P9617326913925617377.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A022342, A022342.P1190268710273068250.a, A108852, A108852.P5937880573768577985.f1, A108852.P5937880573768577985.a]

end A356749

/-! ## A356749.P5564374329883645724

`val(A232559(n+1), 2)`
-/

namespace A356749.P5564374329883645724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A232559 (n + 1)).toNat 2

end

end A356749.P5564374329883645724

namespace A356749

/-- `val(A232559(n+1), 2)` -/
def P5564374329883645724.Spec : Prop :=
  ∀ n, (P5564374329883645724.a n : ℤ) = A356749 n

end A356749

/-! ## A356749.P13126010914462831526

`val(A003754(n+1)+1, 2)`
-/

namespace A356749.P13126010914462831526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003754 (n + 1) + 1).toNat 2

end

end A356749.P13126010914462831526

namespace A356749

/-- `val(A003754(n+1)+1, 2)` -/
def P13126010914462831526.Spec : Prop :=
  ∀ n, (P13126010914462831526.a n : ℤ) = A356749 n

end A356749

/-! ## A356749.P7001661797573302836

`A035614(A361989(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356749

/-- `A035614(A361989(n+1))` -/
def P7001661797573302836.Spec : Prop :=
  ∀ n, P7001661797573302836.a n = A356749 n

theorem P7001661797573302836.correct : P7001661797573302836.Spec := by
  intro n
  simp only [A356749]

end A356749

/-! ## A356749.P11362558481991403264

`val(A336231(n+2), 2)`
-/

namespace A356749.P11362558481991403264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A336231 (n + 2)).toNat 2

end

end A356749.P11362558481991403264

namespace A356749

/-- `val(A336231(n+2), 2)` -/
def P11362558481991403264.Spec : Prop :=
  ∀ n, (P11362558481991403264.a n : ℤ) = A356749 n

end A356749

/-! ## A356749.P14070400982684673136

`A063250(A011782(A083368(n+1)))`
-/

namespace A356749.P14070400982684673136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063250 (A011782 (A083368 (n + 1)).toNat).toNat

end

end A356749.P14070400982684673136

namespace A356749

/-- `A063250(A011782(A083368(n+1)))` -/
def P14070400982684673136.Spec : Prop :=
  ∀ n, P14070400982684673136.a n = A356749 n

end A356749

/-! ## A356749.P7118316454048686720

`A200748(n)%A083368(n+1)`
-/

namespace A356749.P7118316454048686720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A083368 (n + 1))

end

end A356749.P7118316454048686720

namespace A356749

/-- `A200748(n)%A083368(n+1)` -/
def P7118316454048686720.Spec : Prop :=
  ∀ n, P7118316454048686720.a n = A356749 n

end A356749

/-! ## A356749.P13752564915756602916

`A058197(n+1)%A083368(n+1)`
-/

namespace A356749.P13752564915756602916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058197 (n + 1)) (A083368 (n + 1))

end

end A356749.P13752564915756602916

namespace A356749

/-- `A058197(n+1)%A083368(n+1)` -/
def P13752564915756602916.Spec : Prop :=
  ∀ n, P13752564915756602916.a n = A356749 n

end A356749

/-! ## A356749.P1090163954358380278

`A290255(A385818(n+1))`
-/

namespace A356749.P1090163954358380278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290255 (A385818 (n + 1)).toNat

end

end A356749.P1090163954358380278

namespace A356749

/-- `A290255(A385818(n+1))` -/
def P1090163954358380278.Spec : Prop :=
  ∀ n, P1090163954358380278.a n = A356749 n

end A356749

/-! ## A356749.P7212880121685416214

`A007814(A232559(n+1))`
-/

namespace A356749.P7212880121685416214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A232559 (n + 1)).toNat

end

end A356749.P7212880121685416214

namespace A356749

/-- `A007814(A232559(n+1))` -/
def P7212880121685416214.Spec : Prop :=
  ∀ n, P7212880121685416214.a n = A356749 n

end A356749

/-! ## A356749.P3557406771020869070

`A035612(A280514(n+1))-1`
-/

namespace A356749.P3557406771020869070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (A280514 (n + 1)).toNat - 1

end

end A356749.P3557406771020869070

namespace A356749

/-- `A035612(A280514(n+1))-1` -/
def P3557406771020869070.Spec : Prop :=
  ∀ n, P3557406771020869070.a n = A356749 n

end A356749

/-! ## A356749.P12237002340318716696

`A007814(A052499(n))`
-/

namespace A356749.P12237002340318716696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A052499 n).toNat

end

end A356749.P12237002340318716696

namespace A356749

/-- `A007814(A052499(n))` -/
def P12237002340318716696.Spec : Prop :=
  ∀ n, P12237002340318716696.a n = A356749 n

end A356749

/-! ## A356749.P14542939959424843306

`A001511(A003754(n+1)+1)-1`
-/

namespace A356749.P14542939959424843306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A003754 (n + 1) + 1).toNat - 1

end

end A356749.P14542939959424843306

namespace A356749

/-- `A001511(A003754(n+1)+1)-1` -/
def P14542939959424843306.Spec : Prop :=
  ∀ n, P14542939959424843306.a n = A356749 n

end A356749

/-! ## A356749.P13704775972235015442

`A091090(A358654(n+1))-1`
-/

namespace A356749.P13704775972235015442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091090 (A358654 (n + 1)).toNat - 1

end

end A356749.P13704775972235015442

namespace A356749

/-- `A091090(A358654(n+1))-1` -/
def P13704775972235015442.Spec : Prop :=
  ∀ n, P13704775972235015442.a n = A356749 n

end A356749

/-! ## A356749.P1273864372568735170

`A050605(A247648(n+1))`
-/

namespace A356749.P1273864372568735170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 (A247648 (n + 1)).toNat

end

end A356749.P1273864372568735170

namespace A356749

/-- `A050605(A247648(n+1))` -/
def P1273864372568735170.Spec : Prop :=
  ∀ n, P1273864372568735170.a n = A356749 n

end A356749

/-! ## A356749.P9252410441683148175

`A107782(2*A052499(n))`
-/

namespace A356749.P9252410441683148175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107782 (2 * A052499 n).toNat

end

end A356749.P9252410441683148175

namespace A356749

/-- `A107782(2*A052499(n))` -/
def P9252410441683148175.Spec : Prop :=
  ∀ n, P9252410441683148175.a n = A356749 n

end A356749

/-! ## A356749.P263814837809945992

`A063574(A365809(n+1))`
-/

namespace A356749.P263814837809945992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063574 (A365809 (n + 1)).toNat

end

end A356749.P263814837809945992

namespace A356749

/-- `A063574(A365809(n+1))` -/
def P263814837809945992.Spec : Prop :=
  ∀ n, P263814837809945992.a n = A356749 n

end A356749

/-! ## A356749.P12114311742449279785

`A070198(n)%A083368(n+1)`
-/

namespace A356749.P12114311742449279785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A083368 (n + 1))

end

end A356749.P12114311742449279785

namespace A356749

/-- `A070198(n)%A083368(n+1)` -/
def P12114311742449279785.Spec : Prop :=
  ∀ n, P12114311742449279785.a n = A356749 n

end A356749

/-!
# A356750: Palindromic odd numbers with an odd number of distinct prime factors.

The programs for A356750, the canonical program `A356750.P4038975246333945320` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356750 has offset 1).

The definition of A356750 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 162 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356750.P14746418171996429936

`filter[A029950(1+n), A353673(#)]`
-/

namespace A356750.P14746418171996429936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029950 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353673 (f1 j).toNat = 1) n)

end

end A356750.P14746418171996429936

namespace A356750

/-- `filter[A029950(1+n), A353673(#)]` -/
def P14746418171996429936.Spec : Prop :=
  ∀ n, P14746418171996429936.a n = A356750 (n + 1)

end A356750

/-! ## A356750.P478378246456334201

`filter[A092361(1+n), A353673(#)]`
-/

namespace A356750.P478378246456334201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092361 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353673 (f1 j).toNat = 1) n)

end

end A356750.P478378246456334201

namespace A356750

/-- `filter[A092361(1+n), A353673(#)]` -/
def P478378246456334201.Spec : Prop :=
  ∀ n, P478378246456334201.a n = A356750 (n + 1)

end A356750

/-! ## A356750.P10929740672204411580

`filter[A169824(1+n), A353673(#)]`
-/

namespace A356750.P10929740672204411580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169824 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353673 (f1 j).toNat = 1) n)

end

end A356750.P10929740672204411580

namespace A356750

/-- `filter[A169824(1+n), A353673(#)]` -/
def P10929740672204411580.Spec : Prop :=
  ∀ n, P10929740672204411580.a n = A356750 (n + 1)

end A356750

/-! ## A356750.P5394538100154018140

`filter[A002113(n+2), A353673(#)]`
-/

namespace A356750.P5394538100154018140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353673 (f1 j).toNat = 1) n)

end

end A356750.P5394538100154018140

namespace A356750

/-- `filter[A002113(n+2), A353673(#)]` -/
def P5394538100154018140.Spec : Prop :=
  ∀ n, P5394538100154018140.a n = A356750 (n + 1)

end A356750

/-! ## A356750.P16386222019599980723

`filter[A061917(n+2), A353673(#)]`
-/

namespace A356750.P16386222019599980723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061917 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353673 (f1 j).toNat = 1) n)

end

end A356750.P16386222019599980723

namespace A356750

/-- `filter[A061917(n+2), A353673(#)]` -/
def P16386222019599980723.Spec : Prop :=
  ∀ n, P16386222019599980723.a n = A356750 (n + 1)

end A356750

/-! ## A356750.P5919506524559539730

`∩[A002113(n+1), A098903(n+1)]`
-/

namespace A356750.P5919506524559539730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P5919506524559539730

namespace A356750

/-- `∩[A002113(n+1), A098903(n+1)]` -/
def P5919506524559539730.Spec : Prop :=
  ∀ n, (P5919506524559539730.a n : ℤ) = A356750 (n + 1)

end A356750

/-! ## A356750.P16282194370421893861

`∩[A029950(n+1), A098903(n+1)]`
-/

namespace A356750.P16282194370421893861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P16282194370421893861

namespace A356750

/-- `∩[A029950(n+1), A098903(n+1)]` -/
def P16282194370421893861.Spec : Prop :=
  ∀ n, (P16282194370421893861.a n : ℤ) = A356750 (n + 1)

end A356750

/-! ## A356750.P9296456745707390590

`∩[A061917(n+1), A098903(n+1)]`
-/

namespace A356750.P9296456745707390590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P9296456745707390590

namespace A356750

/-- `∩[A061917(n+1), A098903(n+1)]` -/
def P9296456745707390590.Spec : Prop :=
  ∀ n, (P9296456745707390590.a n : ℤ) = A356750 (n + 1)

end A356750

/-! ## A356750.P4038975246333945320

`∩[A092361(n+1), A098903(n+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A356750

/-- `∩[A092361(n+1), A098903(n+1)]` -/
def P4038975246333945320.Spec : Prop :=
  ∀ n, (P4038975246333945320.a n : ℤ) = A356750 (n + 1)

theorem P4038975246333945320.correct : P4038975246333945320.Spec := by
  intro n
  simp only [A356750, Nat.add_sub_cancel]

end A356750

/-! ## A356750.P10599240484636103165

`∩[A098897(n+1), A098903(n+1)]`
-/

namespace A356750.P10599240484636103165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098903 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P10599240484636103165

namespace A356750

/-- `∩[A098897(n+1), A098903(n+1)]` -/
def P10599240484636103165.Spec : Prop :=
  ∀ n, (P10599240484636103165.a n : ℤ) = A356750 (n + 1)

end A356750

/-! ## A356750.P16062305029521986783

`∩[A098903(n+1), A169824(n+1)]`
-/

namespace A356750.P16062305029521986783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098903 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169824 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P16062305029521986783

namespace A356750

/-- `∩[A098903(n+1), A169824(n+1)]` -/
def P16062305029521986783.Spec : Prop :=
  ∀ n, (P16062305029521986783.a n : ℤ) = A356750 (n + 1)

end A356750

/-! ## A356750.P6067618164114929799

`∩[A029950(n+1), A030230(n+1)]`
-/

namespace A356750.P6067618164114929799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356750.P6067618164114929799

namespace A356750

/-- `∩[A029950(n+1), A030230(n+1)]` -/
def P6067618164114929799.Spec : Prop :=
  ∀ n, (P6067618164114929799.a n : ℤ) = A356750 (n + 1)

end A356750

/-!
# A356751: Positive integers m such that x^2 - x + m contains more than m/2 prime numbers for x = 1, 2, ..., m.

The programs for A356751, there is no canonical definition to state claims against.
-/

/-! ## A356751.P8246065516259388476

`p?[A004736(A352874(n+1))+n]`
-/

namespace A356751.P8246065516259388476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A352874 (n + 1)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A356751.P8246065516259388476

/-! ## A356751.P1165831403608368815

`A000040(eq[char[n²], A363731(3*n+2)])`
-/

namespace A356751.P1165831403608368815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363731 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n)

end

end A356751.P1165831403608368815

/-! ## A356751.P4448686725138451060

`A151800(eq[1, A139462(n+2)]+2-A139460(n+1))`
-/

namespace A356751.P4448686725138451060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139462 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2 : ℤ) - A139460 (n + 1)).toNat

end

end A356751.P4448686725138451060

/-!
# A356752: E.g.f. satisfies A(x) = 1/(1 - x)^(x^2/2 * A(x)).

The programs for A356752, there is no canonical definition to state claims against.
-/

/-! ## A356752.P6642723365095203324

`row(A000217(A375698(n)))`
-/

namespace A356752.P6642723365095203324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A000217 (A375698 n).toNat).toNat

end

end A356752.P6642723365095203324

/-! ## A356752.P6044127001415365193

`A014682(2*A375698(n))`
-/

namespace A356752.P6044127001415365193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (2 * A375698 n).toNat

end

end A356752.P6044127001415365193

/-! ## A356752.P2714142804800021024

`A375698(A153761(n+2)+n)`
-/

namespace A356752.P2714142804800021024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375698 (A153761 (n + 2) + (n : ℤ)).toNat

end

end A356752.P2714142804800021024

/-! ## A356752.P12749686686727406553

`A375698(n)%A003684(n+1)²`
-/

namespace A356752.P12749686686727406553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375698 n) (A003684 (n + 1) ^ 2)

end

end A356752.P12749686686727406553

/-! ## A356752.P938460506850413611

`A375698(n)+A000007(A000110(n))`
-/

namespace A356752.P938460506850413611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375698 n + A000007 (A000110 n).toNat

end

end A356752.P938460506850413611

/-!
# A356753: E.g.f. satisfies A(x) = 1/(1 - x)^(x^3/6 * A(x)).

The programs for A356753, there is no canonical definition to state claims against.
-/

/-! ## A356753.P16867499252440948488

`A026741(A356968(n)+A351493(n))`
-/

namespace A356753.P16867499252440948488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A356968 n + A351493 n).toNat

end

end A356753.P16867499252440948488

/-!
# A356754: Triangle read by rows: T(n,k) = ((n-1)*(n+2))/2 + 2*k.

The programs for A356754, the canonical program `A356754.P15553405362605267409` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356754 has offset 1).

The definition of A356754 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356754.anchor (n : ℕ) : (A356754 (n + 1) : ℚ) = (SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 + (2 * (SequenceMachineLib.triCol n + 1) : ℚ)` in `Proof.A356.A356754`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356754.P15553405362605267409

`row(n)*(row(n)+3)/2+2*(col(n)+1)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356754

/-- `row(n)*(row(n)+3)/2+2*(col(n)+1)` -/
def P15553405362605267409.Spec : Prop :=
  ∀ n, P15553405362605267409.a n = (A356754 (n + 1) : ℚ)

end A356754

/-! ## A356754.P15181756202487920980

`comp[∑[n]]+col(n)`
-/

namespace A356754.P15181756202487920980
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + SequenceMachineLib.triCol n

end

end A356754.P15181756202487920980

namespace A356754

/-- `comp[∑[n]]+col(n)` -/
def P15181756202487920980.Spec : Prop :=
  ∀ n, (P15181756202487920980.a n : ℤ) = A356754 (n + 1)

end A356754

/-! ## A356754.P2470684894963584220

`col(n)+comp[C(n, 2)]`
-/

namespace A356754.P2470684894963584220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356754.P2470684894963584220

namespace A356754

/-- `col(n)+comp[C(n, 2)]` -/
def P2470684894963584220.Spec : Prop :=
  ∀ n, (P2470684894963584220.a n : ℤ) = A356754 (n + 1)

end A356754

/-! ## A356754.P5689605140055051688

`col(n)+lt[0, col(n)]`
-/

namespace A356754.P5689605140055051688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356754.P5689605140055051688

namespace A356754

/-- `col(n)+lt[0, col(n)]` -/
def P5689605140055051688.Spec : Prop :=
  ∀ n, (P5689605140055051688.a n : ℤ) = A356754 (n + 1)

end A356754

/-! ## A356754.P904133680335639835

`col(n)+∑[char[∑[n]]+1]`
-/

namespace A356754.P904133680335639835
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356754.P904133680335639835

namespace A356754

/-- `col(n)+∑[char[∑[n]]+1]` -/
def P904133680335639835.Spec : Prop :=
  ∀ n, (P904133680335639835.a n : ℤ) = A356754 (n + 1)

end A356754

/-! ## A356754.P9688500059368495181

`2+col(n)+n+row(n)`
-/

namespace A356754.P9688500059368495181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + (SequenceMachineLib.triCol n + n) + SequenceMachineLib.triRow n

end

end A356754.P9688500059368495181

namespace A356754

/-- `2+col(n)+n+row(n)` -/
def P9688500059368495181.Spec : Prop :=
  ∀ n, (P9688500059368495181.a n : ℤ) = A356754 (n + 1)

end A356754

/-! ## A356754.P8851680651020829979

`2*(n+1)-C(row(n), 2)`
-/

namespace A356754.P8851680651020829979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ)

end

end A356754.P8851680651020829979

namespace A356754

/-- `2*(n+1)-C(row(n), 2)` -/
def P8851680651020829979.Spec : Prop :=
  ∀ n, P8851680651020829979.a n = A356754 (n + 1)

end A356754

/-! ## A356754.P13630961033981599225

`n+2-(C(row(n), 2)-n)`
-/

namespace A356754.P13630961033981599225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ((Nat.choose (SequenceMachineLib.triRow n) 2 : ℤ) - (n : ℤ))

end

end A356754.P13630961033981599225

namespace A356754

/-- `n+2-(C(row(n), 2)-n)` -/
def P13630961033981599225.Spec : Prop :=
  ∀ n, P13630961033981599225.a n = A356754 (n + 1)

end A356754

/-! ## A356754.P1847063062884669973

`2*(n+1)-C(∑[char[∑[n+1]]], 2)`
-/

namespace A356754.P1847063062884669973
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)

end

end A356754.P1847063062884669973

namespace A356754

/-- `2*(n+1)-C(∑[char[∑[n+1]]], 2)` -/
def P1847063062884669973.Spec : Prop :=
  ∀ n, P1847063062884669973.a n = A356754 (n + 1)

end A356754

/-! ## A356754.P9486180970545638373

`2-C(∑[char[∑[n+1]]], 2)+n+n`
-/

namespace A356754.P9486180970545638373
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ) + (n : ℤ)

end

end A356754.P9486180970545638373

namespace A356754

/-- `2-C(∑[char[∑[n+1]]], 2)+n+n` -/
def P9486180970545638373.Spec : Prop :=
  ∀ n, P9486180970545638373.a n = A356754 (n + 1)

end A356754

/-!
# A356755: Semiprimes k such that k is congruent to 2 modulo k's index in the sequence of semiprimes.

The programs for A356755, there is no canonical definition to state claims against.
-/

/-! ## A356755.P17708536079570804192

`A001358(A106127(n+1))`
-/

namespace A356755.P17708536079570804192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A106127 (n + 1)).toNat

end

end A356755.P17708536079570804192

/-! ## A356755.P10454142108318612600

`A213939(n+1)+A186621(A106127(n+1))`
-/

namespace A356755.P10454142108318612600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213939 (n + 1) + A186621 (A106127 (n + 1)).toNat

end

end A356755.P10454142108318612600

/-!
# A356756: Positive integers m such that x^2 + x + m contains at least m/2 prime numbers for x = 1, 2, ..., m.

The programs for A356756, there is no canonical definition to state claims against.
-/

/-! ## A356756.P206291404388409354

`A356751(n%a(n-1)+2)` with `a(0)=1`
-/

namespace A356756.P206291404388409354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A356751 (Int.tmod (n : ℤ) (a (n - 1)) + 2).toNat

end

end A356756.P206291404388409354

/-! ## A356756.P14673780385071892143

`∪[A128678(A303739(n+1)), A356751(n+4)]`
-/

namespace A356756.P14673780385071892143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128678 (A303739 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356751 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356756.P14673780385071892143

/-! ## A356756.P3439850597987478487

`lt[A136404(A321443(n)), n+1]`
-/

namespace A356756.P3439850597987478487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136404 (A321443 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356756.P3439850597987478487

/-!
# A356758: a(n) is the number of nonzero digits in n!.

The programs for A356758, there is no canonical definition to state claims against.
-/

/-! ## A356758.P4352211139323502200

`A034886(n)-A027869(n)`
-/

namespace A356758.P4352211139323502200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 n - A027869 n

end

end A356758.P4352211139323502200

/-! ## A356758.P4373048935288906791

`A241730(n)+A055642(n)-A027869(n)`
-/

namespace A356758.P4373048935288906791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241730 n + A055642 n - A027869 n

end

end A356758.P4373048935288906791

/-! ## A356758.P14542463537218743400

`A034886(n)-(A191610(n+1)+A137581(n)-n)`
-/

namespace A356758.P14542463537218743400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 n - (A191610 (n + 1) + (A137581 n - (n : ℤ)))

end

end A356758.P14542463537218743400

/-! ## A356758.P17871012064732594765

`A079680(n)+A079714(n)+A079684(n)+A079688(n)+A079690(n)+A079691(n)+A079692(n)+A079693(n)+A079694(n)`
-/

namespace A356758.P17871012064732594765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079680 n + A079714 n + A079684 n + A079688 n + A079690 n + A079691 n + A079692 n + A079693 n + A079694 n

end

end A356758.P17871012064732594765

/-! ## A356758.P11304865829288007666

`A008906(n)-A137581(n)`
-/

namespace A356758.P11304865829288007666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008906 n - A137581 n

end

end A356758.P11304865829288007666

/-! ## A356758.P16047824110205444063

`A008906(n)+A027868(n)-A027869(n)`
-/

namespace A356758.P16047824110205444063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008906 n + (A027868 n - A027869 n)

end

end A356758.P16047824110205444063

/-! ## A356758.P17613785684798594846

`A034886(n)-(A137581(n)+val(A243757(n), 5))`
-/

namespace A356758.P17613785684798594846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034886 n - (A137581 n + (SequenceMachineLib.valuation (A243757 n).toNat 5 : ℤ))

end

end A356758.P17613785684798594846

/-! ## A356758.P6543668527301914217

`∑{digits}[A181952(n), A181952(A047753(#))]`
-/

namespace A356758.P6543668527301914217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A181952 (A047753 x).toNat).sum

end

end A356758.P6543668527301914217

/-! ## A356758.P10369575287210931042

`∑{digits}[A181952(n), A181952(A079692(#))]`
-/

namespace A356758.P10369575287210931042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A181952 (A079692 x).toNat).sum

end

end A356758.P10369575287210931042

/-! ## A356758.P7404741882718981073

`∑{digits}[n!, round(atan(#))]`
-/

namespace A356758.P7404741882718981073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => SequenceMachineLib.roundAway (Real.arctan (x : ℝ))).sum

end

end A356758.P7404741882718981073

/-!
# A356759: Bit-reverse the odd part of the dual Zeckendorf representation of n: a(n) = A022290(A057889(A003754(n+1))).

The programs for A356759, the canonical program `A356759.P17403706661082396773` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356759 has offset 0).

The definition of A356759 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003754, A022290, A057889, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356759.P17403706661082396773

`A022290(A057889(A003754(n+1)))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356759

/-- `A022290(A057889(A003754(n+1)))` -/
def P17403706661082396773.Spec : Prop :=
  ∀ n, P17403706661082396773.a n = A356759 n

theorem P17403706661082396773.correct : P17403706661082396773.Spec := by
  intro n
  simp only [A356759]

end A356759

/-!
# A356760: a(n) = L(2*F(n)) + L(2*F(n+1)), where L(n) is the n-th Lucas number (A000032), and F(n) is the n-th Fibonacci number (A000045).

The programs for A356760, the canonical program `A356760.P8308903421901114083` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356760 has offset 0).

The definition of A356760 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356760.P8308903421901114083

`A316275(n)+A316275(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A356760

/-- `A316275(n)+A316275(n+1)` -/
def P8308903421901114083.Spec : Prop :=
  ∀ n, P8308903421901114083.a n = A356760 n

theorem P8308903421901114083.correct : P8308903421901114083.Spec := by
  intro n
  simp only [A356760]

end A356760

/-! ## A356760.P11232303784181330948

`A000032(2*A000045(n))+A000032(2*A000045(n+1))`
-/

namespace A356760.P11232303784181330948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * A000045 n).toNat + A000032 (2 * A000045 (n + 1)).toNat

end

end A356760.P11232303784181330948

namespace A356760

/-- `A000032(2*A000045(n))+A000032(2*A000045(n+1))` -/
def P11232303784181330948.Spec : Prop :=
  ∀ n, P11232303784181330948.a n = A356760 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11232303784181330948.correct : P11232303784181330948.Spec := by
  sequence_tactic Tactics.offset_window_closers [A356760] [A356760.P11232303784181330948.a, A356760.P8308903421901114083.a] []

end A356760

/-! ## A356760.P618112476567883911

`A005248(A000045(n+1))+A005248(A000045(n))`
-/

namespace A356760.P618112476567883911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 (A000045 (n + 1)).toNat + A005248 (A000045 n).toNat

end

end A356760.P618112476567883911

namespace A356760

/-- `A005248(A000045(n+1))+A005248(A000045(n))` -/
def P618112476567883911.Spec : Prop :=
  ∀ n, P618112476567883911.a n = A356760 n

end A356760

/-! ## A356760.P4643967019913651546

`A169985(A055389(n))+A005248(A303427(2*n+3))`
-/

namespace A356760.P4643967019913651546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 (A055389 n).toNat + A005248 (A303427 (2 * n + 3)).toNat

end

end A356760.P4643967019913651546

namespace A356760

/-- `A169985(A055389(n))+A005248(A303427(2*n+3))` -/
def P4643967019913651546.Spec : Prop :=
  ∀ n, P4643967019913651546.a n = A356760 n

end A356760

/-! ## A356760.P11459271631797339624

`A005248(A303427(2*n+3))+A005248(A103609(2*n))`
-/

namespace A356760.P11459271631797339624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 (A303427 (2 * n + 3)).toNat + A005248 (A103609 (2 * n)).toNat

end

end A356760.P11459271631797339624

namespace A356760

/-- `A005248(A303427(2*n+3))+A005248(A103609(2*n))` -/
def P11459271631797339624.Spec : Prop :=
  ∀ n, P11459271631797339624.a n = A356760 n

end A356760

/-!
# A356761: a(n) = L(2*L(n)) + L(2*L(n+1)), where L(n) is the n-th Lucas number (A000032).

The programs for A356761, the canonical program `A356761.P11169387101489840448` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356761 has offset 0).

The definition of A356761 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356761.P11169387101489840448

`A000032(2*A000032(n))+A000032(2*A000032(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356761

/-- `A000032(2*A000032(n))+A000032(2*A000032(n+1))` -/
def P11169387101489840448.Spec : Prop :=
  ∀ n, P11169387101489840448.a n = A356761 n

theorem P11169387101489840448.correct : P11169387101489840448.Spec := by
  intro n
  simp only [A356761]

end A356761

/-! ## A356761.P14777030651919861679

`A005248(A000032(n+1))+A005248(A000032(n))`
-/

namespace A356761.P14777030651919861679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 (A000032 (n + 1)).toNat + A005248 (A000032 n).toNat

end

end A356761.P14777030651919861679

namespace A356761

/-- `A005248(A000032(n+1))+A005248(A000032(n))` -/
def P14777030651919861679.Spec : Prop :=
  ∀ n, P14777030651919861679.a n = A356761 n

end A356761

/-!
# A356763: Triprime gaps (A114403) in the order of first occurrence.

The programs for A356763, there is no canonical definition to state claims against.
-/

/-! ## A356763.P9226325789289258653

`A114403(lt[0, char[A131939(n+1)]])`
-/

namespace A356763.P9226325789289258653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131939 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114403 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A356763.P9226325789289258653

/-!
# A356766: Least number k such that k and k+2 both have exactly 2n divisors, or -1 if no such number exists.

The programs for A356766, there is no canonical definition to state claims against.
-/

/-! ## A356766.P15290834657408943709

`A190646(n+1)-1`
-/

namespace A356766.P15290834657408943709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190646 (n + 1) - 1

end

end A356766.P15290834657408943709

/-!
# A356768: a(n) = (n^2+n+1)*(n^2+n)*n^2.

The programs for A356768, the canonical program `A356768.P16275254064346373558` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356768 has offset 0).

The definition of A356768 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+n+1)*(n²+n)*n²` (program `A356768.P16275254064346373558`, by `A356768.P16275254064346373558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356768.P16275254064346373558

`(n²+n+1)*(n²+n)*n²`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356768

/-- `(n²+n+1)*(n²+n)*n²` -/
def P16275254064346373558.Spec : Prop :=
  ∀ n, (P16275254064346373558.a n : ℤ) = A356768 n

theorem P16275254064346373558.correct : P16275254064346373558.Spec := by
  intro n
  simp only [A356768]

end A356768

/-! ## A356768.P6560424812721489843

`ogf((6x+126x^2+354x^3+210x^4+24x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A356768.P6560424812721489843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 126, 354, 210, 24] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A356768.P6560424812721489843

namespace A356768

/-- `ogf((6x+126x^2+354x^3+210x^4+24x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P6560424812721489843.Spec : Prop :=
  ∀ n, P6560424812721489843.a n = A356768 n

/-- Found by the tactic `generating_function`. -/
theorem P6560424812721489843.correct : P6560424812721489843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356768, Nat.add_sub_cancel, A356768.P6560424812721489843.a, A356768.P16275254064346373558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A356768

/-! ## A356768.P12300137171337245355

`lcm(n^3, Δ[(n^5-n)/5])`
-/

namespace A356768.P12300137171337245355
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 5 : ℤ) - (n : ℤ) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n ^ 3 : ℤ) (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n))

end

end A356768.P12300137171337245355

namespace A356768

/-- `lcm(n^3, Δ[(n^5-n)/5])` -/
def P12300137171337245355.Spec : Prop :=
  ∀ n, (P12300137171337245355.a n : ℤ) = A356768 n

end A356768

/-! ## A356768.P9488522286087189587

`2*n²*C(n²+n+1, 2)`
-/

namespace A356768.P9488522286087189587
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n ^ 2 * Nat.choose (n ^ 2 + n + 1) 2)

end

end A356768.P9488522286087189587

namespace A356768

/-- `2*n²*C(n²+n+1, 2)` -/
def P9488522286087189587.Spec : Prop :=
  ∀ n, (P9488522286087189587.a n : ℤ) = A356768 n

/-- Found by the tactic `unfold_references`. -/
theorem P9488522286087189587.correct : P9488522286087189587.Spec := by
  intro n
  simp only [A356768, Nat.add_sub_cancel, A356768.P9488522286087189587.a, A356768.P16275254064346373558.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A356768

/-! ## A356768.P3311040746063016897

`abs(n^3*floor((n+1)/Δ[atan(n)]))`
-/

namespace A356768.P3311040746063016897
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 3 : ℤ) * ⌊(n + 1 : ℝ) / (f1 (n + 1) - f1 n)⌋|

end

end A356768.P3311040746063016897

namespace A356768

/-- `abs(n^3*floor((n+1)/Δ[atan(n)]))` -/
def P3311040746063016897.Spec : Prop :=
  ∀ n, P3311040746063016897.a n = A356768 n

end A356768

/-! ## A356768.P11719937493911685346

`abs(n^3*round((n+1)/Δ[atan(n)]))`
-/

namespace A356768.P11719937493911685346
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 3 : ℤ) * SequenceMachineLib.roundAway ((n + 1 : ℝ) / (f1 (n + 1) - f1 n))|

end

end A356768.P11719937493911685346

namespace A356768

/-- `abs(n^3*round((n+1)/Δ[atan(n)]))` -/
def P11719937493911685346.Spec : Prop :=
  ∀ n, P11719937493911685346.a n = A356768 n

end A356768

/-! ## A356768.P14173147209473279710

`A060459(n)-A101362(n)`
-/

namespace A356768.P14173147209473279710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060459 n - A101362 n

end

end A356768.P14173147209473279710

namespace A356768

/-- `A060459(n)-A101362(n)` -/
def P14173147209473279710.Spec : Prop :=
  ∀ n, P14173147209473279710.a n = A356768 n

/-- Found by the tactic `unfold_references`. -/
theorem P14173147209473279710.correct : P14173147209473279710.Spec := by
  intro n
  simp only [A356768, Nat.add_sub_cancel, A356768.P14173147209473279710.a, A356768.P16275254064346373558.a, A060459, A060459.P13091624147768298715.a, A101362, A101362.P467268516433551878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356768

/-! ## A356768.P18303762574625237282

`A027444(n)²-A100019(n)`
-/

namespace A356768.P18303762574625237282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027444 n ^ 2 - A100019 n

end

end A356768.P18303762574625237282

namespace A356768

/-- `A027444(n)²-A100019(n)` -/
def P18303762574625237282.Spec : Prop :=
  ∀ n, P18303762574625237282.a n = A356768 n

/-- Found by the tactic `unfold_references`. -/
theorem P18303762574625237282.correct : P18303762574625237282.Spec := by
  intro n
  simp only [A356768, Nat.add_sub_cancel, A356768.P18303762574625237282.a, A356768.P16275254064346373558.a, A027444, A027444.P13486811862535796769.a, A100019, A100019.P10475415265072854522.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356768

/-! ## A356768.P1951887883403282444

`A027444(n)*A098547(n)-A027444(n)`
-/

namespace A356768.P1951887883403282444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027444 n * A098547 n - A027444 n

end

end A356768.P1951887883403282444

namespace A356768

/-- `A027444(n)*A098547(n)-A027444(n)` -/
def P1951887883403282444.Spec : Prop :=
  ∀ n, P1951887883403282444.a n = A356768 n

/-- Found by the tactic `unfold_references`. -/
theorem P1951887883403282444.correct : P1951887883403282444.Spec := by
  intro n
  simp only [A356768, Nat.add_sub_cancel, A356768.P1951887883403282444.a, A356768.P16275254064346373558.a, A027444, A027444.P13486811862535796769.a, A098547, A098547.P2884746087904860817.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356768

/-! ## A356768.P9225108849891993864

`A002061(n+1)*A100019(n)-A100019(n)`
-/

namespace A356768.P9225108849891993864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (n + 1) * A100019 n - A100019 n

end

end A356768.P9225108849891993864

namespace A356768

/-- `A002061(n+1)*A100019(n)-A100019(n)` -/
def P9225108849891993864.Spec : Prop :=
  ∀ n, P9225108849891993864.a n = A356768 n

/-- Found by the tactic `unfold_references`. -/
theorem P9225108849891993864.correct : P9225108849891993864.Spec := by
  intro n
  simp only [A356768, Nat.add_sub_cancel, A356768.P9225108849891993864.a, A356768.P16275254064346373558.a, A002061, A002061.P13016590216674735232.a, A100019, A100019.P10475415265072854522.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356768

/-! ## A356768.P156728657482516944

`(A102909(n)-A002061(n+1))/A002061(n)`
-/

namespace A356768.P156728657482516944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102909 n - A002061 (n + 1) : ℚ) / (A002061 n : ℚ)

end

end A356768.P156728657482516944

namespace A356768

/-- `(A102909(n)-A002061(n+1))/A002061(n)` -/
def P156728657482516944.Spec : Prop :=
  ∀ n, P156728657482516944.a n = (A356768 n : ℚ)

end A356768

/-! ## A356768.P8378089003929283925

`A091940(n+1)*A100019(n)/A002061(n)`
-/

namespace A356768.P8378089003929283925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091940 (n + 1) * A100019 n : ℚ) / (A002061 n : ℚ)

end

end A356768.P8378089003929283925

namespace A356768

/-- `A091940(n+1)*A100019(n)/A002061(n)` -/
def P8378089003929283925.Spec : Prop :=
  ∀ n, P8378089003929283925.a n = (A356768 n : ℚ)

end A356768

/-!
# A356770: a(n) is the number of equations in the set {x+2y=n, 2x+3y=n, ..., k*x+(k+1)*y=n, ..., n*x+(n+1)*y=n} which admit at least one nonnegative integer solution.

The programs for A356770, there is no canonical definition to state claims against.
-/

/-! ## A356770.P1891742227090547997

`ceil(∏{e}[n+1, #+1]/2)+ceil(2*sqrt(n+1))-2`
-/

namespace A356770.P1891742227090547997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / 2⌉ + (⌈2 * Real.sqrt (n + 1 : ℝ)⌉ - 2)

end

end A356770.P1891742227090547997

/-! ## A356770.P1129812328695937700

`A072670(n)+floor(1/Δ[sqrt(n)])`
-/

namespace A356770.P1129812328695937700
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072670 n + ⌊1 / (f1 (n + 1) - f1 n)⌋

end

end A356770.P1129812328695937700

/-! ## A356770.P4342992223937401092

`A317243(n+1)+∏{e}[n+1, #+1]`
-/

namespace A356770.P4342992223937401092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317243 (n + 1) + ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A356770.P4342992223937401092

/-! ## A356770.P10350139611606691586

`floor(1/Δ[sqrt(n)])+A038548(n+1)-1`
-/

namespace A356770.P10350139611606691586
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (f1 (n + 1) - f1 n)⌋ + (A038548 (n + 1) - 1)

end

end A356770.P10350139611606691586

/-! ## A356770.P2046836535766901952

`A055086(n)+ceil(∏{e}[n+1, #+1]/2)`
-/

namespace A356770.P2046836535766901952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 n + ⌈((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / 2⌉

end

end A356770.P2046836535766901952

/-! ## A356770.P16159934599823854800

`floor(sqrt(4*(n+1))+A000005(n+1)/2)-1`
-/

namespace A356770.P16159934599823854800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (4 * (n + 1) : ℝ) + ((A000005 (n + 1) : ℚ) / 2 : ℝ)⌋ - 1

end

end A356770.P16159934599823854800

/-! ## A356770.P9483055506518269264

`∏{e}[n+1, #+1]+A236627(n+1)+round(sqrt(n+1))-1`
-/

namespace A356770.P9483055506518269264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) + (A236627 (n + 1) + (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) - 1))

end

end A356770.P9483055506518269264

/-! ## A356770.P1405964464921837086

`∏{e}[n+1, #+1]+ceil(2*(sqrt(n+1)-1))-A211263(2*(n+1))`
-/

namespace A356770.P1405964464921837086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) + (⌈2 * (Real.sqrt (n + 1 : ℝ) - 1)⌉ - A211263 (2 * (n + 1)))

end

end A356770.P1405964464921837086

/-! ## A356770.P9301383151622723011

`A055086(n)+A038548(n+1)`
-/

namespace A356770.P9301383151622723011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 n + A038548 (n + 1)

end

end A356770.P9301383151622723011

/-! ## A356770.P2860292856987141752

`A317243(n+1)+A000005(n+1)`
-/

namespace A356770.P2860292856987141752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317243 (n + 1) + A000005 (n + 1)

end

end A356770.P2860292856987141752

/-!
# A356771: a(n) is the sum of the Fibonacci numbers in common in the Zeckendorf and dual Zeckendorf representations of n.

The programs for A356771, the canonical program `A356771.P9439761422347141107` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356771 has offset 0).

The definition of A356771 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 986 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356771.P9439761422347141107

`A022290(and(A003714(n), A003754(n+1)))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356771

/-- `A022290(and(A003714(n), A003754(n+1)))` -/
def P9439761422347141107.Spec : Prop :=
  ∀ n, P9439761422347141107.a n = A356771 n

theorem P9439761422347141107.correct : P9439761422347141107.Spec := by
  intro n
  simp only [A356771]

end A356771

/-!
# A356772: E.g.f. A(x) satisfies: A(x) = Sum_{n>=0} ( x^n + x*A(x) )^n / n!.

The programs for A356772, there is no canonical definition to state claims against.
-/

/-! ## A356772.P1409228743700204886

`A275531(a(n-1))+n` with `a(0)=1`
-/

namespace A356772.P1409228743700204886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A275531 (a (n - 1)).toNat + (n : ℤ)

end

end A356772.P1409228743700204886

/-!
# A356773: E.g.f. A(x) satisfies: A(x) = Sum_{n>=0} ( x^n + A(x) )^n * x^n / n!.

The programs for A356773, there is no canonical definition to state claims against.
-/

/-! ## A356773.P3510391663382919213

`A257529(a(n-1))` with `a(0)=1, a(1)=1, a(2)=5, a(3)=22`
-/

namespace A356773.P3510391663382919213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5, 22] fun n a =>
  A257529 (a (n - 1)).toNat

end

end A356773.P3510391663382919213

/-!
# A356780: Coefficients in the odd function A(x) such that: A(x) = A( x^2 + 2*x^2*A(x)^2 )^(1/2), with A(0)=0, A'(0)=1.

The programs for A356780, there is no canonical definition to state claims against.
-/

/-! ## A356780.P2191739709454443817

`A060384(A148866(n+1))`
-/

namespace A356780.P2191739709454443817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (A148866 (n + 1)).toNat

end

end A356780.P2191739709454443817

/-! ## A356780.P18188441150399677298

`A088462(A224708(n+1)+A007317(n+1))`
-/

namespace A356780.P18188441150399677298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088462 (A224708 (n + 1) + A007317 (n + 1)).toNat

end

end A356780.P18188441150399677298

/-! ## A356780.P10032132605289128762

`A279562(n)+A106801(A054361(n+1)+A001419(n+1))`
-/

namespace A356780.P10032132605289128762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279562 n + A106801 (A054361 (n + 1) + A001419 (n + 1)).toNat

end

end A356780.P10032132605289128762

/-!
# A356781: Expansion of g.f. A(x) satisfying A(x) = A( x^2 + 2*x^2*A(x) )^(1/2), with A(0)=0, A'(0)=1.

The programs for A356781, there is no canonical definition to state claims against.
-/

/-! ## A356781.P12303102297327809936

`A023193(A244886(n))`
-/

namespace A356781.P12303102297327809936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A244886 n).toNat

end

end A356781.P12303102297327809936

/-! ## A356781.P8242505365272266069

`(A330107(A298204(n+1))+1)/2`
-/

namespace A356781.P8242505365272266069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330107 (A298204 (n + 1)).toNat + 1 : ℚ) / 2

end

end A356781.P8242505365272266069

/-! ## A356781.P15758888784974994029

`A241953(A093607(n))`
-/

namespace A356781.P15758888784974994029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241953 (A093607 n).toNat

end

end A356781.P15758888784974994029

/-! ## A356781.P7285413279272154357

`A359415(A157133(n))`
-/

namespace A356781.P7285413279272154357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359415 (A157133 n).toNat

end

end A356781.P7285413279272154357

/-! ## A356781.P17151899120658830540

`A325400(A364589(n))`
-/

namespace A356781.P17151899120658830540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325400 (A364589 n).toNat

end

end A356781.P17151899120658830540

/-!
# A356782: Expansion of g.f. A(x) satisfies A(x) = x * Product_{n>=0} (1 + 2*A(x)^(2^n)).

The programs for A356782, there is no canonical definition to state claims against.
-/

/-! ## A356782.P2160315437137799304

`A276798(A150863(n+1))`
-/

namespace A356782.P2160315437137799304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276798 (A150863 (n + 1)).toNat

end

end A356782.P2160315437137799304

/-! ## A356782.P2680895633289240961

`A103221(A383092(∑[n+3]))`
-/

namespace A356782.P2680895633289240961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A383092 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A356782.P2680895633289240961

/-!
# A356783: Coefficients in the power series A(x) such that: 1 = Sum_{n=-oo..+oo} x^(2*n+1) * (1 - x^n)^(n+1) * A(x)^n.

The programs for A356783, there is no canonical definition to state claims against.
-/

/-! ## A356783.P14854354506490262410

`A024417(A371837(n))`
-/

namespace A356783.P14854354506490262410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A371837 n).toNat

end

end A356783.P14854354506490262410

/-! ## A356783.P1335746120273671076

`A100196(A189843(n+1))`
-/

namespace A356783.P1335746120273671076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A189843 (n + 1)).toNat

end

end A356783.P1335746120273671076

/-! ## A356783.P1121111845220971532

`A157271(A148195(n+1))`
-/

namespace A356783.P1121111845220971532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A148195 (n + 1)).toNat

end

end A356783.P1121111845220971532

/-!
# A356784: Inventory of positions as an irregular table; row 0 contains 0, subsequent rows contain the 0-based positions of 0's, followed by the position of 1's, of 2's, etc. in prior rows flattened.

The programs for A356784, there is no canonical definition to state claims against.
-/

/-! ## A356784.P12903818212614831963

`A357492(n)-A053644(n)`
-/

namespace A356784.P12903818212614831963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357492 n - A053644 n

end

end A356784.P12903818212614831963

/-! ## A356784.P7349487947489932498

`A357492(n)%A053644(A028310(n))`
-/

namespace A356784.P7349487947489932498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357492 n) (A053644 (A028310 n).toNat)

end

end A356784.P7349487947489932498

/-! ## A356784.P1728007561911845461

`xor(A053644(A357491(n)), A357492(n))`
-/

namespace A356784.P1728007561911845461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A053644 (A357491 n).toNat) (A357492 n)

end

end A356784.P1728007561911845461

/-! ## A356784.P1542091953720544525

`(A357492(n)+A053644(n))%A053644(n+1)`
-/

namespace A356784.P1542091953720544525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357492 n + A053644 n) (A053644 (n + 1))

end

end A356784.P1542091953720544525

/-! ## A356784.P16896965688138550461

`floor(A246591(2*A357492(n))/2)`
-/

namespace A356784.P16896965688138550461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A246591 (2 * A357492 n).toNat : ℚ) / 2⌋

end

end A356784.P16896965688138550461

/-! ## A356784.P10587812937982627973

`A357443(1+n)-1`
-/

namespace A356784.P10587812937982627973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357443 (1 + n) - 1

end

end A356784.P10587812937982627973

/-! ## A356784.P13244895254519976520

`A002837(A357443(n+1))`
-/

namespace A356784.P13244895254519976520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002837 (A357443 (n + 1)).toNat

end

end A356784.P13244895254519976520

/-! ## A356784.P710434097187608380

`A070198(n)%A357443(n+1)`
-/

namespace A356784.P710434097187608380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A357443 (n + 1))

end

end A356784.P710434097187608380

/-! ## A356784.P933373716763408155

`A030494(n+1)%A357443(n+1)`
-/

namespace A356784.P933373716763408155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A357443 (n + 1))

end

end A356784.P933373716763408155

/-! ## A356784.P4765987436531514210

`A072828(n+1)%A357443(n+1)`
-/

namespace A356784.P4765987436531514210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A357443 (n + 1))

end

end A356784.P4765987436531514210

/-!
# A356785: E.g.f. satisfies log(A(x)) = x * (exp(x*A(x)) - 1) * A(x).

The programs for A356785, there is no canonical definition to state claims against.
-/

/-! ## A356785.P1634382428759508892

`A097174(n+1)/(n+1)`
-/

namespace A356785.P1634382428759508892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097174 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A356785.P1634382428759508892

/-! ## A356785.P7245277185198193610

`A081596(A371271(n))`
-/

namespace A356785.P7245277185198193610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081596 (A371271 n).toNat

end

end A356785.P7245277185198193610

/-!
# A356786: E.g.f. satisfies A(x) = 1/(1 - x * A(x))^(x * A(x)^2).

The programs for A356786, there is no canonical definition to state claims against.
-/

/-! ## A356786.P6716191157938027404

`A004525(A356787(n)+A184949(n))`
-/

namespace A356786.P6716191157938027404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A356787 n + A184949 n).toNat

end

end A356786.P6716191157938027404

/-! ## A356786.P10210926133319094228

`A004526(A356787(n)+A184949(n))`
-/

namespace A356786.P10210926133319094228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A356787 n + A184949 n).toNat

end

end A356786.P10210926133319094228

/-!
# A356787: E.g.f. satisfies A(x) = 1/(1 - x * A(x))^(x * A(x)^3).

The programs for A356787, there is no canonical definition to state claims against.
-/

/-! ## A356787.P13510114645602656362

`A348553(A356789(n))-1`
-/

namespace A356787.P13510114645602656362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348553 (A356789 n).toNat - 1

end

end A356787.P13510114645602656362

/-! ## A356787.P14590541098646117113

`A005843(A356786(n))-A184949(n)`
-/

namespace A356787.P14590541098646117113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A356786 n).toNat - A184949 n

end

end A356787.P14590541098646117113

/-!
# A356788: E.g.f. satisfies log(A(x)) = x * (exp(x*A(x)) - 1) * A(x)^2.

The programs for A356788, there is no canonical definition to state claims against.
-/

/-! ## A356788.P69762415552703311

`A001281(A356789(n)+A356785(n))`
-/

namespace A356788.P69762415552703311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A356789 n + A356785 n).toNat

end

end A356788.P69762415552703311

/-! ## A356788.P16641575291156481134

`A004525(A356789(n)+A356785(n))`
-/

namespace A356788.P16641575291156481134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A356789 n + A356785 n).toNat

end

end A356788.P16641575291156481134

/-!
# A356789: E.g.f. satisfies log(A(x)) = x * (exp(x*A(x)) - 1) * A(x)^3.

The programs for A356789, there is no canonical definition to state claims against.
-/

/-! ## A356789.P3811807824716298525

`A002620(n)+A001065(A114303(n))`
-/

namespace A356789.P3811807824716298525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n + A001065 (A114303 n).toNat

end

end A356789.P3811807824716298525

/-! ## A356789.P8980094749742147517

`A179051(A322157(n))-A000045(n)`
-/

namespace A356789.P8980094749742147517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179051 (A322157 n).toNat - A000045 n

end

end A356789.P8980094749742147517

/-!
# A356791: Emirps p such that R(p) > p and R(p) mod p is prime, where R(p) is the reversal of p.

The programs for A356791, there is no canonical definition to state claims against.
-/

/-! ## A356791.P3512381556927148438

`A263241(A041793(n))`
-/

namespace A356791.P3512381556927148438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263241 (A041793 n).toNat

end

end A356791.P3512381556927148438

/-!
# A356792: Smallest number k with A355915(k) = n.

The programs for A356792, there is no canonical definition to state claims against.
-/

/-! ## A356792.P3847770471295013254

`A192628(A334198(n)+A059851(n))`
-/

namespace A356792.P3847770471295013254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192628 (A334198 n + A059851 n).toNat

end

end A356792.P3847770471295013254

/-!
# A356794: Odd numbers that have at least one prime factor congruent to 1 (mod 4) and at least one prime factor congruent to 3 (mod 4).

The programs for A356794, there is no canonical definition to state claims against.
-/

/-! ## A356794.P1585350432689704146

`∩[A137409(n+1), A309812(n+1)]`
-/

namespace A356794.P1585350432689704146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P1585350432689704146

/-! ## A356794.P15684107086468295379

`∩[A177733(n+1), A309812(n+1)]`
-/

namespace A356794.P15684107086468295379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P15684107086468295379

/-! ## A356794.P15084238446262014331

`∩[A187811(n+1), A309812(n+1)]`
-/

namespace A356794.P15084238446262014331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P15084238446262014331

/-! ## A356794.P15243521583057653757

`∩[A192450(n+1), A309812(n+1)]`
-/

namespace A356794.P15243521583057653757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P15243521583057653757

/-! ## A356794.P3643435402709080263

`∩[A137409(n+1), A329589(n+1)]`
-/

namespace A356794.P3643435402709080263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137409 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P3643435402709080263

/-! ## A356794.P4270349585314115074

`∩[A177733(n+1), A329589(n+1)]`
-/

namespace A356794.P4270349585314115074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177733 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P4270349585314115074

/-! ## A356794.P4269299029923232921

`∩[A187811(n+1), A329589(n+1)]`
-/

namespace A356794.P4269299029923232921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P4269299029923232921

/-! ## A356794.P12891329234413571547

`∩[A192450(n+1), A329589(n+1)]`
-/

namespace A356794.P12891329234413571547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356794.P12891329234413571547

/-!
# A356795: E.g.f. satisfies A(x) = 1/(1 - x)^(x * A(x)^2).

The programs for A356795, there is no canonical definition to state claims against.
-/

/-! ## A356795.P4790980775062989838

`A004525(A375689(n))`
-/

namespace A356795.P4790980775062989838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A375689 n).toNat

end

end A356795.P4790980775062989838

/-!
# A356796: E.g.f. satisfies A(x) = 1/(1 - x)^(x * A(x)^3).

The programs for A356796, there is no canonical definition to state claims against.
-/

/-! ## A356796.P12541190006086355503

`A380284(A000142(n))+A370993(n)`
-/

namespace A356796.P12541190006086355503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380284 (A000142 n).toNat + A370993 n

end

end A356796.P12541190006086355503

/-! ## A356796.P16919957906441609840

`A053489(n)-A356906(A298671(n))`
-/

namespace A356796.P16919957906441609840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053489 n - A356906 (A298671 n).toNat

end

end A356796.P16919957906441609840

/-!
# A356797: E.g.f. satisfies log(A(x)) = x * (exp(x) - 1) * A(x)^2.

The programs for A356797, there is no canonical definition to state claims against.
-/

/-! ## A356797.P16914483048064959859

`A026741(A375697(n))`
-/

namespace A356797.P16914483048064959859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A375697 n).toNat

end

end A356797.P16914483048064959859

/-!
# A356798: E.g.f. satisfies log(A(x)) = x * (exp(x) - 1) * A(x)^3.

The programs for A356798, there is no canonical definition to state claims against.
-/

/-! ## A356798.P17392399280518035886

`A338840(A356788(n)+A240021(3*n+2))`
-/

namespace A356798.P17392399280518035886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338840 (A356788 n + A240021 (3 * n + 2)).toNat

end

end A356798.P17392399280518035886

