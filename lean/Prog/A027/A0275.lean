import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C003
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A027500: Third diagonal of A027495.

The programs for A027500, there is no canonical definition to state claims against.
-/

/-! ## A027500.P17791633061740696309

`A027495(∑[n+3]+1)`
-/

namespace A027500.P17791633061740696309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027500.P17791633061740696309

/-!
# A027501: First diagonal of A027496.

The programs for A027501, there is no canonical definition to state claims against.
-/

/-! ## A027501.P17261711083487336078

`A027496(∑[n+1])`
-/

namespace A027501.P17261711083487336078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027501.P17261711083487336078

/-!
# A027502: Second diagonal of A027496.

The programs for A027502, there is no canonical definition to state claims against.
-/

/-! ## A027502.P14083019987261028208

`A027496(∑[n+2])`
-/

namespace A027502.P14083019987261028208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027502.P14083019987261028208

/-!
# A027503: Third diagonal of A027496.

The programs for A027503, there is no canonical definition to state claims against.
-/

/-! ## A027503.P8100317983377034458

`A027496(∑[n+3]+1)`
-/

namespace A027503.P8100317983377034458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027503.P8100317983377034458

/-!
# A027504: First diagonal of A027497.

The programs for A027504, there is no canonical definition to state claims against.
-/

/-! ## A027504.P14421418712044347160

`A027497(∑[n+1])`
-/

namespace A027504.P14421418712044347160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027504.P14421418712044347160

/-!
# A027505: Second diagonal of A027497.

The programs for A027505, there is no canonical definition to state claims against.
-/

/-! ## A027505.P16091948693174601062

`A027497(∑[n+2])`
-/

namespace A027505.P16091948693174601062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027505.P16091948693174601062

/-!
# A027506: Third diagonal of A027497.

The programs for A027506, there is no canonical definition to state claims against.
-/

/-! ## A027506.P13938922864434990279

`A027497(∑[n+3]+1)`
-/

namespace A027506.P13938922864434990279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027506.P13938922864434990279

/-!
# A027507: First column of A027495.

The programs for A027507, there is no canonical definition to state claims against.
-/

/-! ## A027507.P12382232269490397867

`A027495(∑[n]+1)`
-/

namespace A027507.P12382232269490397867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027507.P12382232269490397867

/-! ## A027507.P565436478609713885

`record[A010054(n)*A027495(n+1)]`
-/

namespace A027507.P565436478609713885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A027495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027507.P565436478609713885

/-! ## A027507.P5191201307845699719

`record[A027495(n+1)/A013609(n)]`
-/

namespace A027507.P5191201307845699719
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027495 (n + 1) : ℚ) / (A013609 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027507.P5191201307845699719

/-! ## A027507.P12737879247220087080

`record[gcd(A014473(n), A027495(n+1))]`
-/

namespace A027507.P12737879247220087080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014473 n) (A027495 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027507.P12737879247220087080

/-! ## A027507.P1274214789790461533

`record[A027495(n+1)/A008277(n+1)]`
-/

namespace A027507.P1274214789790461533
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027495 (n + 1) : ℚ) / (A008277 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027507.P1274214789790461533

/-!
# A027508: Second column of A027495.

The programs for A027508, there is no canonical definition to state claims against.
-/

/-! ## A027508.P3368387306053535451

`A027495(∑[n+1]+2)`
-/

namespace A027508.P3368387306053535451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027508.P3368387306053535451

/-! ## A027508.P5435073468817594426

`record[gcd(A027495(n+1), A263655(n))]`
-/

namespace A027508.P5435073468817594426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027495 (n + 1)) (A263655 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027508.P5435073468817594426

/-! ## A027508.P1931080184883114731

`record[A027495(A133263(∑{e}[n, #]))]`
-/

namespace A027508.P1931080184883114731
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (A133263 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027508.P1931080184883114731

/-! ## A027508.P17543207255405677564

`record[A027495(record[A194916(n+1)])]`
-/

namespace A027508.P17543207255405677564
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194916 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027508.P17543207255405677564

/-! ## A027508.P5964788108483157792

`record[gcd(A027495(n+2), A246118(n+1))]`
-/

namespace A027508.P5964788108483157792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027495 (n + 2)) (A246118 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027508.P5964788108483157792

/-!
# A027509: Third column of A027495.

The programs for A027509, there is no canonical definition to state claims against.
-/

/-! ## A027509.P14065355883360454712

`A027495(∑[n+2]+4)`
-/

namespace A027509.P14065355883360454712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027495 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027509.P14065355883360454712

/-!
# A027510: First column of A027496.

The programs for A027510, there is no canonical definition to state claims against.
-/

/-! ## A027510.P1280384917128854214

`A027496(∑[n]+1)`
-/

namespace A027510.P1280384917128854214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027510.P1280384917128854214

/-!
# A027511: Second column of A027496.

The programs for A027511, there is no canonical definition to state claims against.
-/

/-! ## A027511.P7765344942521218149

`A027496(A133263(n+1))`
-/

namespace A027511.P7765344942521218149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (A133263 (n + 1)).toNat

end

end A027511.P7765344942521218149

/-!
# A027512: Third column of A027496.

The programs for A027512, there is no canonical definition to state claims against.
-/

/-! ## A027512.P630694672533235442

`A027496(A167614(n+1))`
-/

namespace A027512.P630694672533235442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027496 (A167614 (n + 1)).toNat

end

end A027512.P630694672533235442

/-!
# A027513: First column of A027497.

The programs for A027513, there is no canonical definition to state claims against.
-/

/-! ## A027513.P8704370004721326578

`A027497(∑[n]+1)`
-/

namespace A027513.P8704370004721326578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027513.P8704370004721326578

/-! ## A027513.P8453972014687930130

`record[A027497(n+1)]`
-/

namespace A027513.P8453972014687930130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027513.P8453972014687930130

/-!
# A027514: Second column of A027497.

The programs for A027514, there is no canonical definition to state claims against.
-/

/-! ## A027514.P9993891196898229675

`A027497(A133263(n+1))`
-/

namespace A027514.P9993891196898229675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (A133263 (n + 1)).toNat

end

end A027514.P9993891196898229675

/-!
# A027515: Third column of A027497.

The programs for A027515, there is no canonical definition to state claims against.
-/

/-! ## A027515.P1022627776600702992

`A027497(A167614(n+1))`
-/

namespace A027515.P1022627776600702992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027497 (A167614 (n + 1)).toNat

end

end A027515.P1022627776600702992

/-!
# A027519: First diagonal of A027516.

The programs for A027519, there is no canonical definition to state claims against.
-/

/-! ## A027519.P5284421330834427826

`A027516(∑[n+1])`
-/

namespace A027519.P5284421330834427826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027519.P5284421330834427826

/-!
# A027520: Second diagonal of A027516.

The programs for A027520, there is no canonical definition to state claims against.
-/

/-! ## A027520.P10371296745319768142

`A027516(∑[n+2])`
-/

namespace A027520.P10371296745319768142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027520.P10371296745319768142

/-!
# A027521: Third diagonal of A027516.

The programs for A027521, there is no canonical definition to state claims against.
-/

/-! ## A027521.P6471671719708397409

`A027516(∑[n+3]+1)`
-/

namespace A027521.P6471671719708397409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027521.P6471671719708397409

/-!
# A027522: First diagonal of A027517.

The programs for A027522, there is no canonical definition to state claims against.
-/

/-! ## A027522.P7764696451154130473

`A027517(∑[n+1])`
-/

namespace A027522.P7764696451154130473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027522.P7764696451154130473

/-!
# A027523: Second diagonal of A027517.

The programs for A027523, there is no canonical definition to state claims against.
-/

/-! ## A027523.P16539187640325620999

`A027517(∑[n+2])`
-/

namespace A027523.P16539187640325620999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027523.P16539187640325620999

/-!
# A027524: Third diagonal of A027517.

The programs for A027524, there is no canonical definition to state claims against.
-/

/-! ## A027524.P17623011938526668575

`A027517(∑[n+3]+1)`
-/

namespace A027524.P17623011938526668575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027524.P17623011938526668575

/-!
# A027525: First diagonal of A027518.

The programs for A027525, there is no canonical definition to state claims against.
-/

/-! ## A027525.P226400542070256049

`A027518(∑[n+1])`
-/

namespace A027525.P226400542070256049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027525.P226400542070256049

/-!
# A027526: Second diagonal of A027518.

The programs for A027526, there is no canonical definition to state claims against.
-/

/-! ## A027526.P17524965356628899836

`A027518(∑[n+2])`
-/

namespace A027526.P17524965356628899836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027526.P17524965356628899836

/-!
# A027527: Third diagonal of A027518.

The programs for A027527, there is no canonical definition to state claims against.
-/

/-! ## A027527.P7053376457261592717

`A027518(∑[n+3]+1)`
-/

namespace A027527.P7053376457261592717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027527.P7053376457261592717

/-!
# A027528: First column of A027516.

The programs for A027528, there is no canonical definition to state claims against.
-/

/-! ## A027528.P18420878210138992608

`A027516(∑[n]+1)`
-/

namespace A027528.P18420878210138992608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027528.P18420878210138992608

/-!
# A027529: Second column of A027516.

The programs for A027529, there is no canonical definition to state claims against.
-/

/-! ## A027529.P9047392824397851623

`A027516(∑[1+n]+2)`
-/

namespace A027529.P9047392824397851623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027529.P9047392824397851623

/-!
# A027530: Third column of A027516.

The programs for A027530, there is no canonical definition to state claims against.
-/

/-! ## A027530.P16187552923608357326

`A027516(4+∑[n+2])`
-/

namespace A027530.P16187552923608357326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027516 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027530.P16187552923608357326

/-!
# A027531: First column of A027517.

The programs for A027531, there is no canonical definition to state claims against.
-/

/-! ## A027531.P17190206096397985245

`A027517(1+∑[n])`
-/

namespace A027531.P17190206096397985245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027531.P17190206096397985245

/-!
# A027532: Second column of A027517.

The programs for A027532, there is no canonical definition to state claims against.
-/

/-! ## A027532.P16861816843620467227

`A027517(∑[1+n]+2)`
-/

namespace A027532.P16861816843620467227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027532.P16861816843620467227

/-! ## A027532.P4822170446643094027

`record[gcd(A027517(n+1), A266291(n+1))]`
-/

namespace A027532.P4822170446643094027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027517 (n + 1)) (A266291 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027532.P4822170446643094027

/-!
# A027533: Third column of A027517.

The programs for A027533, there is no canonical definition to state claims against.
-/

/-! ## A027533.P16001358484058561178

`A027517(∑[n+2]+4)`
-/

namespace A027533.P16001358484058561178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027517 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027533.P16001358484058561178

/-!
# A027534: First column of A027518.

The programs for A027534, there is no canonical definition to state claims against.
-/

/-! ## A027534.P17131280901040581415

`A027518(∑[n]+1)`
-/

namespace A027534.P17131280901040581415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027534.P17131280901040581415

/-!
# A027535: Second column of A027518.

The programs for A027535, there is no canonical definition to state claims against.
-/

/-! ## A027535.P6522550868319869285

`A027518(∑[n+1]+2)`
-/

namespace A027535.P6522550868319869285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027535.P6522550868319869285

/-! ## A027535.P13069008731959801757

`record[A027518(record[A194916(n+1)])]`
-/

namespace A027535.P13069008731959801757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194916 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027535.P13069008731959801757

/-! ## A027535.P18269396511742361657

`record[gcd(A027518(n+1), A192174(n))]`
-/

namespace A027535.P18269396511742361657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027518 (n + 1)) (A192174 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027535.P18269396511742361657

/-! ## A027535.P2661566886422137537

`record[and(A027518(n+1), A291207(n))]`
-/

namespace A027535.P2661566886422137537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027518 (n + 1)) (A291207 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027535.P2661566886422137537

/-!
# A027536: Third column of A027518.

The programs for A027536, there is no canonical definition to state claims against.
-/

/-! ## A027536.P6831197095786586296

`A027518(∑[n+2]+4)`
-/

namespace A027536.P6831197095786586296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027518 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027536.P6831197095786586296

/-!
# A027537: Square of the lower triangular normalized Eulerian number matrix.

The programs for A027537, there is no canonical definition to state claims against.
-/

/-! ## A027537.P14165544602309546727

`A065716(9*A395457(n))`
-/

namespace A027537.P14165544602309546727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065716 (9 * A395457 n).toNat

end

end A027537.P14165544602309546727

/-! ## A027537.P7694292361170562229

`A192721(n+1)-A326167(A215017(n+1))`
-/

namespace A027537.P7694292361170562229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192721 (n + 1) - A326167 (A215017 (n + 1)).toNat

end

end A027537.P7694292361170562229

/-! ## A027537.P16162906357892101621

`A192721(n+1)-A103698(A260813(3*n+1))`
-/

namespace A027537.P16162906357892101621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192721 (n + 1) - A103698 (A260813 (3 * n + 1)).toNat

end

end A027537.P16162906357892101621

/-!
# A027540: Second diagonal of A027537.

The programs for A027540, the canonical program `A027540.P10682145177473818246` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027540 has offset 2).

The definition of A027540 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027540.P10682145177473818246

`(n+3)*(2^(n+2)-(n+2)-1)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027540

/-- `(n+3)*(2^(n+2)-(n+2)-1)` -/
def P10682145177473818246.Spec : Prop :=
  ∀ n, P10682145177473818246.a n = A027540 (n + 2)

theorem P10682145177473818246.correct : P10682145177473818246.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel]

end A027540

/-! ## A027540.P7000285208358563891

`ogf((3-5x)/(1-7x+19x^2-25x^3+16x^4-4x^5))`
-/

namespace A027540.P7000285208358563891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5] [1, -7, 19, -25, 16, -4] n

end

end A027540.P7000285208358563891

namespace A027540

/-- `ogf((3-5x)/(1-7x+19x^2-25x^3+16x^4-4x^5))` -/
def P7000285208358563891.Spec : Prop :=
  ∀ n, P7000285208358563891.a n = A027540 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P7000285208358563891.correct : P7000285208358563891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027540, Nat.add_sub_cancel, A027540.P7000285208358563891.a, A027540.P10682145177473818246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A027540

/-! ## A027540.P4786798072073104074

`∑[∑[∑[ogf((3-5x)/(1-4x+4x^2))]]]`
-/

namespace A027540.P4786798072073104074
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5] [1, -4, 4] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P4786798072073104074

namespace A027540

/-- `∑[∑[∑[ogf((3-5x)/(1-4x+4x^2))]]]` -/
def P4786798072073104074.Spec : Prop :=
  ∀ n, P4786798072073104074.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P18326862497174351552

`(n+3)*∑[∑[2*a(n-1)]]` with `a(0)=1`
-/

namespace A027540.P18326862497174351552
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027540.P18326862497174351552

namespace A027540

/-- `(n+3)*∑[∑[2*a(n-1)]]` -/
def P18326862497174351552.Spec : Prop :=
  ∀ n, (P18326862497174351552.a n : ℤ) = A027540 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P18326862497174351552.correct : P18326862497174351552.Spec := by
  sequence_tactic Tactics.keepers_merged [A027540] [A027540.P18326862497174351552.f2, A027540.P18326862497174351552.f1, A027540.P18326862497174351552.a, A027540.P10682145177473818246.a] []

end A027540

/-! ## A027540.P15478328056678925918

`row(∑[n+3]+3)*∑[∑[2^n]]`
-/

namespace A027540.P15478328056678925918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j + 3) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A027540.P15478328056678925918

namespace A027540

/-- `row(∑[n+3]+3)*∑[∑[2^n]]` -/
def P15478328056678925918.Spec : Prop :=
  ∀ n, (P15478328056678925918.a n : ℤ) = A027540 (n + 2)

end A027540

/-! ## A027540.P1933936133659002020

`∑[A066368(n+2)-1]`
-/

namespace A027540.P1933936133659002020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066368 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P1933936133659002020

namespace A027540

/-- `∑[A066368(n+2)-1]` -/
def P1933936133659002020.Spec : Prop :=
  ∀ n, P1933936133659002020.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P5153994449374842775

`∑[∑[∑[A045891(n+2)]]]`
-/

namespace A027540.P5153994449374842775
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045891 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P5153994449374842775

namespace A027540

/-- `∑[∑[∑[A045891(n+2)]]]` -/
def P5153994449374842775.Spec : Prop :=
  ∀ n, P5153994449374842775.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P1090263936070210080

`∑[∑[∑[A047860(n)+2]]]`
-/

namespace A027540.P1090263936070210080
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047860 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P1090263936070210080

namespace A027540

/-- `∑[∑[∑[A047860(n)+2]]]` -/
def P1090263936070210080.Spec : Prop :=
  ∀ n, P1090263936070210080.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P10589021681305019907

`A092442(n+2)-(n+2)`
-/

namespace A027540.P10589021681305019907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092442 (n + 2) - (n + 2 : ℤ)

end

end A027540.P10589021681305019907

namespace A027540

/-- `A092442(n+2)-(n+2)` -/
def P10589021681305019907.Spec : Prop :=
  ∀ n, P10589021681305019907.a n = A027540 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P10589021681305019907.correct : P10589021681305019907.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel, A027540.P10589021681305019907.a, A027540.P10682145177473818246.a, A092442, A092442.P8376013778019993799.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027540

/-! ## A027540.P16096994911900005879

`A342482(n+3)+3+n`
-/

namespace A027540.P16096994911900005879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342482 (n + 3) + 3 + (n : ℤ)

end

end A027540.P16096994911900005879

namespace A027540

/-- `A342482(n+3)+3+n` -/
def P16096994911900005879.Spec : Prop :=
  ∀ n, P16096994911900005879.a n = A027540 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P16096994911900005879.correct : P16096994911900005879.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel, A027540.P16096994911900005879.a, A027540.P10682145177473818246.a, A342482, A342482.P10935504798563873442.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027540

/-! ## A027540.P583000052434017260

`∑[∑[A047859(n+1)-1]]`
-/

namespace A027540.P583000052434017260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047859 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P583000052434017260

namespace A027540

/-- `∑[∑[A047859(n+1)-1]]` -/
def P583000052434017260.Spec : Prop :=
  ∀ n, P583000052434017260.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P10286696374651078745

`∑[∑[A196410(n+5)-2]]`
-/

namespace A027540.P10286696374651078745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196410 (n + 5) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P10286696374651078745

namespace A027540

/-- `∑[∑[A196410(n+5)-2]]` -/
def P10286696374651078745.Spec : Prop :=
  ∀ n, P10286696374651078745.a n = A027540 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10286696374651078745.correct : P10286696374651078745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027540] [A027540.P10286696374651078745.f2, A027540.P10286696374651078745.f1, A027540.P10286696374651078745.a, A027540.P10682145177473818246.a] [A196410, A196410.P1220960374601197139.a]

end A027540

/-! ## A027540.P7276706501272112373

`A213569(n+2)-(n+2)²`
-/

namespace A027540.P7276706501272112373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213569 (n + 2) - ((n + 2) ^ 2 : ℤ)

end

end A027540.P7276706501272112373

namespace A027540

/-- `A213569(n+2)-(n+2)²` -/
def P7276706501272112373.Spec : Prop :=
  ∀ n, P7276706501272112373.a n = A027540 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P7276706501272112373.correct : P7276706501272112373.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel, A027540.P7276706501272112373.a, A027540.P10682145177473818246.a, A213569, A213569.P17228227837292811730.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027540

/-! ## A027540.P202191397682161519

`A001787(n+3)-(n+3)²`
-/

namespace A027540.P202191397682161519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (n + 3) - ((n + 3) ^ 2 : ℤ)

end

end A027540.P202191397682161519

namespace A027540

/-- `A001787(n+3)-(n+3)²` -/
def P202191397682161519.Spec : Prop :=
  ∀ n, P202191397682161519.a n = A027540 (n + 2)

end A027540

/-! ## A027540.P6749866301348894064

`A139756(n+4)-(n+3)²`
-/

namespace A027540.P6749866301348894064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 4) - ((n + 3) ^ 2 : ℤ)

end

end A027540.P6749866301348894064

namespace A027540

/-- `A139756(n+4)-(n+3)²` -/
def P6749866301348894064.Spec : Prop :=
  ∀ n, P6749866301348894064.a n = A027540 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6749866301348894064.correct : P6749866301348894064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027540] [A027540.P6749866301348894064.a, A027540.P10682145177473818246.a] [A139756, A139756.P3003362342514748727.a]

end A027540

/-! ## A027540.P4877463995755630775

`∑[A053221(n+2)-(n+2)]`
-/

namespace A027540.P4877463995755630775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053221 (n + 2) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P4877463995755630775

namespace A027540

/-- `∑[A053221(n+2)-(n+2)]` -/
def P4877463995755630775.Spec : Prop :=
  ∀ n, P4877463995755630775.a n = A027540 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4877463995755630775.correct : P4877463995755630775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027540] [A027540.P4877463995755630775.f1, A027540.P4877463995755630775.a, A027540.P10682145177473818246.a] [A053221, A053221.P850033419058403302.a]

end A027540

/-! ## A027540.P13338278324594685998

`(n+3)*A000247(n+2)+3+n`
-/

namespace A027540.P13338278324594685998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A000247 (n + 2) + 3 + (n : ℤ)

end

end A027540.P13338278324594685998

namespace A027540

/-- `(n+3)*A000247(n+2)+3+n` -/
def P13338278324594685998.Spec : Prop :=
  ∀ n, P13338278324594685998.a n = A027540 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P13338278324594685998.correct : P13338278324594685998.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel, A027540.P13338278324594685998.a, A027540.P10682145177473818246.a, A000247, A000247.P12692172919708458481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027540

/-! ## A027540.P3637283607429153342

`A288958(n+1)+∑[A134067(n)]`
-/

namespace A027540.P3637283607429153342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134067 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288958 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027540.P3637283607429153342

namespace A027540

/-- `A288958(n+1)+∑[A134067(n)]` -/
def P3637283607429153342.Spec : Prop :=
  ∀ n, P3637283607429153342.a n = A027540 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3637283607429153342.correct : P3637283607429153342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027540] [A027540.P3637283607429153342.f1, A027540.P3637283607429153342.a, A027540.P10682145177473818246.a] [A134067, A134067.P7250719761547310803.a, A288958, A288958.P12449583964879956290.a]

end A027540

/-! ## A027540.P8949369112914374295

`A047520(n+1)+A036799(n+1)`
-/

namespace A027540.P8949369112914374295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047520 (n + 1) + A036799 (n + 1)

end

end A027540.P8949369112914374295

namespace A027540

/-- `A047520(n+1)+A036799(n+1)` -/
def P8949369112914374295.Spec : Prop :=
  ∀ n, P8949369112914374295.a n = A027540 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8949369112914374295.correct : P8949369112914374295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027540] [A027540.P8949369112914374295.a, A027540.P10682145177473818246.a] [A036799, A036799.P11890976520549442909.a, A047520, A047520.P11197245051998526120.a]

end A027540

/-! ## A027540.P1761695045331214070

`A058877(n+3)-A002378(n+2)`
-/

namespace A027540.P1761695045331214070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058877 (n + 3) - A002378 (n + 2)

end

end A027540.P1761695045331214070

namespace A027540

/-- `A058877(n+3)-A002378(n+2)` -/
def P1761695045331214070.Spec : Prop :=
  ∀ n, P1761695045331214070.a n = A027540 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1761695045331214070.correct : P1761695045331214070.Spec := by
  intro n
  simp only [A027540, Nat.add_sub_cancel, A027540.P1761695045331214070.a, A027540.P10682145177473818246.a, A002378, A002378.P6342434596694243671.a, A058877, A058877.P1227274421615768529.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027540

/-!
# A027541: Third diagonal of A027537.

The programs for A027541, there is no canonical definition to state claims against.
-/

/-! ## A027541.P15078117780251812517

`A027537(∑[n+3]+1)`
-/

namespace A027541.P15078117780251812517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027541.P15078117780251812517

/-!
# A027542: Second diagonal of A027538.

The programs for A027542, there is no canonical definition to state claims against.
-/

/-! ## A027542.P2692111088232900059

`(n*(n+5)+7)*∑[∑[2^n]]`
-/

namespace A027542.P2692111088232900059
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (n + 5) + 7) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027542.P2692111088232900059

/-! ## A027542.P16515721086926919670

`A027538(∑[n+2])`
-/

namespace A027542.P16515721086926919670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027542.P16515721086926919670

/-! ## A027542.P10576337088282742817

`record[ratio[1/A027538(n+2)]]`
-/

namespace A027542.P10576337088282742817
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A027538 (n + 2) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) / f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027542.P10576337088282742817

/-! ## A027542.P7052119003062445775

`record[A027538(abs(A201163(n)))]`
-/

namespace A027542.P7052119003062445775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027542.P7052119003062445775

/-! ## A027542.P9681287601844503612

`record[A027538(lt[A008292(n+1), n])]`
-/

namespace A027542.P9681287601844503612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008292 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027542.P9681287601844503612

/-!
# A027543: Third diagonal of A027538.

The programs for A027543, there is no canonical definition to state claims against.
-/

/-! ## A027543.P1169823735928272899

`A027538(∑[n+3]+1)`
-/

namespace A027543.P1169823735928272899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027543.P1169823735928272899

/-!
# A027544: Second diagonal of A027539.

The programs for A027544, there is no canonical definition to state claims against.
-/

/-! ## A027544.P4204877788612728884

`((n+2)²+1)*A027540(n+2)`
-/

namespace A027544.P4204877788612728884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 + 1 : ℤ) * A027540 (n + 2)

end

end A027544.P4204877788612728884

/-! ## A027544.P11112070498203281161

`∑[∑[1+2^n]-(n+1)]*A053698(n+2)`
-/

namespace A027544.P11112070498203281161
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A053698 (n + 2)

end

end A027544.P11112070498203281161

/-! ## A027544.P6871814226029605665

`A027539(∑[n+2])`
-/

namespace A027544.P6871814226029605665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027539 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027544.P6871814226029605665

/-!
# A027545: Third diagonal of A027539.

The programs for A027545, there is no canonical definition to state claims against.
-/

/-! ## A027545.P2629904960581190386

`A027539(∑[n+3]+1)`
-/

namespace A027545.P2629904960581190386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027539 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027545.P2629904960581190386

/-!
# A027546: First column of A027537.

The programs for A027546, there is no canonical definition to state claims against.
-/

/-! ## A027546.P14931751175400724716

`A027537(1+∑[n])`
-/

namespace A027546.P14931751175400724716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027546.P14931751175400724716

/-! ## A027546.P8531993092550173239

`record[A027537(n+1)/A155493(n)]`
-/

namespace A027546.P8531993092550173239
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027537 (n + 1) : ℚ) / (A155493 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027546.P8531993092550173239

/-! ## A027546.P14846536154690681001

`record[root(A027537(n+1), A132731(n))]`
-/

namespace A027546.P14846536154690681001
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A027537 (n + 1) : ℝ) ^ (1 / (A132731 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027546.P14846536154690681001

/-! ## A027546.P7035180048975126656

`record[gcd(A002262(n), A027537(n+1))]`
-/

namespace A027546.P7035180048975126656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A027537 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027546.P7035180048975126656

/-! ## A027546.P16633267373431528674

`record[A027537(n+1)*(-A085090(3*n+2))^col(n)]`
-/

namespace A027546.P16633267373431528674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (n + 1) * (-A085090 (3 * n + 2)) ^ SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027546.P16633267373431528674

/-!
# A027547: Second column of A027537.

The programs for A027547, there is no canonical definition to state claims against.
-/

/-! ## A027547.P15080849096510642077

`A027537(2+∑[n+1])`
-/

namespace A027547.P15080849096510642077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027547.P15080849096510642077

/-! ## A027547.P13202465821107003328

`record[ratio[A027537(A080036(n))]]`
-/

namespace A027547.P13202465821107003328
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027547.P13202465821107003328

/-! ## A027547.P11333571909108042046

`record[gcd(A027537(n+2), A084938(n))]`
-/

namespace A027547.P11333571909108042046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027537 (n + 2)) (A084938 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027547.P11333571909108042046

/-! ## A027547.P9771731987876540221

`record[gcd(1-A002262(n), A027537(n+1))]`
-/

namespace A027547.P9771731987876540221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A002262 n) (A027537 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027547.P9771731987876540221

/-! ## A027547.P14038531101204844135

`record[A027537(n+1)^A144473(n+1)]`
-/

namespace A027547.P14038531101204844135
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027537 (n + 1) : ℚ) ^ (A144473 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027547.P14038531101204844135

/-!
# A027548: Third column of A027537.

The programs for A027548, there is no canonical definition to state claims against.
-/

/-! ## A027548.P11954525832266421628

`A027537(∑[n+2]+4)`
-/

namespace A027548.P11954525832266421628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027537 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027548.P11954525832266421628

/-! ## A027548.P3814998622103621693

`record[gcd(2-A002262(n), A027537(n+1))]`
-/

namespace A027548.P3814998622103621693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 - A002262 n) (A027537 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027548.P3814998622103621693

/-!
# A027549: First column of A027538.

The programs for A027549, there is no canonical definition to state claims against.
-/

/-! ## A027549.P15206228721509812091

`A027538(∑[n]+1)`
-/

namespace A027549.P15206228721509812091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027549.P15206228721509812091

/-! ## A027549.P5843312612844739850

`record[A027538(n+1)*T(T(n-1,k+1), col(n))]` with `a(0)=1`
-/

namespace A027549.P5843312612844739850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A027538 (n + 1) * SequenceMachineLib.triAt f1 (SequenceMachineLib.triUpRight f1 n) (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027549.P5843312612844739850

/-! ## A027549.P2591386664104359488

`record[ratio[A027538(A028310(n))]]`
-/

namespace A027549.P2591386664104359488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (A028310 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027549.P2591386664104359488

/-! ## A027549.P754212900512432724

`record[A010054(n)*A027538(n+1)]`
-/

namespace A027549.P754212900512432724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A027538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027549.P754212900512432724

/-! ## A027549.P15803249833355535543

`record[A027538(n+1)/A027555(n)]`
-/

namespace A027549.P15803249833355535543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027538 (n + 1) : ℚ) / (A027555 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027549.P15803249833355535543

/-!
# A027550: Second column of A027538.

The programs for A027550, there is no canonical definition to state claims against.
-/

/-! ## A027550.P9328238539001989660

`A027538(∑[n+1]+2)`
-/

namespace A027550.P9328238539001989660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027550.P9328238539001989660

/-! ## A027550.P16301931804412155271

`record[gcd(A027538(n+2), A206294(n))]`
-/

namespace A027550.P16301931804412155271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027538 (n + 2)) (A206294 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027550.P16301931804412155271

/-!
# A027551: Third column of A027538.

The programs for A027551, there is no canonical definition to state claims against.
-/

/-! ## A027551.P6730583189912052763

`A027538(∑[n+2]+4)`
-/

namespace A027551.P6730583189912052763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027538 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027551.P6730583189912052763

/-!
# A027552: First column of A027539.

The programs for A027552, there is no canonical definition to state claims against.
-/

/-! ## A027552.P4547376653496191286

`A027539(∑[n]+1)`
-/

namespace A027552.P4547376653496191286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027539 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027552.P4547376653496191286

/-! ## A027552.P17189867569749754897

`record[A027539(n+1)/(1+(row(n)-1)*col(n))]`
-/

namespace A027552.P17189867569749754897
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027539 (n + 1) : ℚ) / (1 + ((SequenceMachineLib.triRow n : ℤ) - 1) * (SequenceMachineLib.triCol n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027552.P17189867569749754897

/-! ## A027552.P1054549418980960610

`record[A027539(n+1)/A027555(n)]`
-/

namespace A027552.P1054549418980960610
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027539 (n + 1) : ℚ) / (A027555 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027552.P1054549418980960610

/-! ## A027552.P8120174296346218869

`record[A027539(n+1)/A008292(n+1)]`
-/

namespace A027552.P8120174296346218869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027539 (n + 1) : ℚ) / (A008292 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027552.P8120174296346218869

/-!
# A027553: Second column of A027539.

The programs for A027553, there is no canonical definition to state claims against.
-/

/-! ## A027553.P14284086283229899670

`A027539(∑[n+1]+2)`
-/

namespace A027553.P14284086283229899670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027539 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A027553.P14284086283229899670

/-!
# A027554: Third column of A027539.

The programs for A027554, there is no canonical definition to state claims against.
-/

/-! ## A027554.P5438055451205370190

`A027539(∑[n+2]+4)`
-/

namespace A027554.P5438055451205370190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027539 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A027554.P5438055451205370190

/-!
# A027555: Triangle of binomial coefficients C(-n,k).

The programs for A027555, the canonical program `A027555.P8297131878136320084` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027555 has offset 0).

The definition of A027555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027555.P12451058542694546543

`A033999(4*row(n)-col(n))*A059481(n)`
-/

namespace A027555.P12451058542694546543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (4 * SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) * A059481 n

end

end A027555.P12451058542694546543

namespace A027555

/-- `A033999(4*row(n)-col(n))*A059481(n)` -/
def P12451058542694546543.Spec : Prop :=
  ∀ n, P12451058542694546543.a n = A027555 n

end A027555

/-! ## A027555.P7165313266594423262

`A033999(A002262(n))*A059481(n)`
-/

namespace A027555.P7165313266594423262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A059481 n

end

end A027555.P7165313266594423262

namespace A027555

/-- `A033999(A002262(n))*A059481(n)` -/
def P7165313266594423262.Spec : Prop :=
  ∀ n, P7165313266594423262.a n = A027555 n

end A027555

/-! ## A027555.P5881490887386091608

`A033999(A294317(n))*A059481(n)`
-/

namespace A027555.P5881490887386091608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A294317 n).toNat * A059481 n

end

end A027555.P5881490887386091608

namespace A027555

/-- `A033999(A294317(n))*A059481(n)` -/
def P5881490887386091608.Spec : Prop :=
  ∀ n, P5881490887386091608.a n = A027555 n

end A027555

/-! ## A027555.P15088051087682568518

`A033999(log2(A059268(n)))*A059481(n)`
-/

namespace A027555.P15088051087682568518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (SequenceMachineLib.roundAway (Real.logb 2 (A059268 n : ℝ))).toNat * A059481 n

end

end A027555.P15088051087682568518

namespace A027555

/-- `A033999(log2(A059268(n)))*A059481(n)` -/
def P15088051087682568518.Spec : Prop :=
  ∀ n, P15088051087682568518.a n = A027555 n

end A027555

/-! ## A027555.P15255526593780438000

`A059481(n)*A062157(A002260(n+1))`
-/

namespace A027555.P15255526593780438000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 n * A062157 (A002260 (n + 1)).toNat

end

end A027555.P15255526593780438000

namespace A027555

/-- `A059481(n)*A062157(A002260(n+1))` -/
def P15255526593780438000.Spec : Prop :=
  ∀ n, P15255526593780438000.a n = A027555 n

end A027555

/-! ## A027555.P8297131878136320084

`A033999(A002262(n))*A100100(A061579(n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A027555

/-- `A033999(A002262(n))*A100100(A061579(n))` -/
def P8297131878136320084.Spec : Prop :=
  ∀ n, P8297131878136320084.a n = A027555 n

theorem P8297131878136320084.correct : P8297131878136320084.Spec := by
  intro n
  simp only [A027555]

end A027555

/-! ## A027555.P11331444703857975146

`A063007(n)/A293600(n+1)`
-/

namespace A027555.P11331444703857975146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063007 n : ℚ) / (A293600 (n + 1) : ℚ)

end

end A027555.P11331444703857975146

namespace A027555

/-- `A063007(n)/A293600(n+1)` -/
def P11331444703857975146.Spec : Prop :=
  ∀ n, P11331444703857975146.a n = (A027555 n : ℚ)

end A027555

/-! ## A027555.P5394303995492243726

`A104684(A061579(n))/A293600(n+1)`
-/

namespace A027555.P5394303995492243726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104684 (A061579 n).toNat : ℚ) / (A293600 (n + 1) : ℚ)

end

end A027555.P5394303995492243726

namespace A027555

/-- `A104684(A061579(n))/A293600(n+1)` -/
def P5394303995492243726.Spec : Prop :=
  ∀ n, P5394303995492243726.a n = (A027555 n : ℚ)

end A027555

/-! ## A027555.P16111580038207781384

`A071919(C(row(n)+col(n)+1, 2)+col(n))*(-1)^col(n)`
-/

namespace A027555.P16111580038207781384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071919 (Nat.choose (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1) 2 + SequenceMachineLib.triCol n) * (-1) ^ SequenceMachineLib.triCol n

end

end A027555.P16111580038207781384

namespace A027555

/-- `A071919(C(row(n)+col(n)+1, 2)+col(n))*(-1)^col(n)` -/
def P16111580038207781384.Spec : Prop :=
  ∀ n, P16111580038207781384.a n = A027555 n

end A027555

/-! ## A027555.P15110363351216950575

`A110555(A245300(n))`
-/

namespace A027555.P15110363351216950575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110555 (A245300 n).toNat

end

end A027555.P15110363351216950575

namespace A027555

/-- `A110555(A245300(n))` -/
def P15110363351216950575.Spec : Prop :=
  ∀ n, P15110363351216950575.a n = A027555 n

end A027555

/-! ## A027555.P4000313773399936543

`A033999(A002262(n))*A071919(A245300(n))`
-/

namespace A027555.P4000313773399936543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A071919 (A245300 n).toNat

end

end A027555.P4000313773399936543

namespace A027555

/-- `A033999(A002262(n))*A071919(A245300(n))` -/
def P4000313773399936543.Spec : Prop :=
  ∀ n, P4000313773399936543.a n = A027555 n

end A027555

/-! ## A027555.P17349603559643777169

`A059481(n)*A154269(A059268(n))`
-/

namespace A027555.P17349603559643777169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 n * A154269 (A059268 n).toNat

end

end A027555.P17349603559643777169

namespace A027555

/-- `A059481(n)*A154269(A059268(n))` -/
def P17349603559643777169.Spec : Prop :=
  ∀ n, P17349603559643777169.a n = A027555 n

end A027555

/-!
# A027556: Number of unbalanced strings of length n.

The programs for A027556, the canonical program `A027556.P13941062591336109548` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027556 has offset 0).

The definition of A027556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027556.P3393437588726310154

`ogf(2x^3/(1-3x+6x^3-4x^4))`
-/

namespace A027556.P3393437588726310154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 2] [1, -3, 0, 6, -4] n

end

end A027556.P3393437588726310154

namespace A027556

/-- `ogf(2x^3/(1-3x+6x^3-4x^4))` -/
def P3393437588726310154.Spec : Prop :=
  ∀ n, P3393437588726310154.a n = A027556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3393437588726310154.correct : P3393437588726310154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027556] [A027556.P3393437588726310154.a, A027556.P13941062591336109548.a] [A027383, A027383.P10469167402787846246.a]

end A027556

/-! ## A027556.P13941062591336109548

`2^n-A027383(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027556

/-- `2^n-A027383(n)` -/
def P13941062591336109548.Spec : Prop :=
  ∀ n, P13941062591336109548.a n = A027556 n

theorem P13941062591336109548.correct : P13941062591336109548.Spec := by
  intro n
  simp only [A027556]

end A027556

/-! ## A027556.P6853646798992992462

`2^n-∑[2^floor(n/2)]`
-/

namespace A027556.P6853646798992992462
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027556.P6853646798992992462

namespace A027556

/-- `2^n-∑[2^floor(n/2)]` -/
def P6853646798992992462.Spec : Prop :=
  ∀ n, P6853646798992992462.a n = (A027556 n : ℚ)

end A027556

/-! ## A027556.P3427824978846425777

`2^n-∑[2*a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A027556.P3427824978846425777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A027556.P3427824978846425777

namespace A027556

/-- `2^n-∑[2*a(n-2)]` -/
def P3427824978846425777.Spec : Prop :=
  ∀ n, P3427824978846425777.a n = A027556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3427824978846425777.correct : P3427824978846425777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027556] [A027556.P3427824978846425777.f1, A027556.P3427824978846425777.a, A027556.P13941062591336109548.a] [A027383, A027383.P10469167402787846246.a]

end A027556

/-! ## A027556.P11638557772836995961

`2*Δ[A357284(n)]`
-/

namespace A027556.P11638557772836995961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A027556.P11638557772836995961

namespace A027556

/-- `2*Δ[A357284(n)]` -/
def P11638557772836995961.Spec : Prop :=
  ∀ n, P11638557772836995961.a n = A027556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11638557772836995961.correct : P11638557772836995961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027556] [A027556.P11638557772836995961.f1, A027556.P11638557772836995961.a, A027556.P13941062591336109548.a] [A027383, A027383.P10469167402787846246.a, A357284, A357284.P9369837845717331313.a]

end A027556

/-! ## A027556.P4959315962442551314

`∑[A233411(abs(1-n))]`
-/

namespace A027556.P4959315962442551314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233411 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027556.P4959315962442551314

namespace A027556

/-- `∑[A233411(abs(1-n))]` -/
def P4959315962442551314.Spec : Prop :=
  ∀ n, P4959315962442551314.a n = A027556 n

end A027556

/-! ## A027556.P8329238143017801623

`2*A274230(abs(1-n))`
-/

namespace A027556.P8329238143017801623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A274230 |1 - (n : ℤ)|.toNat

end

end A027556.P8329238143017801623

namespace A027556

/-- `2*A274230(abs(1-n))` -/
def P8329238143017801623.Spec : Prop :=
  ∀ n, P8329238143017801623.a n = A027556 n

end A027556

/-! ## A027556.P5188982737953292329

`∑[A011782(n)-2^floor(n/2)]`
-/

namespace A027556.P5188982737953292329
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 n : ℚ) - (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027556.P5188982737953292329

namespace A027556

/-- `∑[A011782(n)-2^floor(n/2)]` -/
def P5188982737953292329.Spec : Prop :=
  ∀ n, P5188982737953292329.a n = (A027556 n : ℚ)

end A027556

/-! ## A027556.P12818773699086295182

`∑[A032085(n+1)%ceil(2^(n-1))]`
-/

namespace A027556.P12818773699086295182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032085 (n + 1)) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027556.P12818773699086295182

namespace A027556

/-- `∑[A032085(n+1)%ceil(2^(n-1))]` -/
def P12818773699086295182.Spec : Prop :=
  ∀ n, P12818773699086295182.a n = A027556 n

end A027556

/-! ## A027556.P14322459267650343563

`xor(A000225(n), A354788(n))`
-/

namespace A027556.P14322459267650343563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A354788 n)

end

end A027556.P14322459267650343563

namespace A027556

/-- `xor(A000225(n), A354788(n))` -/
def P14322459267650343563.Spec : Prop :=
  ∀ n, P14322459267650343563.a n = A027556 n

end A027556

/-! ## A027556.P15878112309271134004

`xor(∑[A131572(n)], A000225(n))`
-/

namespace A027556.P15878112309271134004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131572 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A000225 n)

end

end A027556.P15878112309271134004

namespace A027556

/-- `xor(∑[A131572(n)], A000225(n))` -/
def P15878112309271134004.Spec : Prop :=
  ∀ n, P15878112309271134004.a n = A027556 n

end A027556

/-! ## A027556.P1501888603900949062

`∑[∑[2*A007179(A289207(n))]]`
-/

namespace A027556.P1501888603900949062
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007179 (A289207 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027556.P1501888603900949062

namespace A027556

/-- `∑[∑[2*A007179(A289207(n))]]` -/
def P1501888603900949062.Spec : Prop :=
  ∀ n, P1501888603900949062.a n = A027556 n

end A027556

/-! ## A027556.P15186403456583384315

`Δ[A357283(n)]`
-/

namespace A027556.P15186403456583384315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027556.P15186403456583384315

namespace A027556

/-- `Δ[A357283(n)]` -/
def P15186403456583384315.Spec : Prop :=
  ∀ n, P15186403456583384315.a n = A027556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15186403456583384315.correct : P15186403456583384315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027556] [A027556.P15186403456583384315.f1, A027556.P15186403456583384315.a, A027556.P13941062591336109548.a] [A027383, A027383.P10469167402787846246.a, A357283, A357283.P12959766481639502027.a]

end A027556

/-! ## A027556.P17158227065078941398

`A208900(n+1)%A052957(n)`
-/

namespace A027556.P17158227065078941398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A208900 (n + 1)) (A052957 n)

end

end A027556.P17158227065078941398

namespace A027556

/-- `A208900(n+1)%A052957(n)` -/
def P17158227065078941398.Spec : Prop :=
  ∀ n, P17158227065078941398.a n = A027556 n

end A027556

/-! ## A027556.P15231091072113567720

`Δ[Δ[A401293(n)]]`
-/

namespace A027556.P15231091072113567720
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401293 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027556.P15231091072113567720

namespace A027556

/-- `Δ[Δ[A401293(n)]]` -/
def P15231091072113567720.Spec : Prop :=
  ∀ n, P15231091072113567720.a n = A027556 n

end A027556

/-! ## A027556.P747573142855349405

`A107659(n)%A033484(n)`
-/

namespace A027556.P747573142855349405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107659 n) (A033484 n)

end

end A027556.P747573142855349405

namespace A027556

/-- `A107659(n)%A033484(n)` -/
def P747573142855349405.Spec : Prop :=
  ∀ n, P747573142855349405.a n = A027556 n

end A027556

/-! ## A027556.P1486947281860259495

`A395108(n)%A126646(n)`
-/

namespace A027556.P1486947281860259495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A395108 n) (A126646 n)

end

end A027556.P1486947281860259495

namespace A027556

/-- `A395108(n)%A126646(n)` -/
def P1486947281860259495.Spec : Prop :=
  ∀ n, P1486947281860259495.a n = A027556 n

end A027556

/-! ## A027556.P3903903136368639722

`(∑[A208901(n+1)]-A208901(n+1))/2`
-/

namespace A027556.P3903903136368639722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208901 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A208901 (n + 1) : ℤ) : ℚ) / 2

end

end A027556.P3903903136368639722

namespace A027556

/-- `(∑[A208901(n+1)]-A208901(n+1))/2` -/
def P3903903136368639722.Spec : Prop :=
  ∀ n, P3903903136368639722.a n = (A027556 n : ℚ)

end A027556

/-! ## A027556.P10769143304332094910

`A087291(n)%A032085(n+1)`
-/

namespace A027556.P10769143304332094910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087291 n) (A032085 (n + 1))

end

end A027556.P10769143304332094910

namespace A027556

/-- `A087291(n)%A032085(n+1)` -/
def P10769143304332094910.Spec : Prop :=
  ∀ n, P10769143304332094910.a n = A027556 n

end A027556

/-!
# A027557: Number of 3-balanced strings of length n: let d(S)= #(1)'s in S - #(0)'s, then S is k-balanced if every substring T has -k<=d(T)<=k; here k=3.

The programs for A027557, the canonical program `A027557.P14274752979935920469` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027557 has offset 0).

The definition of A027557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027557.P398074575757042377

`2*A000045(n+3)-2^floor((n+2)/2)-2^floor((n+1)/2)`
-/

namespace A027557.P398074575757042377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000045 (n + 3) : ℚ) - (2 : ℚ) ^ (⌊(n + 2 : ℚ) / 2⌋ : ℤ) - (2 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ)

end

end A027557.P398074575757042377

namespace A027557

/-- `2*A000045(n+3)-2^floor((n+2)/2)-2^floor((n+1)/2)` -/
def P398074575757042377.Spec : Prop :=
  ∀ n, P398074575757042377.a n = (A027557 n : ℚ)

end A027557

/-! ## A027557.P14274752979935920469

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027557

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P14274752979935920469.Spec : Prop :=
  ∀ n, P14274752979935920469.a n = A027557 n

theorem P14274752979935920469.correct : P14274752979935920469.Spec := by
  intro n
  simp only [A027557]

end A027557

/-! ## A027557.P5114003317409395161

`ogf((1+x-x^2)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A027557.P5114003317409395161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -1, -3, 2, 2] n

end

end A027557.P5114003317409395161

namespace A027557

/-- `ogf((1+x-x^2)/(1-x-3x^2+2x^3+2x^4))` -/
def P5114003317409395161.Spec : Prop :=
  ∀ n, P5114003317409395161.a n = A027557 n

/-- Found by the tactic `generating_function`. -/
theorem P5114003317409395161.correct : P5114003317409395161.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027557, Nat.add_sub_cancel, A027557.P5114003317409395161.a, A027557.P14274752979935920469.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027557

/-! ## A027557.P9388576389374083258

`2*(a(n-2)+round(ϕ^n/sqrt(5)))` with `a(0)=1, a(1)=2`
-/

namespace A027557.P9388576389374083258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (a (n - 2) + SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)))

end

end A027557.P9388576389374083258

namespace A027557

/-- `2*(a(n-2)+round(ϕ^n/sqrt(5)))` -/
def P9388576389374083258.Spec : Prop :=
  ∀ n, P9388576389374083258.a n = A027557 n

end A027557

/-! ## A027557.P13162991044011846722

`2*(Δ[Δ[a(n-2)+a(n-1)]]+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A027557.P13162991044011846722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  f2 (n - 2) + f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (f1 (n + 1) - f1 n + a (n - 2))

end

end A027557.P13162991044011846722

namespace A027557

/-- `2*(Δ[Δ[a(n-2)+a(n-1)]]+a(n-2))` -/
def P13162991044011846722.Spec : Prop :=
  ∀ n, P13162991044011846722.a n = A027557 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13162991044011846722.correct : P13162991044011846722.Spec := by
  sequence_tactic Tactics.keepers_merged [A027557] [A027557.P13162991044011846722.f2, A027557.P13162991044011846722.f1, A027557.P13162991044011846722.a, A027557.P14274752979935920469.a] []

end A027557

/-! ## A027557.P14464558296987330454

`2*(A000045(n)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A027557.P14464558296987330454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (A000045 n + a (n - 2))

end

end A027557.P14464558296987330454

namespace A027557

/-- `2*(A000045(n)+a(n-2))` -/
def P14464558296987330454.Spec : Prop :=
  ∀ n, P14464558296987330454.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14464558296987330454.correct : P14464558296987330454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P14464558296987330454.a, A027557.P14274752979935920469.a] [A000045, A000045.P11838749114346432762.a]

end A027557

/-! ## A027557.P4337811159076926259

`A295733(n)+A295717(n)`
-/

namespace A027557.P4337811159076926259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 n + A295717 n

end

end A027557.P4337811159076926259

namespace A027557

/-- `A295733(n)+A295717(n)` -/
def P4337811159076926259.Spec : Prop :=
  ∀ n, P4337811159076926259.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4337811159076926259.correct : P4337811159076926259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P4337811159076926259.a, A027557.P14274752979935920469.a] [A295717, A295717.P13414992717580965932.a, A295733, A295733.P3338413264248857186.a]

end A027557

/-! ## A027557.P13356210002881650148

`A154691(n)-A354788(n)`
-/

namespace A027557.P13356210002881650148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154691 n - A354788 n

end

end A027557.P13356210002881650148

namespace A027557

/-- `A154691(n)-A354788(n)` -/
def P13356210002881650148.Spec : Prop :=
  ∀ n, P13356210002881650148.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13356210002881650148.correct : P13356210002881650148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P13356210002881650148.a, A027557.P14274752979935920469.a] [A154691, A154691.P6142259610213504236.a, A354788, A354788.P1745640906997143074.a]

end A027557

/-! ## A027557.P17942367365198100639

`∑[A028892(n)+A000032(n)]`
-/

namespace A027557.P17942367365198100639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 n + A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027557.P17942367365198100639

namespace A027557

/-- `∑[A028892(n)+A000032(n)]` -/
def P17942367365198100639.Spec : Prop :=
  ∀ n, P17942367365198100639.a n = A027557 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17942367365198100639.correct : P17942367365198100639.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027557] [A027557.P17942367365198100639.f1, A027557.P17942367365198100639.a, A027557.P14274752979935920469.a] [A000032, A000032.P8352177345629330861.a, A028892, A028892.P5173531447932648388.a]

end A027557

/-! ## A027557.P11088699051476531424

`A295728(n+1)+A000032(n)`
-/

namespace A027557.P11088699051476531424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + A000032 n

end

end A027557.P11088699051476531424

namespace A027557

/-- `A295728(n+1)+A000032(n)` -/
def P11088699051476531424.Spec : Prop :=
  ∀ n, P11088699051476531424.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11088699051476531424.correct : P11088699051476531424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P11088699051476531424.a, A027557.P14274752979935920469.a] [A000032, A000032.P8352177345629330861.a, A295728, A295728.P2238248468902708364.a]

end A027557

/-! ## A027557.P5592002116685004756

`A295735(n)+A000032(n+1)`
-/

namespace A027557.P5592002116685004756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A000032 (n + 1)

end

end A027557.P5592002116685004756

namespace A027557

/-- `A295735(n)+A000032(n+1)` -/
def P5592002116685004756.Spec : Prop :=
  ∀ n, P5592002116685004756.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5592002116685004756.correct : P5592002116685004756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P5592002116685004756.a, A027557.P14274752979935920469.a] [A000032, A000032.P8352177345629330861.a, A295735, A295735.P14099339525112978363.a]

end A027557

/-! ## A027557.P10948107361590215782

`A295735(n)+A000204(n+1)`
-/

namespace A027557.P10948107361590215782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A000204 (n + 1)

end

end A027557.P10948107361590215782

namespace A027557

/-- `A295735(n)+A000204(n+1)` -/
def P10948107361590215782.Spec : Prop :=
  ∀ n, P10948107361590215782.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10948107361590215782.correct : P10948107361590215782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P10948107361590215782.a, A027557.P14274752979935920469.a] [A000204, A000204.P16665566879852712575.a, A295735, A295735.P14099339525112978363.a]

end A027557

/-! ## A027557.P12475689584044087276

`A295857(n)+A097896(n+1)`
-/

namespace A027557.P12475689584044087276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n + A097896 (n + 1)

end

end A027557.P12475689584044087276

namespace A027557

/-- `A295857(n)+A097896(n+1)` -/
def P12475689584044087276.Spec : Prop :=
  ∀ n, P12475689584044087276.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12475689584044087276.correct : P12475689584044087276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P12475689584044087276.a, A027557.P14274752979935920469.a] [A097896, A097896.P18212603294401441639.a, A295857, A295857.P1054551064563261168.a]

end A027557

/-! ## A027557.P6126717252149569929

`A391682(n+1)+A005672(n)`
-/

namespace A027557.P6126717252149569929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391682 (n + 1) + A005672 n

end

end A027557.P6126717252149569929

namespace A027557

/-- `A391682(n+1)+A005672(n)` -/
def P6126717252149569929.Spec : Prop :=
  ∀ n, P6126717252149569929.a n = A027557 n

end A027557

/-! ## A027557.P8022711186730923226

`A295731(n)+A295619(n+1)`
-/

namespace A027557.P8022711186730923226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A295619 (n + 1)

end

end A027557.P8022711186730923226

namespace A027557

/-- `A295731(n)+A295619(n+1)` -/
def P8022711186730923226.Spec : Prop :=
  ∀ n, P8022711186730923226.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8022711186730923226.correct : P8022711186730923226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P8022711186730923226.a, A027557.P14274752979935920469.a] [A295619, A295619.P12942670421641341551.a, A295731, A295731.P5536216358514769439.a]

end A027557

/-! ## A027557.P9084304182841997017

`A079284(n)+A005672(n+2)`
-/

namespace A027557.P9084304182841997017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n + A005672 (n + 2)

end

end A027557.P9084304182841997017

namespace A027557

/-- `A079284(n)+A005672(n+2)` -/
def P9084304182841997017.Spec : Prop :=
  ∀ n, P9084304182841997017.a n = A027557 n

end A027557

/-! ## A027557.P10391869652268320172

`A019274(n+3)-∑[A016116(n)]`
-/

namespace A027557.P10391869652268320172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 3) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027557.P10391869652268320172

namespace A027557

/-- `A019274(n+3)-∑[A016116(n)]` -/
def P10391869652268320172.Spec : Prop :=
  ∀ n, P10391869652268320172.a n = A027557 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10391869652268320172.correct : P10391869652268320172.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027557] [A027557.P10391869652268320172.f1, A027557.P10391869652268320172.a, A027557.P14274752979935920469.a] [A016116, A016116.P661627231399665482.a, A019274, A019274.P14139806031149399444.a]

end A027557

/-! ## A027557.P2259780304057596411

`∑[A295719(n)-2*A295723(n)]`
-/

namespace A027557.P2259780304057596411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n - 2 * A295723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027557.P2259780304057596411

namespace A027557

/-- `∑[A295719(n)-2*A295723(n)]` -/
def P2259780304057596411.Spec : Prop :=
  ∀ n, P2259780304057596411.a n = A027557 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2259780304057596411.correct : P2259780304057596411.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027557] [A027557.P2259780304057596411.f1, A027557.P2259780304057596411.a, A027557.P14274752979935920469.a] [A295719, A295719.P13434384281620773853.a, A295723, A295723.P13283734477630448909.a]

end A027557

/-! ## A027557.P3142412350712647002

`A295724(n+1)+A000045(n+1)`
-/

namespace A027557.P3142412350712647002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) + A000045 (n + 1)

end

end A027557.P3142412350712647002

namespace A027557

/-- `A295724(n+1)+A000045(n+1)` -/
def P3142412350712647002.Spec : Prop :=
  ∀ n, P3142412350712647002.a n = A027557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3142412350712647002.correct : P3142412350712647002.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027557] [A027557.P3142412350712647002.a, A027557.P14274752979935920469.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a]

end A027557

/-! ## A027557.P15634032919500681817

`A295723(n+1)+A005672(n+1)`
-/

namespace A027557.P15634032919500681817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 (n + 1) + A005672 (n + 1)

end

end A027557.P15634032919500681817

namespace A027557

/-- `A295723(n+1)+A005672(n+1)` -/
def P15634032919500681817.Spec : Prop :=
  ∀ n, P15634032919500681817.a n = A027557 n

end A027557

/-!
# A027558: Number of 3-unbalanced strings of length n (= 2^n - A027557(n)).

The programs for A027558, the canonical program `A027558.P14500334055684397754` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027558 has offset 0).

The definition of A027558 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005674, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A027558.P14500334055684397754

`2*A005674(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A027558

/-- `2*A005674(n)` -/
def P14500334055684397754.Spec : Prop :=
  ∀ n, P14500334055684397754.a n = A027558 n

theorem P14500334055684397754.correct : P14500334055684397754.Spec := by
  intro n
  simp only [A027558]

end A027558

/-! ## A027558.P9791364463628310883

`ogf(2x^4/(1-3x-x^2+8x^3-2x^4-4x^5))`
-/

namespace A027558.P9791364463628310883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 2] [1, -3, -1, 8, -2, -4] n

end

end A027558.P9791364463628310883

namespace A027558

/-- `ogf(2x^4/(1-3x-x^2+8x^3-2x^4-4x^5))` -/
def P9791364463628310883.Spec : Prop :=
  ∀ n, P9791364463628310883.a n = A027558 n

end A027558

/-! ## A027558.P5703602840279260603

`2^n-A027557(n)`
-/

namespace A027558.P5703602840279260603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A027557 n

end

end A027558.P5703602840279260603

namespace A027558

/-- `2^n-A027557(n)` -/
def P5703602840279260603.Spec : Prop :=
  ∀ n, P5703602840279260603.a n = A027558 n

end A027558

/-! ## A027558.P14851770424946368510

`and(-A027557(n), A000225(n))`
-/

namespace A027558.P14851770424946368510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A027557 n) (A000225 n)

end

end A027558.P14851770424946368510

namespace A027558

/-- `and(-A027557(n), A000225(n))` -/
def P14851770424946368510.Spec : Prop :=
  ∀ n, P14851770424946368510.a n = A027558 n

end A027558

/-! ## A027558.P12540553116790028646

`A005674(n+1)-A005672(n)`
-/

namespace A027558.P12540553116790028646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005674 (n + 1) - A005672 n

end

end A027558.P12540553116790028646

namespace A027558

/-- `A005674(n+1)-A005672(n)` -/
def P12540553116790028646.Spec : Prop :=
  ∀ n, P12540553116790028646.a n = A027558 n

end A027558

/-! ## A027558.P12566655029167638478

`A000051(n)-(A027557(n)+1)`
-/

namespace A027558.P12566655029167638478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A027557 n + 1)

end

end A027558.P12566655029167638478

namespace A027558

/-- `A000051(n)-(A027557(n)+1)` -/
def P12566655029167638478.Spec : Prop :=
  ∀ n, P12566655029167638478.a n = A027558 n

end A027558

/-! ## A027558.P14778108534923199076

`A097895(n+1)-A295857(n)`
-/

namespace A027558.P14778108534923199076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097895 (n + 1) - A295857 n

end

end A027558.P14778108534923199076

namespace A027558

/-- `A097895(n+1)-A295857(n)` -/
def P14778108534923199076.Spec : Prop :=
  ∀ n, P14778108534923199076.a n = A027558 n

end A027558

/-! ## A027558.P5441645806036283191

`2*(A007179(n)-Δ[A295731(n)])`
-/

namespace A027558.P5441645806036283191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007179 n - (f1 (n + 1) - f1 n))

end

end A027558.P5441645806036283191

namespace A027558

/-- `2*(A007179(n)-Δ[A295731(n)])` -/
def P5441645806036283191.Spec : Prop :=
  ∀ n, P5441645806036283191.a n = A027558 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5441645806036283191.correct : P5441645806036283191.Spec := by
  sequence_tactic Tactics.offset_window_closers [A027558] [A027558.P5441645806036283191.f1, A027558.P5441645806036283191.a, A027558.P14500334055684397754.a] []

end A027558

/-! ## A027558.P16672713958187918525

`A005674(n)+A005674(A005843(n)/2)`
-/

namespace A027558.P16672713958187918525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005674 n + A005674 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat

end

end A027558.P16672713958187918525

namespace A027558

/-- `A005674(n)+A005674(A005843(n)/2)` -/
def P16672713958187918525.Spec : Prop :=
  ∀ n, P16672713958187918525.a n = A027558 n

end A027558

/-! ## A027558.P2185627223258629435

`A005674(n)+A005674(A005843(n)-n)`
-/

namespace A027558.P2185627223258629435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005674 n + A005674 (A005843 n - (n : ℤ)).toNat

end

end A027558.P2185627223258629435

namespace A027558

/-- `A005674(n)+A005674(A005843(n)-n)` -/
def P2185627223258629435.Spec : Prop :=
  ∀ n, P2185627223258629435.a n = A027558 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2185627223258629435.correct : P2185627223258629435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027558] [A027558.P2185627223258629435.a, A027558.P14500334055684397754.a] [A005674, A005674.P5964039898556817370.f1, A005674.P5964039898556817370.a, A005843, A005843.P3167286115683555970.a, A007179, A007179.P11733267821933838676.a, A295731, A295731.P5536216358514769439.a]

end A027558

/-! ## A027558.P11420363670002672072

`2*(∑[A027934(n)]-A135094(n))`
-/

namespace A027558.P11420363670002672072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A135094 n)

end

end A027558.P11420363670002672072

namespace A027558

/-- `2*(∑[A027934(n)]-A135094(n))` -/
def P11420363670002672072.Spec : Prop :=
  ∀ n, P11420363670002672072.a n = A027558 n

end A027558

/-! ## A027558.P1961715181904391937

`A316528(n)-A107659(n)`
-/

namespace A027558.P1961715181904391937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316528 n - A107659 n

end

end A027558.P1961715181904391937

namespace A027558

/-- `A316528(n)-A107659(n)` -/
def P1961715181904391937.Spec : Prop :=
  ∀ n, P1961715181904391937.a n = A027558 n

end A027558

/-!
# A027559: Number of 4-balanced strings of length n: let d(S)= #(1)'s in S - #(0)'s, then S is k-balanced if every substring T has -k<=d(T)<=k; here k=4.

The programs for A027559, the canonical program `A027559.P16923029583332115534` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027559 has offset 0).

The definition of A027559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027559.P10272155378342547855

`ogf((1+x-2x^2-x^3+x^4)/(1-x-4x^2+3x^3+3x^4))`
-/

namespace A027559.P10272155378342547855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -2, -1, 1] [1, -1, -4, 3, 3] n

end

end A027559.P10272155378342547855

namespace A027559

/-- `ogf((1+x-2x^2-x^3+x^4)/(1-x-4x^2+3x^3+3x^4))` -/
def P10272155378342547855.Spec : Prop :=
  ∀ n, P10272155378342547855.a n = A027559 n

/-- Found by the tactic `generating_function`. -/
theorem P10272155378342547855.correct : P10272155378342547855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027559, Nat.add_sub_cancel, A027559.P10272155378342547855.a, A027559.P16923029583332115534.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027559

/-! ## A027559.P16923029583332115534

`a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=16`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027559

/-- `a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)` -/
def P16923029583332115534.Spec : Prop :=
  ∀ n, P16923029583332115534.a n = A027559 n

theorem P16923029583332115534.correct : P16923029583332115534.Spec := by
  intro n
  simp only [A027559]

end A027559

/-! ## A027559.P14941898132234528758

`2^n-A027561(n)`
-/

namespace A027559.P14941898132234528758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A027561 n

end

end A027559.P14941898132234528758

namespace A027559

/-- `2^n-A027561(n)` -/
def P14941898132234528758.Spec : Prop :=
  ∀ n, P14941898132234528758.a n = A027559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14941898132234528758.correct : P14941898132234528758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027559] [A027559.P14941898132234528758.a, A027559.P16923029583332115534.a] [A027561, A027561.P5071392123483650609.a]

end A027559

/-! ## A027559.P2131569092980200148

`A000051(n)-(A027561(n)+1)`
-/

namespace A027559.P2131569092980200148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A027561 n + 1)

end

end A027559.P2131569092980200148

namespace A027559

/-- `A000051(n)-(A027561(n)+1)` -/
def P2131569092980200148.Spec : Prop :=
  ∀ n, P2131569092980200148.a n = A027559 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2131569092980200148.correct : P2131569092980200148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027559] [A027559.P2131569092980200148.a, A027559.P16923029583332115534.a] [A000051, A000051.P14067217022188782580.a, A027561, A027561.P5071392123483650609.a]

end A027559

/-! ## A027559.P5720711694864275895

`A027557(n)+A027558(n)-A027561(n)`
-/

namespace A027559.P5720711694864275895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n + (A027558 n - A027561 n)

end

end A027559.P5720711694864275895

namespace A027559

/-- `A027557(n)+A027558(n)-A027561(n)` -/
def P5720711694864275895.Spec : Prop :=
  ∀ n, P5720711694864275895.a n = A027559 n

end A027559

/-! ## A027559.P7234989722386819794

`A027560(n)+A027562(n)-A027561(n)`
-/

namespace A027559.P7234989722386819794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027560 n + (A027562 n - A027561 n)

end

end A027559.P7234989722386819794

namespace A027559

/-- `A027560(n)+A027562(n)-A027561(n)` -/
def P7234989722386819794.Spec : Prop :=
  ∀ n, P7234989722386819794.a n = A027559 n

end A027559

/-!
# A027560: Number of 5-balanced strings of length n: let d(S)= #(1)'s in S - #(0)'s, then S is k-balanced if every substring T has -k<=d(T)<=k; here k=5.

The programs for A027560, there is no canonical definition to state claims against.
-/

/-! ## A027560.P7864034500593343215

`2^n-A027562(n)`
-/

namespace A027560.P7864034500593343215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A027562 n

end

end A027560.P7864034500593343215

/-! ## A027560.P17574590696136825976

`A000225(n)+1-A027562(n)`
-/

namespace A027560.P17574590696136825976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + (1 - A027562 n)

end

end A027560.P17574590696136825976

/-! ## A027560.P686096814207630466

`A027557(n)+A027558(n)-A027562(n)`
-/

namespace A027560.P686096814207630466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n + (A027558 n - A027562 n)

end

end A027560.P686096814207630466

/-! ## A027560.P17753041948056111750

`A027559(n)+A027561(n)-A027562(n)`
-/

namespace A027560.P17753041948056111750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027559 n + (A027561 n - A027562 n)

end

end A027560.P17753041948056111750

/-! ## A027560.P10887228661292425062

`A000079(n)+A027562(n)*A056594(A187217(n))`
-/

namespace A027560.P10887228661292425062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + A027562 n * A056594 (A187217 n).toNat

end

end A027560.P10887228661292425062

/-!
# A027561: Number of 4-unbalanced strings of length n (=2^n-A027559(n)).

The programs for A027561, the canonical program `A027561.P5071392123483650609` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027561 has offset 0).

The definition of A027561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027561.P5071392123483650609

`ogf(2x^5/(1-3x-2x^2+11x^3-3x^4-6x^5))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027561

/-- `ogf(2x^5/(1-3x-2x^2+11x^3-3x^4-6x^5))` -/
def P5071392123483650609.Spec : Prop :=
  ∀ n, P5071392123483650609.a n = A027561 n

theorem P5071392123483650609.correct : P5071392123483650609.Spec := by
  intro n
  simp only [A027561]

end A027561

/-! ## A027561.P18133504905343084791

`2^n-A027559(n)`
-/

namespace A027561.P18133504905343084791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A027559 n

end

end A027561.P18133504905343084791

namespace A027561

/-- `2^n-A027559(n)` -/
def P18133504905343084791.Spec : Prop :=
  ∀ n, P18133504905343084791.a n = A027561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18133504905343084791.correct : P18133504905343084791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027561, Nat.add_sub_cancel, A027561.P18133504905343084791.a, A027561.P5071392123483650609.a, A027559, A027559.P16923029583332115534.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 2] [1, -3, -2, 11, -3, -6] [1] [1, -3, -2, 11, -3, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027561

/-! ## A027561.P14399722691707906354

`2*A391645(A028310(n))`
-/

namespace A027561.P14399722691707906354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A391645 (A028310 n).toNat

end

end A027561.P14399722691707906354

namespace A027561

/-- `2*A391645(A028310(n))` -/
def P14399722691707906354.Spec : Prop :=
  ∀ n, P14399722691707906354.a n = A027561 n

end A027561

/-! ## A027561.P3554736364730409292

`and(-A027559(n), A000225(n))`
-/

namespace A027561.P3554736364730409292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A027559 n) (A000225 n)

end

end A027561.P3554736364730409292

namespace A027561

/-- `and(-A027559(n), A000225(n))` -/
def P3554736364730409292.Spec : Prop :=
  ∀ n, P3554736364730409292.a n = A027561 n

end A027561

/-! ## A027561.P6387406456505699088

`A000051(n)-(A027559(n)+1)`
-/

namespace A027561.P6387406456505699088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A027559 n + 1)

end

end A027561.P6387406456505699088

namespace A027561

/-- `A000051(n)-(A027559(n)+1)` -/
def P6387406456505699088.Spec : Prop :=
  ∀ n, P6387406456505699088.a n = A027561 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6387406456505699088.correct : P6387406456505699088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027561] [A027561.P6387406456505699088.a, A027561.P5071392123483650609.a] [A000051, A000051.P14067217022188782580.a, A027559, A027559.P16923029583332115534.a]

end A027561

/-! ## A027561.P7035829576516317033

`A000918(n)+2-A027559(n)`
-/

namespace A027561.P7035829576516317033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n + (2 - A027559 n)

end

end A027561.P7035829576516317033

namespace A027561

/-- `A000918(n)+2-A027559(n)` -/
def P7035829576516317033.Spec : Prop :=
  ∀ n, P7035829576516317033.a n = A027561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7035829576516317033.correct : P7035829576516317033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027561, Nat.add_sub_cancel, A027561.P7035829576516317033.a, A027561.P5071392123483650609.a, A000918, A000918.P14329454465793069288.a, A027559, A027559.P16923029583332115534.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 0, 0, 0, 2] [1, -3, -2, 11, -3, -6] [1] [1, -3, -2, 11, -3, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027561

/-! ## A027561.P5744916101347220261

`A027557(n)+A027558(n)-A027559(n)`
-/

namespace A027561.P5744916101347220261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n + (A027558 n - A027559 n)

end

end A027561.P5744916101347220261

namespace A027561

/-- `A027557(n)+A027558(n)-A027559(n)` -/
def P5744916101347220261.Spec : Prop :=
  ∀ n, P5744916101347220261.a n = A027561 n

end A027561

/-! ## A027561.P2014744257504805077

`A027560(n)+A027562(n)-A027559(n)`
-/

namespace A027561.P2014744257504805077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027560 n + (A027562 n - A027559 n)

end

end A027561.P2014744257504805077

namespace A027561

/-- `A027560(n)+A027562(n)-A027559(n)` -/
def P2014744257504805077.Spec : Prop :=
  ∀ n, P2014744257504805077.a n = A027561 n

end A027561

/-!
# A027562: Number of 5-unbalanced strings of length n (=2^n-A027560(n)).

The programs for A027562, there is no canonical definition to state claims against.
-/

/-! ## A027562.P11080437573000645785

`2^n-A027560(n)`
-/

namespace A027562.P11080437573000645785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A027560 n

end

end A027562.P11080437573000645785

/-! ## A027562.P3039280829951130499

`and(-A027560(n), A000225(n))`
-/

namespace A027562.P3039280829951130499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A027560 n) (A000225 n)

end

end A027562.P3039280829951130499

/-! ## A027562.P4001963098577442948

`A000051(n)-(A027560(n)+1)`
-/

namespace A027562.P4001963098577442948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A027560 n + 1)

end

end A027562.P4001963098577442948

/-! ## A027562.P8031649096545104618

`A027557(n)+A027558(n)-A027560(n)`
-/

namespace A027562.P8031649096545104618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n + (A027558 n - A027560 n)

end

end A027562.P8031649096545104618

/-! ## A027562.P1057004395617156143

`A011782(n)+A131577(n)-A027560(n)`
-/

namespace A027562.P1057004395617156143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + (A131577 n - A027560 n)

end

end A027562.P1057004395617156143

/-!
# A027563: Numbers not of form abc + abd + acd + bcd for 1<=a<=b<=c<=d.

The programs for A027563, there is no canonical definition to state claims against.
-/

/-! ## A027563.P14753464482967482964

`eq[A091304(n+1), A266941(A025922(n+4))]`
-/

namespace A027563.P14753464482967482964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266941 (A025922 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A027563.P14753464482967482964

/-! ## A027563.P2043839999398166321

`∩[A346132(n+1), A005097(A346132(n+1))]`
-/

namespace A027563.P2043839999398166321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (A346132 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027563.P2043839999398166321

/-! ## A027563.P13451729395322052111

`eq[A001222(2*n+1), A266941(A025922(n+4))]`
-/

namespace A027563.P13451729395322052111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266941 (A025922 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A027563.P13451729395322052111

/-! ## A027563.P2916557362741921226

`A357866(A238242(n+2))`
-/

namespace A027563.P2916557362741921226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357866 (A238242 (n + 2)).toNat

end

end A027563.P2916557362741921226

/-! ## A027563.P15984925246005845612

`A238628(A238242(n+2))`
-/

namespace A027563.P15984925246005845612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238628 (A238242 (n + 2)).toNat

end

end A027563.P15984925246005845612

/-!
# A027564: Numbers not of form abcd + abce + abde + acde + bcde for 1 <= a <= b <= c <= d <= e.

The programs for A027564, there is no canonical definition to state claims against.
-/

/-! ## A027564.P11730644823322332096

`lt[A334659(A167766(n+1)+1), A046144(3*n+1)]`
-/

namespace A027564.P11730644823322332096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334659 (A167766 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046144 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027564.P11730644823322332096

/-! ## A027564.P14530723771669662881

`lt[A014486(n), A341915(A067666(3*n+1))]`
-/

namespace A027564.P14530723771669662881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014486 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341915 (A067666 (3 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027564.P14530723771669662881

/-! ## A027564.P8346190343221245171

`lt[A318808(A318762(3*n+1)), A185974(n)]`
-/

namespace A027564.P8346190343221245171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318808 (A318762 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185974 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027564.P8346190343221245171

/-! ## A027564.P1260411463842091070

`lt[A304573(A005843(n+3)), A002034(3*n+1)]`
-/

namespace A027564.P1260411463842091070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304573 (A005843 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027564.P1260411463842091070

/-! ## A027564.P4567627136405340863

`lt[A384798(A206494(3*n+1)), A384799(2*(n+1))]`
-/

namespace A027564.P4567627136405340863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384798 (A206494 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384799 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027564.P4567627136405340863

/-!
# A027568: Numbers that are both triangular and tetrahedral.

The programs for A027568, there is no canonical definition to state claims against.
-/

/-! ## A027568.P16611595680472869243

`∩[C(1+n, 2), ∑[∑[n]]]`
-/

namespace A027568.P16611595680472869243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + n) 2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n

end

end A027568.P16611595680472869243

/-!
# A027569: Initial members of prime decaplets (p, p+2, p+6, p+8, p+12, p+18, p+20, p+26, p+30, p+32).

The programs for A027569, there is no canonical definition to state claims against.
-/

/-! ## A027569.P17345154012609484194

`∩[A022545(n+1), A257127(n+1)]`
-/

namespace A027569.P17345154012609484194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027569.P17345154012609484194

/-! ## A027569.P1155918110711873678

`∩[A022545(n+1), A022547(n+1)-2]`
-/

namespace A027569.P1155918110711873678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022547 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027569.P1155918110711873678

/-! ## A027569.P5816251684683664906

`∩[A022547(n+1)-2, A257127(n+1)]`
-/

namespace A027569.P5816251684683664906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022547 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027569.P5816251684683664906

/-! ## A027569.P5989161851854070351

`∩[A022011(n+1), A257127(n+1)]`
-/

namespace A027569.P5989161851854070351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027569.P5989161851854070351

/-!
# A027570: Initial members of prime decaplets (p, p+2, p+6, p+12, p+14, p+20, p+24, p+26, p+30, p+32).

The programs for A027570, there is no canonical definition to state claims against.
-/

/-! ## A027570.P11795685972294402781

`∩[A022548(n+1)-2, A257127(n+1)]`
-/

namespace A027570.P11795685972294402781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022548 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027570.P11795685972294402781

/-! ## A027570.P10131228478924821774

`∩[A022546(n+1), A257127(n+1)]`
-/

namespace A027570.P10131228478924821774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027570.P10131228478924821774

/-! ## A027570.P9678488891684744858

`∩[A022546(n+1), A022548(n+1)-2]`
-/

namespace A027570.P9678488891684744858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022548 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027570.P9678488891684744858

/-! ## A027570.P7677026936162424610

`∩[A022546(n+1), A257125(n+1)-2]`
-/

namespace A027570.P7677026936162424610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257125 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027570.P7677026936162424610

/-! ## A027570.P3346506759675073555

`∩[A022548(n+1)-2, A257125(n+1)]`
-/

namespace A027570.P3346506759675073555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022548 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027570.P3346506759675073555

/-!
# A027571: Numbers k such that k^2 + (k+1)^2 is palindromic.

The programs for A027571, there is no canonical definition to state claims against.
-/

/-! ## A027571.P5851818660976553948

`floor(sqrt(A027572(n+1)/2))`
-/

namespace A027571.P5851818660976553948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((A027572 (n + 1) : ℚ) / 2 : ℝ)⌋

end

end A027571.P5851818660976553948

/-!
# A027572: Palindromes of form n^2 + (n+1)^2.

The programs for A027572, there is no canonical definition to state claims against.
-/

/-! ## A027572.P3667295075308983054

`A001844(A027571(n+1))`
-/

namespace A027572.P3667295075308983054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 (A027571 (n + 1)).toNat

end

end A027572.P3667295075308983054

/-! ## A027572.P14836119806143152746

`A271391(2*A027571(n+1))`
-/

namespace A027572.P14836119806143152746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271391 (2 * A027571 (n + 1)).toNat

end

end A027572.P14836119806143152746

/-! ## A027572.P16511320976249031699

`∩[A000384(n+1)-n, A002113(n+2)]`
-/

namespace A027572.P16511320976249031699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (n + 1) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027572.P16511320976249031699

/-! ## A027572.P11388112469415870155

`A119326(n)+A046092(A027571(n+1))`
-/

namespace A027572.P11388112469415870155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119326 n + A046092 (A027571 (n + 1)).toNat

end

end A027572.P11388112469415870155

/-! ## A027572.P3660655090801411147

`A160338(n+1)+A046092(A027571(n+1))`
-/

namespace A027572.P3660655090801411147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160338 (n + 1) + A046092 (A027571 (n + 1)).toNat

end

end A027572.P3660655090801411147

/-!
# A027573: Numbers n such that n^2 + (n+1)^2 + (n+2)^2 is palindromic.

The programs for A027573, there is no canonical definition to state claims against.
-/

/-! ## A027573.P2232317081432330704

`A233007(n+3)-1`
-/

namespace A027573.P2232317081432330704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233007 (n + 3) - 1

end

end A027573.P2232317081432330704

/-! ## A027573.P6736423734853159751

`∑[abs(Δ[A233007(n+2)])]`
-/

namespace A027573.P6736423734853159751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233007 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027573.P6736423734853159751

/-!
# A027574: Palindromes of form n^2 + (n+1)^2 + (n+2)^2.

The programs for A027574, there is no canonical definition to state claims against.
-/

/-! ## A027574.P2089270157830208938

`A005918(A233007(n+3))`
-/

namespace A027574.P2089270157830208938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005918 (A233007 (n + 3)).toNat

end

end A027574.P2089270157830208938

/-!
# A027575: a(n) = n^2 + (n+1)^2 + (n+2)^2 + (n+3)^2.

The programs for A027575, the canonical program `A027575.P8736278701241271768` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027575 has offset 0).

The definition of A027575 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+(n+1)²+(n+2)²+(n+3)²` (program `A027575.P8736278701241271768`, by `A027575.P8736278701241271768.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027575.P16825606003618692316

`(2*n+3)²+5`
-/

namespace A027575.P16825606003618692316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 3) ^ 2 + 5

end

end A027575.P16825606003618692316

namespace A027575

/-- `(2*n+3)²+5` -/
def P16825606003618692316.Spec : Prop :=
  ∀ n, (P16825606003618692316.a n : ℤ) = A027575 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16825606003618692316.correct : P16825606003618692316.Spec := by
  intro n
  simp only [A027575, Nat.add_sub_cancel, A027575.P16825606003618692316.a, A027575.P8736278701241271768.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A027575

/-! ## A027575.P5706717344497272194

`ogf((14-12x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A027575.P5706717344497272194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [14, -12, 6] [1, -3, 3, -1] n

end

end A027575.P5706717344497272194

namespace A027575

/-- `ogf((14-12x+6x^2)/(1-3x+3x^2-x^3))` -/
def P5706717344497272194.Spec : Prop :=
  ∀ n, P5706717344497272194.a n = A027575 n

/-- Found by the tactic `generating_function`. -/
theorem P5706717344497272194.correct : P5706717344497272194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027575, Nat.add_sub_cancel, A027575.P5706717344497272194.a, A027575.P8736278701241271768.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027575

/-! ## A027575.P9126895264580682860

`a(n-1)+8*(n+1)` with `a(0)=14`
-/

namespace A027575.P9126895264580682860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [14] fun n a =>
  a (n - 1) + 8 * (n + 1)

end

end A027575.P9126895264580682860

namespace A027575

/-- `a(n-1)+8*(n+1)` -/
def P9126895264580682860.Spec : Prop :=
  ∀ n, (P9126895264580682860.a n : ℤ) = A027575 n

/-- Found by the tactic `induction_first_order`. -/
theorem P9126895264580682860.correct : P9126895264580682860.Spec := by
  intro n
  induction n with
  | zero => simp [A027575, A027575.P9126895264580682860.a, A027575.P8736278701241271768.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A027575, Nat.add_sub_cancel, A027575.P9126895264580682860.a, A027575.P8736278701241271768.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A027575

/-! ## A027575.P8736278701241271768

`n²+(n+1)²+(n+2)²+(n+3)²`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027575

/-- `n²+(n+1)²+(n+2)²+(n+3)²` -/
def P8736278701241271768.Spec : Prop :=
  ∀ n, (P8736278701241271768.a n : ℤ) = A027575 n

theorem P8736278701241271768.correct : P8736278701241271768.Spec := by
  intro n
  simp only [A027575]

end A027575

/-! ## A027575.P2235413891871849560

`∑{#}[3, (n+#)²]`
-/

namespace A027575.P2235413891871849560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + k) ^ 2

end

end A027575.P2235413891871849560

namespace A027575

/-- `∑{#}[3, (n+#)²]` -/
def P2235413891871849560.Spec : Prop :=
  ∀ n, (P2235413891871849560.a n : ℤ) = A027575 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2235413891871849560.correct : P2235413891871849560.Spec := by
  sequence_tactic Tactics.keepers_merged [A027575] [A027575.P2235413891871849560.f1, A027575.P2235413891871849560.a, A027575.P8736278701241271768.a] []

end A027575

/-! ## A027575.P157633948025431701

`or(6, ∑[8*(n+1)])`
-/

namespace A027575.P157633948025431701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 6 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027575.P157633948025431701

namespace A027575

/-- `or(6, ∑[8*(n+1)])` -/
def P157633948025431701.Spec : Prop :=
  ∀ n, (P157633948025431701.a n : ℤ) = A027575 n

end A027575

/-! ## A027575.P9208736710943074468

`xor(6, ∑[8*(n+1)])`
-/

namespace A027575.P9208736710943074468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 6 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027575.P9208736710943074468

namespace A027575

/-- `xor(6, ∑[8*(n+1)])` -/
def P9208736710943074468.Spec : Prop :=
  ∀ n, (P9208736710943074468.a n : ℤ) = A027575 n

end A027575

/-! ## A027575.P17783588042074445101

`∑[a(n-1)+8]` with `a(0)=14, a(1)=16`
-/

namespace A027575.P17783588042074445101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [14, 16] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027575.P17783588042074445101

namespace A027575

/-- `∑[a(n-1)+8]` -/
def P17783588042074445101.Spec : Prop :=
  ∀ n, (P17783588042074445101.a n : ℤ) = A027575 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17783588042074445101.correct : P17783588042074445101.Spec := by
  sequence_tactic Tactics.keepers_merged [A027575] [A027575.P17783588042074445101.f1, A027575.P17783588042074445101.a, A027575.P8736278701241271768.a] []

end A027575

/-! ## A027575.P10523995896659859228

`record[or(1, 2-n)²+5]`
-/

namespace A027575.P10523995896659859228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 - (n : ℤ)) ^ 2 + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027575.P10523995896659859228

namespace A027575

/-- `record[or(1, 2-n)²+5]` -/
def P10523995896659859228.Spec : Prop :=
  ∀ n, P10523995896659859228.a n = A027575 n

end A027575

/-! ## A027575.P9369931242520553276

`record[xor(1, n+2)²+5]`
-/

namespace A027575.P9369931242520553276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 2) ^ 2 + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027575.P9369931242520553276

namespace A027575

/-- `record[xor(1, n+2)²+5]` -/
def P9369931242520553276.Spec : Prop :=
  ∀ n, (P9369931242520553276.a n : ℤ) = A027575 n

end A027575

/-! ## A027575.P3735933564757594973

`record[xor(7, (2*n-3)²)]`
-/

namespace A027575.P3735933564757594973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (((2 * n : ℤ) - 3) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027575.P3735933564757594973

namespace A027575

/-- `record[xor(7, (2*n-3)²)]` -/
def P3735933564757594973.Spec : Prop :=
  ∀ n, P3735933564757594973.a n = A027575 n

end A027575

/-! ## A027575.P10200602580117909825

`record[(n-3+n)²+5]`
-/

namespace A027575.P10200602580117909825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 3 + (n : ℤ)) ^ 2 + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027575.P10200602580117909825

namespace A027575

/-- `record[(n-3+n)²+5]` -/
def P10200602580117909825.Spec : Prop :=
  ∀ n, P10200602580117909825.a n = A027575 n

end A027575

/-! ## A027575.P679737175908332010

`lcm(2, ∑[4*(n+1)]+3)`
-/

namespace A027575.P679737175908332010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A027575.P679737175908332010

namespace A027575

/-- `lcm(2, ∑[4*(n+1)]+3)` -/
def P679737175908332010.Spec : Prop :=
  ∀ n, (P679737175908332010.a n : ℤ) = A027575 n

end A027575

/-! ## A027575.P11396758375712476317

`filter[(n+2)²+5, val(#, 2)]`
-/

namespace A027575.P11396758375712476317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.valuation (f1 j) 2 = 1) n)

end

end A027575.P11396758375712476317

namespace A027575

/-- `filter[(n+2)²+5, val(#, 2)]` -/
def P11396758375712476317.Spec : Prop :=
  ∀ n, (P11396758375712476317.a n : ℤ) = A027575 n

end A027575

/-! ## A027575.P2161429622796914700

`abs(xor(5, -(n+3+n)²))`
-/

namespace A027575.P2161429622796914700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 5 (-((n + 3 + n) ^ 2 : ℤ))|

end

end A027575.P2161429622796914700

namespace A027575

/-- `abs(xor(5, -(n+3+n)²))` -/
def P2161429622796914700.Spec : Prop :=
  ∀ n, P2161429622796914700.a n = A027575 n

end A027575

/-! ## A027575.P4779290419932125443

`-xor(5, -(n+3+n)²)`
-/

namespace A027575.P4779290419932125443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 5 (-((n + 3 + n) ^ 2 : ℤ))

end

end A027575.P4779290419932125443

namespace A027575

/-- `-xor(5, -(n+3+n)²)` -/
def P4779290419932125443.Spec : Prop :=
  ∀ n, P4779290419932125443.a n = A027575 n

end A027575

/-! ## A027575.P17254864112363641856

`floor(4*(lcm(n+1, n+2)+ϕ))`
-/

namespace A027575.P17254864112363641856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * ((Nat.lcm (n + 1) (n + 2) : ℝ) + Real.goldenRatio)⌋

end

end A027575.P17254864112363641856

namespace A027575

/-- `floor(4*(lcm(n+1, n+2)+ϕ))` -/
def P17254864112363641856.Spec : Prop :=
  ∀ n, P17254864112363641856.a n = A027575 n

end A027575

/-! ## A027575.P9383038179940104548

`2*(3-∑[a(n-1)-4])` with `a(0)=-4`
-/

namespace A027575.P9383038179940104548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (3 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027575.P9383038179940104548

namespace A027575

/-- `2*(3-∑[a(n-1)-4])` -/
def P9383038179940104548.Spec : Prop :=
  ∀ n, P9383038179940104548.a n = A027575 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9383038179940104548.correct : P9383038179940104548.Spec := by
  sequence_tactic Tactics.keepers_merged [A027575] [A027575.P9383038179940104548.f1, A027575.P9383038179940104548.a, A027575.P8736278701241271768.a] []

end A027575

/-! ## A027575.P17789897181475988825

`2*(C(2*(n+2), 2)-(n-1))`
-/

namespace A027575.P17789897181475988825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose (2 * (n + 2)) 2 : ℤ) - ((n : ℤ) - 1))

end

end A027575.P17789897181475988825

namespace A027575

/-- `2*(C(2*(n+2), 2)-(n-1))` -/
def P17789897181475988825.Spec : Prop :=
  ∀ n, P17789897181475988825.a n = A027575 n

/-- Found by the tactic `unfold_references`. -/
theorem P17789897181475988825.correct : P17789897181475988825.Spec := by
  intro n
  simp only [A027575, Nat.add_sub_cancel, A027575.P17789897181475988825.a, A027575.P8736278701241271768.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027575

/-! ## A027575.P9244333781881281040

`2*(A090288(n)+5)`
-/

namespace A027575.P9244333781881281040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A090288 n + 5)

end

end A027575.P9244333781881281040

namespace A027575

/-- `2*(A090288(n)+5)` -/
def P9244333781881281040.Spec : Prop :=
  ∀ n, P9244333781881281040.a n = A027575 n

/-- Found by the tactic `unfold_references`. -/
theorem P9244333781881281040.correct : P9244333781881281040.Spec := by
  intro n
  simp only [A027575, Nat.add_sub_cancel, A027575.P9244333781881281040.a, A027575.P8736278701241271768.a, A090288, A090288.P18129157653264208824.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027575

/-!
# A027578: Sums of five consecutive squares: a(n) = n^2 + (n+1)^2 + (n+2)^2 + (n+3)^2 + (n+4)^2.

The programs for A027578, the canonical program `A027578.P828493611519042118` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027578 has offset 0).

The definition of A027578 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²+(n+1)²+(n+2)²+(n+3)²+(n+4)²` (program `A027578.P828493611519042118`, by `A027578.P828493611519042118.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027578.P5254395816834247410

`5*(n+2)²+10`
-/

namespace A027578.P5254395816834247410
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (n + 2) ^ 2 + 10

end

end A027578.P5254395816834247410

namespace A027578

/-- `5*(n+2)²+10` -/
def P5254395816834247410.Spec : Prop :=
  ∀ n, (P5254395816834247410.a n : ℤ) = A027578 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5254395816834247410.correct : P5254395816834247410.Spec := by
  intro n
  simp only [A027578, Nat.add_sub_cancel, A027578.P5254395816834247410.a, A027578.P828493611519042118.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A027578

/-! ## A027578.P16884436482037838846

`ogf((30-35x+15x^2)/(1-3x+3x^2-x^3))`
-/

namespace A027578.P16884436482037838846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [30, -35, 15] [1, -3, 3, -1] n

end

end A027578.P16884436482037838846

namespace A027578

/-- `ogf((30-35x+15x^2)/(1-3x+3x^2-x^3))` -/
def P16884436482037838846.Spec : Prop :=
  ∀ n, P16884436482037838846.a n = A027578 n

/-- Found by the tactic `generating_function`. -/
theorem P16884436482037838846.correct : P16884436482037838846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027578, Nat.add_sub_cancel, A027578.P16884436482037838846.a, A027578.P828493611519042118.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027578

/-! ## A027578.P556911386361175083

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=30, a(1)=55, a(2)=90`
-/

namespace A027578.P556911386361175083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [30, 55, 90] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A027578.P556911386361175083

namespace A027578

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P556911386361175083.Spec : Prop :=
  ∀ n, P556911386361175083.a n = A027578 n

/-- Found by the tactic `recursion_induction`. -/
theorem P556911386361175083.correct : P556911386361175083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A027578, Nat.add_sub_cancel, A027578.P556911386361175083.a, A027578.P828493611519042118.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A027578, Nat.add_sub_cancel, A027578.P556911386361175083.a, A027578.P828493611519042118.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027578

/-! ## A027578.P828493611519042118

`n²+(n+1)²+(n+2)²+(n+3)²+(n+4)²`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027578

/-- `n²+(n+1)²+(n+2)²+(n+3)²+(n+4)²` -/
def P828493611519042118.Spec : Prop :=
  ∀ n, (P828493611519042118.a n : ℤ) = A027578 n

theorem P828493611519042118.correct : P828493611519042118.Spec := by
  intro n
  simp only [A027578]

end A027578

/-! ## A027578.P14528402398927369024

`5*A059100(n+2)`
-/

namespace A027578.P14528402398927369024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A059100 (n + 2)

end

end A027578.P14528402398927369024

namespace A027578

/-- `5*A059100(n+2)` -/
def P14528402398927369024.Spec : Prop :=
  ∀ n, P14528402398927369024.a n = A027578 n

/-- Found by the tactic `unfold_references`. -/
theorem P14528402398927369024.correct : P14528402398927369024.Spec := by
  intro n
  simp only [A027578, Nat.add_sub_cancel, A027578.P14528402398927369024.a, A027578.P828493611519042118.a, A059100, A059100.P4969484960020007252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027578

/-! ## A027578.P687483602111486582

`∑{#}[4, (n+#)²]`
-/

namespace A027578.P687483602111486582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + k) ^ 2

end

end A027578.P687483602111486582

namespace A027578

/-- `∑{#}[4, (n+#)²]` -/
def P687483602111486582.Spec : Prop :=
  ∀ n, (P687483602111486582.a n : ℤ) = A027578 n

/-- Found by the tactic `keepers_merged`. -/
theorem P687483602111486582.correct : P687483602111486582.Spec := by
  sequence_tactic Tactics.keepers_merged [A027578] [A027578.P687483602111486582.f1, A027578.P687483602111486582.a, A027578.P828493611519042118.a] []

end A027578

/-! ## A027578.P16478724880041503758

`lcm(5, (n+2)²+2)`
-/

namespace A027578.P16478724880041503758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 5 ((n + 2) ^ 2 + 2)

end

end A027578.P16478724880041503758

namespace A027578

/-- `lcm(5, (n+2)²+2)` -/
def P16478724880041503758.Spec : Prop :=
  ∀ n, (P16478724880041503758.a n : ℤ) = A027578 n

end A027578

/-! ## A027578.P5262011218643099896

`∑[a(n-1)+10]` with `a(0)=30, a(1)=25`
-/

namespace A027578.P5262011218643099896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [30, 25] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027578.P5262011218643099896

namespace A027578

/-- `∑[a(n-1)+10]` -/
def P5262011218643099896.Spec : Prop :=
  ∀ n, (P5262011218643099896.a n : ℤ) = A027578 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5262011218643099896.correct : P5262011218643099896.Spec := by
  sequence_tactic Tactics.keepers_merged [A027578] [A027578.P5262011218643099896.f1, A027578.P5262011218643099896.a, A027578.P828493611519042118.a] []

end A027578

/-! ## A027578.P1667911222310802648

`record[5*or(2, (2-n)²)]`
-/

namespace A027578.P1667911222310802648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * Int.lor 2 ((2 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027578.P1667911222310802648

namespace A027578

/-- `record[5*or(2, (2-n)²)]` -/
def P1667911222310802648.Spec : Prop :=
  ∀ n, P1667911222310802648.a n = A027578 n

end A027578

/-! ## A027578.P6555548526538429578

`record[5*xor(2, (2-n)²)]`
-/

namespace A027578.P6555548526538429578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * Int.xor 2 ((2 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027578.P6555548526538429578

namespace A027578

/-- `record[5*xor(2, (2-n)²)]` -/
def P6555548526538429578.Spec : Prop :=
  ∀ n, P6555548526538429578.a n = A027578 n

end A027578

/-! ## A027578.P12430240463708482335

`5*(lcm(n+2, n+3)-n)`
-/

namespace A027578.P12430240463708482335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * ((Nat.lcm (n + 2) (n + 3) : ℤ) - (n : ℤ))

end

end A027578.P12430240463708482335

namespace A027578

/-- `5*(lcm(n+2, n+3)-n)` -/
def P12430240463708482335.Spec : Prop :=
  ∀ n, P12430240463708482335.a n = A027578 n

end A027578

/-! ## A027578.P5756058748435799308

`record[5*((n-1)*(n-3)+3)]`
-/

namespace A027578.P5756058748435799308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (((n : ℤ) - 1) * ((n : ℤ) - 3) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027578.P5756058748435799308

namespace A027578

/-- `record[5*((n-1)*(n-3)+3)]` -/
def P5756058748435799308.Spec : Prop :=
  ∀ n, P5756058748435799308.a n = A027578 n

end A027578

/-! ## A027578.P598577808589338474

`5*A102305(n+1)`
-/

namespace A027578.P598577808589338474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A102305 (n + 1)

end

end A027578.P598577808589338474

namespace A027578

/-- `5*A102305(n+1)` -/
def P598577808589338474.Spec : Prop :=
  ∀ n, P598577808589338474.a n = A027578 n

/-- Found by the tactic `unfold_references`. -/
theorem P598577808589338474.correct : P598577808589338474.Spec := by
  intro n
  simp only [A027578, Nat.add_sub_cancel, A027578.P598577808589338474.a, A027578.P828493611519042118.a, A102305, A102305.P11152789096227015349.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027578

/-! ## A027578.P259186466866484286

`5*(A028872(n+2)+5)`
-/

namespace A027578.P259186466866484286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A028872 (n + 2) + 5)

end

end A027578.P259186466866484286

namespace A027578

/-- `5*(A028872(n+2)+5)` -/
def P259186466866484286.Spec : Prop :=
  ∀ n, P259186466866484286.a n = A027578 n

/-- Found by the tactic `unfold_references`. -/
theorem P259186466866484286.correct : P259186466866484286.Spec := by
  intro n
  simp only [A027578, Nat.add_sub_cancel, A027578.P259186466866484286.a, A027578.P828493611519042118.a, A028872, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027578

/-! ## A027578.P2958196512754327015

`5*A160842(n+2)`
-/

namespace A027578.P2958196512754327015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A160842 (n + 2)

end

end A027578.P2958196512754327015

namespace A027578

/-- `5*A160842(n+2)` -/
def P2958196512754327015.Spec : Prop :=
  ∀ n, P2958196512754327015.a n = A027578 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2958196512754327015.correct : P2958196512754327015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027578] [A027578.P2958196512754327015.a, A027578.P828493611519042118.a] [A160842, A160842.P743506810064101309.a]

end A027578

/-! ## A027578.P12543325112064862106

`5*A183199(n+2)`
-/

namespace A027578.P12543325112064862106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A183199 (n + 2)

end

end A027578.P12543325112064862106

namespace A027578

/-- `5*A183199(n+2)` -/
def P12543325112064862106.Spec : Prop :=
  ∀ n, P12543325112064862106.a n = A027578 n

/-- Found by the tactic `unfold_references`. -/
theorem P12543325112064862106.correct : P12543325112064862106.Spec := by
  intro n
  simp only [A027578, Nat.add_sub_cancel, A027578.P12543325112064862106.a, A027578.P828493611519042118.a, A183199, A183199.P3979631176222440767.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027578

/-! ## A027578.P11586322909928656984

`5*A197985(n+2)`
-/

namespace A027578.P11586322909928656984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A197985 (n + 2)

end

end A027578.P11586322909928656984

namespace A027578

/-- `5*A197985(n+2)` -/
def P11586322909928656984.Spec : Prop :=
  ∀ n, P11586322909928656984.a n = A027578 n

end A027578

/-! ## A027578.P10581267981633403094

`5*A010000(n+2)`
-/

namespace A027578.P10581267981633403094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A010000 (n + 2)

end

end A027578.P10581267981633403094

namespace A027578

/-- `5*A010000(n+2)` -/
def P10581267981633403094.Spec : Prop :=
  ∀ n, P10581267981633403094.a n = A027578 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10581267981633403094.correct : P10581267981633403094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027578] [A027578.P10581267981633403094.a, A027578.P828493611519042118.a] [A010000, A010000.P1819067532629414312.a]

end A027578

/-! ## A027578.P2825348366358131892

`5*A158897(∑[n+1])`
-/

namespace A027578.P2825348366358131892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A158897 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027578.P2825348366358131892

namespace A027578

/-- `5*A158897(∑[n+1])` -/
def P2825348366358131892.Spec : Prop :=
  ∀ n, P2825348366358131892.a n = A027578 n

end A027578

/-!
# A027581: Sequence satisfies T(T(a))=a, where T is defined below.

The programs for A027581, there is no canonical definition to state claims against.
-/

/-! ## A027581.P4708153834804303728

`A058706(n)-∑[A044941(A039623(n+1))]`
-/

namespace A027581.P4708153834804303728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044941 (A039623 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058706 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027581.P4708153834804303728

/-! ## A027581.P8448854317602702638

`A058706(n)-A185284(comp[2*(n+1)])`
-/

namespace A027581.P8448854317602702638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058706 n - A185284 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A027581.P8448854317602702638

/-!
# A027582: Sequence satisfies T(T(a))=a, where T is defined below.

The programs for A027582, there is no canonical definition to state claims against.
-/

/-! ## A027582.P18227183426169402377

`A127321(∑[A291778(n)])`
-/

namespace A027582.P18227183426169402377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291778 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027582.P18227183426169402377

/-! ## A027582.P14847884720832106633

`A048766(A032228(n)*A181325(n))`
-/

namespace A027582.P14847884720832106633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A032228 n * A181325 n).toNat

end

end A027582.P14847884720832106633

/-!
# A027583: Sequence satisfies T(a)=a, where T is defined below.

The programs for A027583, there is no canonical definition to state claims against.
-/

/-! ## A027583.P13447453899365914473

`A370461(A068924(n+2))`
-/

namespace A027583.P13447453899365914473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370461 (A068924 (n + 2)).toNat

end

end A027583.P13447453899365914473

/-!
# A027584: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027584, there is no canonical definition to state claims against.
-/

/-! ## A027584.P12532643484302434626

`A161240(n+1)-A055641(A083329(n))`
-/

namespace A027584.P12532643484302434626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161240 (n + 1) - A055641 (A083329 n).toNat

end

end A027584.P12532643484302434626

/-! ## A027584.P6592056294727907353

`A161240(n+1)-A346632(A191518(n))`
-/

namespace A027584.P6592056294727907353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161240 (n + 1) - A346632 (A191518 n).toNat

end

end A027584.P6592056294727907353

/-! ## A027584.P4350745260045207240

`A204551(A015723(n+1)*A030511(n+5))`
-/

namespace A027584.P4350745260045207240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204551 (A015723 (n + 1) * A030511 (n + 5)).toNat

end

end A027584.P4350745260045207240

/-!
# A027585: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027585, there is no canonical definition to state claims against.
-/

/-! ## A027585.P5124033170652356981

`A259899(Δ[Δ[A182735(n)]])`
-/

namespace A027585.P5124033170652356981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182735 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (f1 (n + 1) - f1 n).toNat

end

end A027585.P5124033170652356981

/-! ## A027585.P11178025183188135670

`floor(Δ[sqrt(A365925(3*(n+1)))])`
-/

namespace A027585.P11178025183188135670
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A365925 (3 * (n + 1)) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A027585.P11178025183188135670

/-! ## A027585.P4455390528530331139

`∑[A000120(A375099(n))]`
-/

namespace A027585.P4455390528530331139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A375099 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027585.P4455390528530331139

/-! ## A027585.P9499857118829404256

`A094500(A062684(n+1))`
-/

namespace A027585.P9499857118829404256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094500 (A062684 (n + 1)).toNat

end

end A027585.P9499857118829404256

/-! ## A027585.P736815864159191349

`A227394(A027594(n)+1)`
-/

namespace A027585.P736815864159191349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227394 (A027594 n + 1).toNat

end

end A027585.P736815864159191349

/-!
# A027586: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027586, there is no canonical definition to state claims against.
-/

/-! ## A027586.P5066859467658412894

`A243924(∑[∑[A139582(n)]])`
-/

namespace A027586.P5066859467658412894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139582 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243924 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027586.P5066859467658412894

/-! ## A027586.P5413249100601614280

`A227177(A305120(n)+A134483(n+1))`
-/

namespace A027586.P5413249100601614280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227177 (A305120 n + A134483 (n + 1)).toNat

end

end A027586.P5413249100601614280

/-! ## A027586.P605557951526013185

`A074279(A027187(3*n)+A010051(n+1))`
-/

namespace A027586.P605557951526013185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (A027187 (3 * n) + A010051 (n + 1)).toNat

end

end A027586.P605557951526013185

/-! ## A027586.P7271204423241878427

`A036042(A010051(n+1)+A001677(n+2))`
-/

namespace A027586.P7271204423241878427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 (A010051 (n + 1) + A001677 (n + 2)).toNat

end

end A027586.P7271204423241878427

/-!
# A027588: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027588, there is no canonical definition to state claims against.
-/

/-! ## A027588.P3324213060222852587

`A133137(A239958(n+1))`
-/

namespace A027588.P3324213060222852587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133137 (A239958 (n + 1)).toNat

end

end A027588.P3324213060222852587

/-! ## A027588.P11242128406500468097

`record[A224956(n)-A239954(A239961(n))]`
-/

namespace A027588.P11242128406500468097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224956 n - A239954 (A239961 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027588.P11242128406500468097

/-! ## A027588.P6873549256000886402

`A340760(2*(n+1))+A020639(A289501(n))`
-/

namespace A027588.P6873549256000886402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340760 (2 * (n + 1)) + A020639 (A289501 n).toNat

end

end A027588.P6873549256000886402

/-! ## A027588.P17604036061129788553

`A375933(A001752(2*n+1))+A332283(n)`
-/

namespace A027588.P17604036061129788553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375933 (A001752 (2 * n + 1)).toNat + A332283 n

end

end A027588.P17604036061129788553

/-!
# A027589: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027589, there is no canonical definition to state claims against.
-/

/-! ## A027589.P6358924894313617060

`A259899(A116365(n+2)-A235049(n))`
-/

namespace A027589.P6358924894313617060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A116365 (n + 2) - A235049 n).toNat

end

end A027589.P6358924894313617060

/-! ## A027589.P9141012523922450223

`A347697(A164160(n+1))`
-/

namespace A027589.P9141012523922450223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 (A164160 (n + 1)).toNat

end

end A027589.P9141012523922450223

/-! ## A027589.P1296208311369168495

`∑[A225638(A280195(n))+1]`
-/

namespace A027589.P1296208311369168495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225638 (A280195 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027589.P1296208311369168495

/-! ## A027589.P11686933298824256023

`A237826(n+5)%A011789(n)+1`
-/

namespace A027589.P11686933298824256023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237826 (n + 5)) (A011789 n) + 1

end

end A027589.P11686933298824256023

/-! ## A027589.P16361900150436671452

`record[A237826(n+1)%(A050987(n+1)+n)]+1`
-/

namespace A027589.P16361900150436671452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237826 (n + 1)) (A050987 (n + 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A027589.P16361900150436671452

/-!
# A027590: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027590, there is no canonical definition to state claims against.
-/

/-! ## A027590.P9648459860910762083

`A007212(n+1)-∑[A107846(A063759(n))]`
-/

namespace A027590.P9648459860910762083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A063759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007212 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027590.P9648459860910762083

/-! ## A027590.P1862131466460049876

`A007212(n+1)-A185284(A008281(n))`
-/

namespace A027590.P1862131466460049876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007212 (n + 1) - A185284 (A008281 n).toNat

end

end A027590.P1862131466460049876

/-! ## A027590.P1678816769032200092

`A007212(n+1)-A011731(A185214(n))`
-/

namespace A027590.P1678816769032200092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007212 (n + 1) - A011731 (A185214 n).toNat

end

end A027590.P1678816769032200092

/-! ## A027590.P5293116919093553701

`A007212(n+1)-A185284(A108040(n))`
-/

namespace A027590.P5293116919093553701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007212 (n + 1) - A185284 (A108040 n).toNat

end

end A027590.P5293116919093553701

/-!
# A027591: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027591, there is no canonical definition to state claims against.
-/

/-! ## A027591.P543413069413380264

`A007213(n+1)-A185284(A016777(n))`
-/

namespace A027591.P543413069413380264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007213 (n + 1) - A185284 (A016777 n).toNat

end

end A027591.P543413069413380264

/-! ## A027591.P13502819616452072982

`A027596(n+1)-A185284(A016777(n))`
-/

namespace A027591.P13502819616452072982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027596 (n + 1) - A185284 (A016777 n).toNat

end

end A027591.P13502819616452072982

/-! ## A027591.P2530556014331919783

`A100471(n+1)+A010060(A061991(n))`
-/

namespace A027591.P2530556014331919783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100471 (n + 1) + A010060 (A061991 n).toNat

end

end A027591.P2530556014331919783

/-! ## A027591.P12547865894467447807

`A007213(n+1)-A185284(A000040(n+1))`
-/

namespace A027591.P12547865894467447807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007213 (n + 1) - A185284 (A000040 (n + 1)).toNat

end

end A027591.P12547865894467447807

/-! ## A027591.P16191655010571521296

`A027596(n+1)-A185284(A000040(n+1))`
-/

namespace A027591.P16191655010571521296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027596 (n + 1) - A185284 (A000040 (n + 1)).toNat

end

end A027591.P16191655010571521296

/-!
# A027592: Sequence satisfies T(a)=a, where T is defined below.

The programs for A027592, there is no canonical definition to state claims against.
-/

/-! ## A027592.P13851320668609302054

`A007209(n+1)-A124761(A156953(n))`
-/

namespace A027592.P13851320668609302054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007209 (n + 1) - A124761 (A156953 n).toNat

end

end A027592.P13851320668609302054

/-! ## A027592.P231562475103212867

`A112318(A025488(n))`
-/

namespace A027592.P231562475103212867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112318 (A025488 n).toNat

end

end A027592.P231562475103212867

/-! ## A027592.P3018185304147195285

`A394247(A142964(n))`
-/

namespace A027592.P3018185304147195285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394247 (A142964 n).toNat

end

end A027592.P3018185304147195285

/-! ## A027592.P8018692007010466072

`A328806(A259451(n))`
-/

namespace A027592.P8018692007010466072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328806 (A259451 n).toNat

end

end A027592.P8018692007010466072

/-!
# A027593: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027593, there is no canonical definition to state claims against.
-/

/-! ## A027593.P17876318834458768342

`A185284(∑[A152830(n+3)])+A007211(n+1)`
-/

namespace A027593.P17876318834458768342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152830 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A007211 (n + 1)

end

end A027593.P17876318834458768342

/-! ## A027593.P1096080557786495569

`A185284(∑[A152830(n+3)])+A130900(n+1)`
-/

namespace A027593.P1096080557786495569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152830 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A130900 (n + 1)

end

end A027593.P1096080557786495569

/-! ## A027593.P9778862319923286037

`A107846(A063759(n))+A007211(n+1)`
-/

namespace A027593.P9778862319923286037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A063759 n).toNat + A007211 (n + 1)

end

end A027593.P9778862319923286037

/-! ## A027593.P3861422263317443038

`A130900(n+1)+A107846(A063759(n))`
-/

namespace A027593.P3861422263317443038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130900 (n + 1) + A107846 (A063759 n).toNat

end

end A027593.P3861422263317443038

/-! ## A027593.P6895636297830033119

`or(A007211(n+1), A185284(A157189(n+1)))`
-/

namespace A027593.P6895636297830033119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007211 (n + 1)) (A185284 (A157189 (n + 1)).toNat)

end

end A027593.P6895636297830033119

/-!
# A027594: Sequence satisfies T^2(a)=a, where T is defined below.

The programs for A027594, there is no canonical definition to state claims against.
-/

/-! ## A027594.P8716603239576862107

`A060384(∑[A345251(n+1)+2])`
-/

namespace A027594.P8716603239576862107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345251 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027594.P8716603239576862107

/-! ## A027594.P11797741155593022397

`A105224(∑[A001248(n+1)+2^n])`
-/

namespace A027594.P11797741155593022397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105224 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027594.P11797741155593022397

/-! ## A027594.P5955827051452081156

`A385069(n)+A124766(A000045(n))`
-/

namespace A027594.P5955827051452081156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385069 n + A124766 (A000045 n).toNat

end

end A027594.P5955827051452081156

/-!
# A027597: Sequence satisfies T(a)=a, where T is defined below.

The programs for A027597, there is no canonical definition to state claims against.
-/

/-! ## A027597.P6917201671491717293

`A320278(A320247(2*(n+2))+A320240(3*n))`
-/

namespace A027597.P6917201671491717293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320278 (A320247 (2 * (n + 2)) + A320240 (3 * n)).toNat

end

end A027597.P6917201671491717293

/-! ## A027597.P10631385443728221795

`A204553(A328535(n))`
-/

namespace A027597.P10631385443728221795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204553 (A328535 n).toNat

end

end A027597.P10631385443728221795

/-! ## A027597.P17793624240895434271

`A000006(A131752(n+1)+A000700(n))`
-/

namespace A027597.P17793624240895434271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A131752 (n + 1) + A000700 n).toNat

end

end A027597.P17793624240895434271

/-! ## A027597.P1865023659714088847

`A074279(A336866(3*n)+A320036(n+1))`
-/

namespace A027597.P1865023659714088847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074279 (A336866 (3 * n) + A320036 (n + 1)).toNat

end

end A027597.P1865023659714088847

/-! ## A027597.P9659988876001735934

`A204551(A052413(3*(n+1))*A053282(3*n+2))`
-/

namespace A027597.P9659988876001735934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204551 (A052413 (3 * (n + 1)) * A053282 (3 * n + 2)).toNat

end

end A027597.P9659988876001735934

/-!
# A027598: Numbers k such that the set of prime divisors of k is equal to the set of prime divisors of sigma(k).

The programs for A027598, there is no canonical definition to state claims against.
-/

/-! ## A027598.P2257377885525238058

`∩[A145551(n+1), A175200(n+1)]`
-/

namespace A027598.P2257377885525238058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145551 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175200 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027598.P2257377885525238058

/-! ## A027598.P12577278441357864177

`∩[A105402(n+1), A175200(n+1)]`
-/

namespace A027598.P12577278441357864177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175200 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027598.P12577278441357864177

/-! ## A027598.P1374647578180333282

`∩[A105402(n+1), A387158(n+1)]`
-/

namespace A027598.P1374647578180333282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027598.P1374647578180333282

/-! ## A027598.P15773525988660502323

`∩[A145551(n+1), A387158(n+1)]`
-/

namespace A027598.P15773525988660502323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145551 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027598.P15773525988660502323

/-!
# A027599: a(n) = 3*n^2 - 7*n + 6.

The programs for A027599, the canonical program `A027599.P5595518887014988632` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027599 has offset 0).

The definition of A027599 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n²-7*n+6` (program `A027599.P5595518887014988632`, by `A027599.P5595518887014988632.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027599.P738083269994545808

`ogf((6-16x+16x^2)/(1-3x+3x^2-x^3))`
-/

namespace A027599.P738083269994545808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -16, 16] [1, -3, 3, -1] n

end

end A027599.P738083269994545808

namespace A027599

/-- `ogf((6-16x+16x^2)/(1-3x+3x^2-x^3))` -/
def P738083269994545808.Spec : Prop :=
  ∀ n, P738083269994545808.a n = A027599 n

/-- Found by the tactic `generating_function`. -/
theorem P738083269994545808.correct : P738083269994545808.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027599, Nat.add_sub_cancel, A027599.P738083269994545808.a, A027599.P5595518887014988632.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027599

/-! ## A027599.P10300203220603702158

`((6*n-7)²+23)/12`
-/

namespace A027599.P10300203220603702158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((6 * n : ℤ) - 7) ^ 2 + 23 : ℚ) / 12

end

end A027599.P10300203220603702158

namespace A027599

/-- `((6*n-7)²+23)/12` -/
def P10300203220603702158.Spec : Prop :=
  ∀ n, P10300203220603702158.a n = (A027599 n : ℚ)

/-- Found by the tactic `unfold_ring`. -/
theorem P10300203220603702158.correct : P10300203220603702158.Spec := by
  intro n
  simp only [A027599, Nat.add_sub_cancel, A027599.P10300203220603702158.a, A027599.P5595518887014988632.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A027599

/-! ## A027599.P5595518887014988632

`3*n²-7*n+6`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027599

/-- `3*n²-7*n+6` -/
def P5595518887014988632.Spec : Prop :=
  ∀ n, P5595518887014988632.a n = A027599 n

theorem P5595518887014988632.correct : P5595518887014988632.Spec := by
  intro n
  simp only [A027599]

end A027599

/-! ## A027599.P1454900552264615278

`a(n-1)+6*n-10` with `a(0)=6`
-/

namespace A027599.P1454900552264615278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) + (6 * n : ℤ) - 10

end

end A027599.P1454900552264615278

namespace A027599

/-- `a(n-1)+6*n-10` -/
def P1454900552264615278.Spec : Prop :=
  ∀ n, P1454900552264615278.a n = A027599 n

/-- Found by the tactic `induction_first_order`. -/
theorem P1454900552264615278.correct : P1454900552264615278.Spec := by
  intro n
  induction n with
  | zero => simp [A027599, A027599.P1454900552264615278.a, A027599.P5595518887014988632.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A027599, Nat.add_sub_cancel, A027599.P1454900552264615278.a, A027599.P5595518887014988632.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A027599

/-! ## A027599.P10808189689570037856

`∑[6+a(n-1)]` with `a(0)=6, a(1)=-4`
-/

namespace A027599.P10808189689570037856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, -4] fun n f1 =>
  6 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027599.P10808189689570037856

namespace A027599

/-- `∑[6+a(n-1)]` -/
def P10808189689570037856.Spec : Prop :=
  ∀ n, P10808189689570037856.a n = A027599 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10808189689570037856.correct : P10808189689570037856.Spec := by
  sequence_tactic Tactics.keepers_merged [A027599] [A027599.P10808189689570037856.f1, A027599.P10808189689570037856.a, A027599.P5595518887014988632.a] []

end A027599

/-! ## A027599.P3199707360690704313

`16-∑[a(n-1)-6]` with `a(0)=10`
-/

namespace A027599.P3199707360690704313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027599.P3199707360690704313

namespace A027599

/-- `16-∑[a(n-1)-6]` -/
def P3199707360690704313.Spec : Prop :=
  ∀ n, P3199707360690704313.a n = A027599 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3199707360690704313.correct : P3199707360690704313.Spec := by
  sequence_tactic Tactics.keepers_merged [A027599] [A027599.P3199707360690704313.f1, A027599.P3199707360690704313.a, A027599.P5595518887014988632.a] []

end A027599

/-! ## A027599.P14321463376041836531

`Δ[(n-1)*or(2, (2-n)²)]`
-/

namespace A027599.P14321463376041836531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * Int.lor 2 ((2 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027599.P14321463376041836531

namespace A027599

/-- `Δ[(n-1)*or(2, (2-n)²)]` -/
def P14321463376041836531.Spec : Prop :=
  ∀ n, P14321463376041836531.a n = A027599 n

end A027599

/-! ## A027599.P10934976814430292425

`Δ[(n-1)*xor(2, (2-n)²)]`
-/

namespace A027599.P10934976814430292425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * Int.xor 2 ((2 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027599.P10934976814430292425

namespace A027599

/-- `Δ[(n-1)*xor(2, (2-n)²)]` -/
def P10934976814430292425.Spec : Prop :=
  ∀ n, P10934976814430292425.a n = A027599 n

end A027599

/-! ## A027599.P12411755616822681072

`lcm(2, 3*(1-n)²-(n-3))`
-/

namespace A027599.P12411755616822681072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (3 * (1 - (n : ℤ)) ^ 2 - ((n : ℤ) - 3))

end

end A027599.P12411755616822681072

namespace A027599

/-- `lcm(2, 3*(1-n)²-(n-3))` -/
def P12411755616822681072.Spec : Prop :=
  ∀ n, (P12411755616822681072.a n : ℤ) = A027599 n

end A027599

/-! ## A027599.P11920103326215439700

`xor(1, Δ[(n-2)^3]+2*n)`
-/

namespace A027599.P11920103326215439700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f1 (n + 1) - f1 n + (2 * n : ℤ))

end

end A027599.P11920103326215439700

namespace A027599

/-- `xor(1, Δ[(n-2)^3]+2*n)` -/
def P11920103326215439700.Spec : Prop :=
  ∀ n, P11920103326215439700.a n = A027599 n

end A027599

/-! ## A027599.P5414580557112231094

`Δ[(lcm(n-1, n-2)+2)*(n-2)]`
-/

namespace A027599.P5414580557112231094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm ((n : ℤ) - 1) ((n : ℤ) - 2) + 2 : ℤ) * ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027599.P5414580557112231094

namespace A027599

/-- `Δ[(lcm(n-1, n-2)+2)*(n-2)]` -/
def P5414580557112231094.Spec : Prop :=
  ∀ n, P5414580557112231094.a n = A027599 n

end A027599

/-! ## A027599.P16139463945614815972

`2*(A255843(n)-A052905(n))`
-/

namespace A027599.P16139463945614815972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A255843 n - A052905 n)

end

end A027599.P16139463945614815972

namespace A027599

/-- `2*(A255843(n)-A052905(n))` -/
def P16139463945614815972.Spec : Prop :=
  ∀ n, P16139463945614815972.a n = A027599 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16139463945614815972.correct : P16139463945614815972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027599] [A027599.P16139463945614815972.a, A027599.P5595518887014988632.a] [A052905, A052905.P4963333039952962522.a, A255843, A255843.P3680005169566530454.a]

end A027599

/-! ## A027599.P3363669386488955307

`2*(A045943(n+1)-8*n)`
-/

namespace A027599.P3363669386488955307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A045943 (n + 1) - (8 * n : ℤ))

end

end A027599.P3363669386488955307

namespace A027599

/-- `2*(A045943(n+1)-8*n)` -/
def P3363669386488955307.Spec : Prop :=
  ∀ n, P3363669386488955307.a n = A027599 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3363669386488955307.correct : P3363669386488955307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027599] [A027599.P3363669386488955307.a, A027599.P5595518887014988632.a] [A045943, A045943.P17051650107671239344.a]

end A027599

