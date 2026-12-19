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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C043
import Seq.B000.C045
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
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A366307: Powerful numbers that are products of "Fermi-Dirac primes" (A050376) that are powers of primes with exponents that are powers of 4.

The programs for A366307, the canonical program `A366307.P6341012337834865551` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366307 has offset 1).

The definition of A366307 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A366242, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366307.P6341012337834865551

`A366242(n+1)^4`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A366307

/-- `A366242(n+1)^4` -/
def P6341012337834865551.Spec : Prop :=
  ∀ n, P6341012337834865551.a n = A366307 (n + 1)

theorem P6341012337834865551.correct : P6341012337834865551.Spec := by
  intro n
  simp only [A366307, Nat.add_sub_cancel]

end A366307

/-! ## A366307.P6801785351808427682

`A000583(A366242(n+1))`
-/

namespace A366307.P6801785351808427682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (A366242 (n + 1)).toNat

end

end A366307.P6801785351808427682

namespace A366307

/-- `A000583(A366242(n+1))` -/
def P6801785351808427682.Spec : Prop :=
  ∀ n, P6801785351808427682.a n = A366307 (n + 1)

end A366307

/-! ## A366307.P4606427842973382109

`A366243(1+n)²`
-/

namespace A366307.P4606427842973382109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366243 (1 + n) ^ 2

end

end A366307.P4606427842973382109

namespace A366307

/-- `A366243(1+n)²` -/
def P4606427842973382109.Spec : Prop :=
  ∀ n, P4606427842973382109.a n = A366307 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4606427842973382109.correct : P4606427842973382109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A366307] [A366307.P4606427842973382109.a, A366307.P6341012337834865551.a] [A366242, A366242.P8161938655400141540.f1, A366242.P8161938655400141540.a, A366243, A366243.P9736104744932713100.a, A144972, A144972.P15925471554680666026.f1, A144972.P15925471554680666026.a, A353519, A353519.P6983840421202540414.a, A015052, A015052.P7462831031410711660.a, A073353, A073353.P4516188460080726977.a, A219009, A219009.P4084313568037727888.f1, A219009.P4084313568037727888.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A053164, A053164.P6072530198200345480.a, A053166, A053166.P13162475752144618048.a, A063775, A063775.P4217061199488976379.a]

end A366307

/-! ## A366307.P4912077268915551005

`A366243(n+1)^2`
-/

namespace A366307.P4912077268915551005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366243 (n + 1) ^ 2

end

end A366307.P4912077268915551005

namespace A366307

/-- `A366243(n+1)^2` -/
def P4912077268915551005.Spec : Prop :=
  ∀ n, P4912077268915551005.a n = A366307 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4912077268915551005.correct : P4912077268915551005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A366307] [A366307.P4912077268915551005.a, A366307.P6341012337834865551.a] [A366242, A366242.P8161938655400141540.f1, A366242.P8161938655400141540.a, A366243, A366243.P9736104744932713100.a, A144972, A144972.P15925471554680666026.f1, A144972.P15925471554680666026.a, A353519, A353519.P6983840421202540414.a, A015052, A015052.P7462831031410711660.a, A073353, A073353.P4516188460080726977.a, A219009, A219009.P4084313568037727888.f1, A219009.P4084313568037727888.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A053164, A053164.P6072530198200345480.a, A053166, A053166.P13162475752144618048.a, A063775, A063775.P4217061199488976379.a]

end A366307

/-! ## A366307.P17677891165120819509

`A366242(n+1)*A366242(n+1)*A366243(n+1)`
-/

namespace A366307.P17677891165120819509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366242 (n + 1) * A366242 (n + 1) * A366243 (n + 1)

end

end A366307.P17677891165120819509

namespace A366307

/-- `A366242(n+1)*A366242(n+1)*A366243(n+1)` -/
def P17677891165120819509.Spec : Prop :=
  ∀ n, P17677891165120819509.a n = A366307 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17677891165120819509.correct : P17677891165120819509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A366307] [A366307.P17677891165120819509.a, A366307.P6341012337834865551.a] [A366242, A366242.P8161938655400141540.f1, A366242.P8161938655400141540.a, A366243, A366243.P9736104744932713100.a, A144972, A144972.P15925471554680666026.f1, A144972.P15925471554680666026.a, A353519, A353519.P6983840421202540414.a, A015052, A015052.P7462831031410711660.a, A073353, A073353.P4516188460080726977.a, A219009, A219009.P4084313568037727888.f1, A219009.P4084313568037727888.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A053164, A053164.P6072530198200345480.a, A053166, A053166.P13162475752144618048.a, A063775, A063775.P4217061199488976379.a]

end A366307

/-! ## A366307.P15185040174390826255

`record[A366244(n+1)^4]`
-/

namespace A366307.P15185040174390826255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366244 (n + 1) ^ 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A366307.P15185040174390826255

namespace A366307

/-- `record[A366244(n+1)^4]` -/
def P15185040174390826255.Spec : Prop :=
  ∀ n, P15185040174390826255.a n = A366307 (n + 1)

end A366307

/-! ## A366307.P17132334873388217266

`record[(n+1)^(2/A366309(n+1)+2)]`
-/

namespace A366307.P17132334873388217266
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (2 / (A366309 (n + 1) : ℚ) + 2 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A366307.P17132334873388217266

namespace A366307

/-- `record[(n+1)^(2/A366309(n+1)+2)]` -/
def P17132334873388217266.Spec : Prop :=
  ∀ n, P17132334873388217266.a n = (A366307 (n + 1) : ℝ)

end A366307

/-! ## A366307.P6966524189102491334

`A008833(A366242(n+1)²)²`
-/

namespace A366307.P6966524189102491334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A366242 (n + 1) ^ 2).toNat ^ 2

end

end A366307.P6966524189102491334

namespace A366307

/-- `A008833(A366242(n+1)²)²` -/
def P6966524189102491334.Spec : Prop :=
  ∀ n, P6966524189102491334.a n = A366307 (n + 1)

end A366307

/-! ## A366307.P4357418932344538213

`record[A366245(n+1)²]`
-/

namespace A366307.P4357418932344538213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366245 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A366307.P4357418932344538213

namespace A366307

/-- `record[A366245(n+1)²]` -/
def P4357418932344538213.Spec : Prop :=
  ∀ n, P4357418932344538213.a n = A366307 (n + 1)

end A366307

/-! ## A366307.P2780507971802615997

`A000290(A366243(n+1))`
-/

namespace A366307.P2780507971802615997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A366243 (n + 1)).toNat

end

end A366307.P2780507971802615997

namespace A366307

/-- `A000290(A366243(n+1))` -/
def P2780507971802615997.Spec : Prop :=
  ∀ n, P2780507971802615997.a n = A366307 (n + 1)

end A366307

/-!
# A366308: The number of infinitary divisors of n that are terms of A366242.

The programs for A366308, the canonical program `A366308.P7657093434936862615` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366308 has offset 1).

The definition of A366308 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A366246, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366308.P7657093434936862615

`2^A366246(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A366308

/-- `2^A366246(n+1)` -/
def P7657093434936862615.Spec : Prop :=
  ∀ n, P7657093434936862615.a n = (A366308 (n + 1) : ℚ)

end A366308

/-! ## A366308.P17537422476369658274

`A037445(A366244(n+1))`
-/

namespace A366308.P17537422476369658274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A366244 (n + 1)).toNat

end

end A366308.P17537422476369658274

namespace A366308

/-- `A037445(A366244(n+1))` -/
def P17537422476369658274.Spec : Prop :=
  ∀ n, P17537422476369658274.a n = A366308 (n + 1)

end A366308

/-! ## A366308.P12553157296341492140

`A037445(n+1)/A366309(n+1)`
-/

namespace A366308.P12553157296341492140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037445 (n + 1) : ℚ) / (A366309 (n + 1) : ℚ)

end

end A366308.P12553157296341492140

namespace A366308

/-- `A037445(n+1)/A366309(n+1)` -/
def P12553157296341492140.Spec : Prop :=
  ∀ n, P12553157296341492140.a n = (A366308 (n + 1) : ℚ)

end A366308

/-! ## A366308.P5788126613872637844

`2^∑{e}[n+1, and(5, #)%3]`
-/

namespace A366308.P5788126613872637844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.land 5 (Nat.factorization (f1 n) p) % 3)

end

end A366308.P5788126613872637844

namespace A366308

/-- `2^∑{e}[n+1, and(5, #)%3]` -/
def P5788126613872637844.Spec : Prop :=
  ∀ n, (P5788126613872637844.a n : ℤ) = A366308 (n + 1)

end A366308

/-! ## A366308.P4576872170400469970

`A366309(A278254(n+1))`
-/

namespace A366308.P4576872170400469970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366309 (A278254 (n + 1)).toNat

end

end A366308.P4576872170400469970

namespace A366308

/-- `A366309(A278254(n+1))` -/
def P4576872170400469970.Spec : Prop :=
  ∀ n, P4576872170400469970.a n = A366308 (n + 1)

end A366308

/-! ## A366308.P10378100684477803365

`A286324(A322483(A293185(A368977(n+1))))`
-/

namespace A366308.P10378100684477803365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (A322483 (A293185 (A368977 (n + 1)).toNat).toNat).toNat

end

end A366308.P10378100684477803365

namespace A366308

/-- `A286324(A322483(A293185(A368977(n+1))))` -/
def P10378100684477803365.Spec : Prop :=
  ∀ n, P10378100684477803365.a n = A366308 (n + 1)

end A366308

/-! ## A366308.P1925664423084486325

`A366309((n+1)²)`
-/

namespace A366308.P1925664423084486325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366309 ((n + 1) ^ 2)

end

end A366308.P1925664423084486325

namespace A366308

/-- `A366309((n+1)²)` -/
def P1925664423084486325.Spec : Prop :=
  ∀ n, P1925664423084486325.a n = A366308 (n + 1)

end A366308

/-! ## A366308.P7745841396371781933

`2^A366247((n+1)²)`
-/

namespace A366308.P7745841396371781933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A366247 ((n + 1) ^ 2) : ℤ)

end

end A366308.P7745841396371781933

namespace A366308

/-- `2^A366247((n+1)²)` -/
def P7745841396371781933.Spec : Prop :=
  ∀ n, P7745841396371781933.a n = (A366308 (n + 1) : ℚ)

end A366308

/-! ## A366308.P12134363925362282284

`A278908(A011262(n+1))`
-/

namespace A366308.P12134363925362282284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278908 (A011262 (n + 1)).toNat

end

end A366308.P12134363925362282284

namespace A366308

/-- `A278908(A011262(n+1))` -/
def P12134363925362282284.Spec : Prop :=
  ∀ n, P12134363925362282284.a n = A366308 (n + 1)

end A366308

/-!
# A366309: The number of infinitary divisors of n that are terms of A366243.

The programs for A366309, the canonical program `A366309.P14240225199999852292` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366309 has offset 1).

The definition of A366309 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A366247, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366309.P14240225199999852292

`2^A366247(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A366309

/-- `2^A366247(n+1)` -/
def P14240225199999852292.Spec : Prop :=
  ∀ n, P14240225199999852292.a n = (A366309 (n + 1) : ℚ)

end A366309

/-! ## A366309.P8152727384847609088

`A037445(A366245(n+1))`
-/

namespace A366309.P8152727384847609088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037445 (A366245 (n + 1)).toNat

end

end A366309.P8152727384847609088

namespace A366309

/-- `A037445(A366245(n+1))` -/
def P8152727384847609088.Spec : Prop :=
  ∀ n, P8152727384847609088.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P14788036032579121280

`A037445(n+1)/A366308(n+1)`
-/

namespace A366309.P14788036032579121280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037445 (n + 1) : ℚ) / (A366308 (n + 1) : ℚ)

end

end A366309.P14788036032579121280

namespace A366309

/-- `A037445(n+1)/A366308(n+1)` -/
def P14788036032579121280.Spec : Prop :=
  ∀ n, P14788036032579121280.a n = (A366309 (n + 1) : ℚ)

end A366309

/-! ## A366309.P7946209212192871366

`A078978(A112624(n+1))`
-/

namespace A366309.P7946209212192871366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078978 (A112624 (n + 1)).toNat

end

end A366309.P7946209212192871366

namespace A366309

/-- `A078978(A112624(n+1))` -/
def P7946209212192871366.Spec : Prop :=
  ∀ n, P7946209212192871366.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P4293646557390878817

`gcd(A007425(n+1), A071044(A116882(n+1)))`
-/

namespace A366309.P4293646557390878817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007425 (n + 1)) (A071044 (A116882 (n + 1)).toNat)

end

end A366309.P4293646557390878817

namespace A366309

/-- `gcd(A007425(n+1), A071044(A116882(n+1)))` -/
def P4293646557390878817.Spec : Prop :=
  ∀ n, (P4293646557390878817.a n : ℤ) = A366309 (n + 1)

end A366309

/-! ## A366309.P9196288593443662169

`A365333(A335324(n+1)²)`
-/

namespace A366309.P9196288593443662169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365333 (A335324 (n + 1) ^ 2).toNat

end

end A366309.P9196288593443662169

namespace A366309

/-- `A365333(A335324(n+1)²)` -/
def P9196288593443662169.Spec : Prop :=
  ∀ n, P9196288593443662169.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P7851118838197684117

`A366308(A335324(n+1)²)`
-/

namespace A366309.P7851118838197684117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366308 (A335324 (n + 1) ^ 2).toNat

end

end A366309.P7851118838197684117

namespace A366309

/-- `A366308(A335324(n+1)²)` -/
def P7851118838197684117.Spec : Prop :=
  ∀ n, P7851118838197684117.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P15769241656535162194

`A392451(A366245(n+1)²)`
-/

namespace A366309.P15769241656535162194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392451 (A366245 (n + 1) ^ 2).toNat

end

end A366309.P15769241656535162194

namespace A366309

/-- `A392451(A366245(n+1)²)` -/
def P15769241656535162194.Spec : Prop :=
  ∀ n, P15769241656535162194.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P3425844380559798821

`A366308((n+1)²)`
-/

namespace A366309.P3425844380559798821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366308 ((n + 1) ^ 2)

end

end A366309.P3425844380559798821

namespace A366309

/-- `A366308((n+1)²)` -/
def P3425844380559798821.Spec : Prop :=
  ∀ n, P3425844380559798821.a n = A366309 (n + 1)

end A366309

/-! ## A366309.P1993426147260602124

`2^A366246((n+1)²)`
-/

namespace A366309.P1993426147260602124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A366246 ((n + 1) ^ 2) : ℤ)

end

end A366309.P1993426147260602124

namespace A366309

/-- `2^A366246((n+1)²)` -/
def P1993426147260602124.Spec : Prop :=
  ∀ n, P1993426147260602124.a n = (A366309 (n + 1) : ℚ)

end A366309

/-! ## A366309.P1808894464678061952

`A063775(A053165(n+1)²)`
-/

namespace A366309.P1808894464678061952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063775 (A053165 (n + 1) ^ 2).toNat

end

end A366309.P1808894464678061952

namespace A366309

/-- `A063775(A053165(n+1)²)` -/
def P1808894464678061952.Spec : Prop :=
  ∀ n, P1808894464678061952.a n = A366309 (n + 1)

end A366309

/-!
# A366310: First of a sequence of exactly n consecutive primes whose squares have the same last digit.

The programs for A366310, there is no canonical definition to state claims against.
-/

/-! ## A366310.P3452429145660369398

`A119570(A050532(n))`
-/

namespace A366310.P3452429145660369398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119570 (A050532 n).toNat

end

end A366310.P3452429145660369398

/-!
# A366314: a(n) = a(n-1) + 3*a(n-2) + 9*a(n-3) with a(0)=0, a(1)=1, a(2)=4.

The programs for A366314, the canonical program `A366314.P1446963717835803063` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366314 has offset 0).

The definition of A366314 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)+9*a(n-3)` (program `A366314.P1446963717835803063`, by `A366314.P1446963717835803063.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A366314.P10884332832779070503

`ogf((x+3x^2)/(1-x-3x^2-9x^3))`
-/

namespace A366314.P10884332832779070503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3] [1, -1, -3, -9] n

end

end A366314.P10884332832779070503

namespace A366314

/-- `ogf((x+3x^2)/(1-x-3x^2-9x^3))` -/
def P10884332832779070503.Spec : Prop :=
  ∀ n, P10884332832779070503.a n = A366314 n

/-- Found by the tactic `generating_function`. -/
theorem P10884332832779070503.correct : P10884332832779070503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A366314, Nat.add_sub_cancel, A366314.P10884332832779070503.a, A366314.P1446963717835803063.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A366314

/-! ## A366314.P1446963717835803063

`a(n-1)+3*a(n-2)+9*a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A366314

/-- `a(n-1)+3*a(n-2)+9*a(n-3)` -/
def P1446963717835803063.Spec : Prop :=
  ∀ n, (P1446963717835803063.a n : ℤ) = A366314 n

theorem P1446963717835803063.correct : P1446963717835803063.Spec := by
  intro n
  simp only [A366314]

end A366314

/-! ## A366314.P4820280122488142206

`Δ[A103770(n)/3]`
-/

namespace A366314.P4820280122488142206
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103770 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A366314.P4820280122488142206

namespace A366314

/-- `Δ[A103770(n)/3]` -/
def P4820280122488142206.Spec : Prop :=
  ∀ n, P4820280122488142206.a n = (A366314 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4820280122488142206.correct : P4820280122488142206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A366314] [A366314.P4820280122488142206.f1, A366314.P4820280122488142206.a, A366314.P1446963717835803063.a] [A103770, A103770.P8714366380047556397.a]

end A366314

/-! ## A366314.P16729039819055413309

`A288834(n+1)%A248088(n)`
-/

namespace A366314.P16729039819055413309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288834 (n + 1)) (A248088 n)

end

end A366314.P16729039819055413309

namespace A366314

/-- `A288834(n+1)%A248088(n)` -/
def P16729039819055413309.Spec : Prop :=
  ∀ n, P16729039819055413309.a n = A366314 n

end A366314

/-! ## A366314.P4811118077049837654

`A255588(Δ[A103770(n)])`
-/

namespace A366314.P4811118077049837654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (f1 (n + 1) - f1 n).toNat

end

end A366314.P4811118077049837654

namespace A366314

/-- `A255588(Δ[A103770(n)])` -/
def P4811118077049837654.Spec : Prop :=
  ∀ n, P4811118077049837654.a n = A366314 n

end A366314

/-!
# A366317: Number of unordered pairs of strict integer partitions of n.

The programs for A366317, there is no canonical definition to state claims against.
-/

/-! ## A366317.P451241625405596700

`A000217(A000009(n))`
-/

namespace A366317.P451241625405596700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000009 n).toNat

end

end A366317.P451241625405596700

/-! ## A366317.P8867502349050449952

`A366132(n)+A000009(n)`
-/

namespace A366317.P8867502349050449952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366132 n + A000009 n

end

end A366317.P8867502349050449952

/-! ## A366317.P11980074782947084934

`A304990(n)-A366132(n)`
-/

namespace A366317.P11980074782947084934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304990 n - A366132 n

end

end A366317.P11980074782947084934

/-! ## A366317.P6738184986981515160

`C(1+A000009(n), 2)`
-/

namespace A366317.P6738184986981515160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A000009 n).toNat 2

end

end A366317.P6738184986981515160

/-! ## A366317.P18019250829551943772

`C(A111133(n)+2, 2)`
-/

namespace A366317.P18019250829551943772
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A111133 n + 2).toNat 2

end

end A366317.P18019250829551943772

/-! ## A366317.P13862194283041796662

`C(A052839(n), A040000(n))`
-/

namespace A366317.P13862194283041796662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A052839 n).toNat (A040000 n).toNat

end

end A366317.P13862194283041796662

/-! ## A366317.P11494463862411592387

`C(A052839(n), A111133(n))`
-/

namespace A366317.P11494463862411592387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A052839 n).toNat (A111133 n).toNat

end

end A366317.P11494463862411592387

/-! ## A366317.P3626946453325905505

`A265508(n)+A265506(n)`
-/

namespace A366317.P3626946453325905505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265508 n + A265506 n

end

end A366317.P3626946453325905505

/-! ## A366317.P3766940762838025093

`A179865(A052839(n))`
-/

namespace A366317.P3766940762838025093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179865 (A052839 n).toNat

end

end A366317.P3766940762838025093

/-! ## A366317.P17141406920839839409

`A161680(A000009(n)+1)`
-/

namespace A366317.P17141406920839839409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A000009 n + 1).toNat

end

end A366317.P17141406920839839409

/-!
# A366318: Heinz numbers of integer partitions that are of length 2 or begin with n/2, where n is the sum of all parts.

The programs for A366318, there is no canonical definition to state claims against.
-/

/-! ## A366318.P15395676936080296702

`∪[A001358(n+1), A344415(n+1)]`
-/

namespace A366318.P15395676936080296702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366318.P15395676936080296702

/-! ## A366318.P10574411579007459273

`∪[A006881(n+1), A344415(n+1)]`
-/

namespace A366318.P10574411579007459273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366318.P10574411579007459273

/-! ## A366318.P7706034364724074877

`∪[A344415(n+1), A350486(n+1)]`
-/

namespace A366318.P7706034364724074877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350486 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366318.P7706034364724074877

/-! ## A366318.P66785656081573361

`∪[A001358(A187829(n+1)), A268328(3*n+5)]`
-/

namespace A366318.P66785656081573361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (A187829 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268328 (3 * n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366318.P66785656081573361

/-! ## A366318.P16708811327018952865

`lt[A302129(A003415(n)), A327766(n)]`
-/

namespace A366318.P16708811327018952865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302129 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A366318.P16708811327018952865

/-!
# A366319: Numbers k such that the sum of prime indices of k is not twice the maximum prime index of k, meaning A056239(k) != 2 * A061395(k).

The programs for A366319, there is no canonical definition to state claims against.
-/

/-! ## A366319.P10504896596956709618

`comp[A344415(1+n)-1]+1`
-/

namespace A366319.P10504896596956709618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344415 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A366319.P10504896596956709618

/-! ## A366319.P14318138226514335187

`comp[∑{p}[n+1, #^val(n+1, #)]*A353832(n+1)]`
-/

namespace A366319.P14318138226514335187
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) * A353832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A366319.P14318138226514335187

/-! ## A366319.P16223633654160218358

`∪[A300063(n+1), A366321(n)]`
-/

namespace A366319.P16223633654160218358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366321 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P16223633654160218358

/-! ## A366319.P14740629662832277980

`∪[A371731(n+1), A313922(n)]`
-/

namespace A366319.P14740629662832277980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313922 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P14740629662832277980

/-! ## A366319.P15045594886834560674

`∪[A371731(n+1), A315329(n)]`
-/

namespace A366319.P15045594886834560674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315329 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P15045594886834560674

/-! ## A366319.P490597666993092174

`∪[A371731(n+1), A366321(n)]`
-/

namespace A366319.P490597666993092174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366321 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P490597666993092174

/-! ## A366319.P7225119265144416816

`∪[A090081(n+1), A321453(n+1)]`
-/

namespace A366319.P7225119265144416816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P7225119265144416816

/-! ## A366319.P3976654345158045019

`∪[A137845(n+1), A321453(n+1)]`
-/

namespace A366319.P3976654345158045019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321453 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P3976654345158045019

/-! ## A366319.P10468083953258349458

`∪[A088449(n+1), A371731(n+1)]`
-/

namespace A366319.P10468083953258349458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P10468083953258349458

/-! ## A366319.P4404902035362927719

`∪[A090081(n+1), A371731(n+1)]`
-/

namespace A366319.P4404902035362927719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366319.P4404902035362927719

/-!
# A366321: Numbers m whose prime indices have even sum k such that k/2 is not a prime index of m.

The programs for A366321, there is no canonical definition to state claims against.
-/

/-! ## A366321.P11159692817656114478

`∩[A300061(n+1), A366319(n+1)]`
-/

namespace A366321.P11159692817656114478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A366321.P11159692817656114478

/-!
# A366322: Heinz numbers of integer partitions containing at least one odd part. Numbers divisible by at least one prime of odd index.

The programs for A366322, the canonical program `A366322.P1104271352441691657` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366322 has offset 1).

The definition of A366322 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A366322.P5155129756978111935

`lt[0, A257991(n+1)]+1`
-/

namespace A366322.P5155129756978111935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P5155129756978111935

namespace A366322

/-- `lt[0, A257991(n+1)]+1` -/
def P5155129756978111935.Spec : Prop :=
  ∀ n, (P5155129756978111935.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P1104271352441691657

`lt[0, A344908(1+n)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A366322

/-- `lt[0, A344908(1+n)]+1` -/
def P1104271352441691657.Spec : Prop :=
  ∀ n, (P1104271352441691657.a n : ℤ) = A366322 (n + 1)

theorem P1104271352441691657.correct : P1104271352441691657.Spec := by
  intro n
  simp only [A366322, Nat.add_sub_cancel]

end A366322

/-! ## A366322.P14197243881018520753

`comp[A066207(n+1)-1]+1`
-/

namespace A366322.P14197243881018520753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A366322.P14197243881018520753

namespace A366322

/-- `comp[A066207(n+1)-1]+1` -/
def P14197243881018520753.Spec : Prop :=
  ∀ n, (P14197243881018520753.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P1681759169339538715

`comp[A297002(n+1)-1]+1`
-/

namespace A366322.P1681759169339538715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297002 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A366322.P1681759169339538715

namespace A366322

/-- `comp[A297002(n+1)-1]+1` -/
def P1681759169339538715.Spec : Prop :=
  ∀ n, (P1681759169339538715.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P3871986166450790466

`lt[0, A324966(n+1)]+1`
-/

namespace A366322.P3871986166450790466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324966 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P3871986166450790466

namespace A366322

/-- `lt[0, A324966(n+1)]+1` -/
def P3871986166450790466.Spec : Prop :=
  ∀ n, (P3871986166450790466.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P5019624221321534876

`lt[0, A366528(n+1)]+1`
-/

namespace A366322.P5019624221321534876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366528 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P5019624221321534876

namespace A366322

/-- `lt[0, A366528(n+1)]+1` -/
def P5019624221321534876.Spec : Prop :=
  ∀ n, (P5019624221321534876.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P8108530667676882379

`lt[0, A366725(n+1)]+1`
-/

namespace A366322.P8108530667676882379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366725 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P8108530667676882379

namespace A366322

/-- `lt[0, A366725(n+1)]+1` -/
def P8108530667676882379.Spec : Prop :=
  ∀ n, (P8108530667676882379.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P8642744399654048634

`lt[1, A247503(n+1)]+1`
-/

namespace A366322.P8642744399654048634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P8642744399654048634

namespace A366322

/-- `lt[1, A247503(n+1)]+1` -/
def P8642744399654048634.Spec : Prop :=
  ∀ n, (P8642744399654048634.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P1336341703827381004

`lt[1, A319521(n+1)]+1`
-/

namespace A366322.P1336341703827381004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319521 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A366322.P1336341703827381004

namespace A366322

/-- `lt[1, A319521(n+1)]+1` -/
def P1336341703827381004.Spec : Prop :=
  ∀ n, (P1336341703827381004.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P1792020085262517344

`comp[C(A248101(n+1), n)]`
-/

namespace A366322.P1792020085262517344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A248101 (n + 1)).toNat n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A366322.P1792020085262517344

namespace A366322

/-- `comp[C(A248101(n+1), n)]` -/
def P1792020085262517344.Spec : Prop :=
  ∀ n, (P1792020085262517344.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P17302581017301209682

`lt[2, A247503(A008458(n))]`
-/

namespace A366322.P17302581017301209682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (A008458 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A366322.P17302581017301209682

namespace A366322

/-- `lt[2, A247503(A008458(n))]` -/
def P17302581017301209682.Spec : Prop :=
  ∀ n, (P17302581017301209682.a n : ℤ) = A366322 (n + 1)

end A366322

/-! ## A366322.P9959610638943720273

`∪[A244991(n+1), A366532(n+1)]`
-/

namespace A366322.P9959610638943720273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366532 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A366322.P9959610638943720273

namespace A366322

/-- `∪[A244991(n+1), A366532(n+1)]` -/
def P9959610638943720273.Spec : Prop :=
  ∀ n, (P9959610638943720273.a n : ℤ) = A366322 (n + 1)

end A366322

/-!
# A366323: Numbers k such that (k*3^k - 1)/2 is a prime.

The programs for A366323, there is no canonical definition to state claims against.
-/

/-! ## A366323.P5758784793814542131

`filter[A242274(n+1), A000035(#)]`
-/

namespace A366323.P5758784793814542131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A366323.P5758784793814542131

/-!
# A366327: G.f. satisfies A(x) = (1 + x) * (1 + x/A(x)^3).

The programs for A366327, there is no canonical definition to state claims against.
-/

/-! ## A366327.P3155159118235199897

`∑[A071082(n)]-A126745(A024607(n+1))`
-/

namespace A366327.P3155159118235199897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071082 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A126745 (A024607 (n + 1)).toNat

end

end A366327.P3155159118235199897

/-!
# A366330: Minimal numbers (with respect to division) with no coprime divisor shift.

The programs for A366330, there is no canonical definition to state claims against.
-/

/-! ## A366330.P16650133821873924834

`A003627(n+1)*A374624(A276625(3*n+1))`
-/

namespace A366330.P16650133821873924834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1) * A374624 (A276625 (3 * n + 1)).toNat

end

end A366330.P16650133821873924834

/-! ## A366330.P16086699810626148978

`∩[A288313(n+1), A293654(n+1)]`
-/

namespace A366330.P16086699810626148978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A366330.P16086699810626148978

/-! ## A366330.P537678324933054856

`A003627(n+1)*A122553(A339103(2*n+3))`
-/

namespace A366330.P537678324933054856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1) * A122553 (A339103 (2 * n + 3)).toNat

end

end A366330.P537678324933054856

/-! ## A366330.P5603938923557318695

`record[A020639(3*n+2)*A020639(A045580(n+1))]`
-/

namespace A366330.P5603938923557318695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2) * A020639 (A045580 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A366330.P5603938923557318695

/-! ## A366330.P17412972420339499440

`record[A020639(3*n+2)*A020639(A045590(n+1))]`
-/

namespace A366330.P17412972420339499440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (3 * n + 2) * A020639 (A045590 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A366330.P17412972420339499440

/-!
# A366331: Number of main classes of diagonal Latin squares of order 2n+1 that contain a horizontally semicyclic Latin square.

The programs for A366331, there is no canonical definition to state claims against.
-/

/-! ## A366331.P11543037805668433870

`A366333(n)+A296210(A006204(n+1))`
-/

namespace A366331.P11543037805668433870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366333 n + A296210 (A006204 (n + 1)).toNat

end

end A366331.P11543037805668433870

/-!
# A366334: Number of free (4,2)-polyominoids with n cells.

The programs for A366334, there is no canonical definition to state claims against.
-/

/-! ## A366334.P15420678176652566933

`A387003(∑[C(2, n²)+n])`
-/

namespace A366334.P15420678176652566933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n ^ 2) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387003 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A366334.P15420678176652566933

/-!
# A366335: Number of fixed (4,2)-polyominoids with n cells.

The programs for A366335, there is no canonical definition to state claims against.
-/

/-! ## A366335.P3518225712472351005

`A385715(A020752(n))`
-/

namespace A366335.P3518225712472351005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385715 (A020752 n).toNat

end

end A366335.P3518225712472351005

/-!
# A366336: Number of free (4,3)-polyominoids with n cells.

The programs for A366336, there is no canonical definition to state claims against.
-/

/-! ## A366336.P892977912773840400

`A118764(A020555(n))`
-/

namespace A366336.P892977912773840400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118764 (A020555 n).toNat

end

end A366336.P892977912773840400

/-!
# A366338: Number of free (4,2)-polyominoids with n cells, allowing right-angled (or hard) connections only.

The programs for A366338, there is no canonical definition to state claims against.
-/

/-! ## A366338.P7477471659401031854

`A191921(A334500(2*n+1))`
-/

namespace A366338.P7477471659401031854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191921 (A334500 (2 * n + 1)).toNat

end

end A366338.P7477471659401031854

/-!
# A366340: Number of free (4,3)-polyominoids with n cells, allowing right-angled (or hard) connections only.

The programs for A366340, there is no canonical definition to state claims against.
-/

/-! ## A366340.P3926973405562743312

`A256271(A061602(n)*A374747(n))`
-/

namespace A366340.P3926973405562743312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256271 (A061602 n * A374747 n).toNat

end

end A366340.P3926973405562743312

/-! ## A366340.P7481655008004965536

`xor(A322236(n+1), A325678(A002415(n)))`
-/

namespace A366340.P7481655008004965536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A322236 (n + 1)) (A325678 (A002415 n).toNat)

end

end A366340.P7481655008004965536

/-!
# A366342: a(n) = Product_{k=1..n} Sum_{j=1..k} j^k.

The programs for A366342, there is no canonical definition to state claims against.
-/

/-! ## A366342.P10036144584147312170

`∏[∑{#}[n+1, #^(n+1)]]`
-/

namespace A366342.P10036144584147312170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), k ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A366342.P10036144584147312170

/-! ## A366342.P5003285890613608072

`∏[A031971(1+n)]`
-/

namespace A366342.P5003285890613608072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031971 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A366342.P5003285890613608072

/-! ## A366342.P8027877926270172149

`∏[A215078(∑[n+2])]`
-/

namespace A366342.P8027877926270172149
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215078 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A366342.P8027877926270172149

/-!
# A366343: Numbers k such that every prime power q with q-1 | k-1 is a prime number.

The programs for A366343, there is no canonical definition to state claims against.
-/

/-! ## A366343.P4297041266306394262

`eq[A067513(n+1), A141197(n+1)]+2`
-/

namespace A366343.P4297041266306394262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141197 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A366343.P4297041266306394262

/-! ## A366343.P7682711114423840448

`eq[A060775(2*n+1), A341591(A279789(n))]`
-/

namespace A366343.P7682711114423840448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341591 (A279789 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A366343.P7682711114423840448

/-! ## A366343.P12962859957628302357

`A007494(lt[A340386(3*n+5), A055015(2*n)])`
-/

namespace A366343.P12962859957628302357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340386 (3 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055015 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A366343.P12962859957628302357

/-! ## A366343.P13108517214976507802

`lt[A032759(n+1), A242874(A351831(n+1))]`
-/

namespace A366343.P13108517214976507802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242874 (A351831 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A366343.P13108517214976507802

/-!
# A366344: Irregular triangle T(n, k), n >= 0, k = 1 or 2, read by rows; the n-th row contains two coprime positive integers whose prime factorizations are encoded in the ternary expansion of n (see Comments section for precise definition).

The programs for A366344, there is no canonical definition to state claims against.
-/

/-! ## A366344.P8759894624802738081

`gcd(A001227(A097753(2*n+1)), A209398(2*(n+2)))`
-/

namespace A366344.P8759894624802738081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001227 (A097753 (2 * n + 1)).toNat) (A209398 (2 * (n + 2)))

end

end A366344.P8759894624802738081

/-! ## A366344.P17928330979386666893

`∏{e}[A038547(n+1), A274641(#)]`
-/

namespace A366344.P17928330979386666893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038547 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A274641 (Nat.factorization (f1 n).natAbs p)

end

end A366344.P17928330979386666893

/-! ## A366344.P4855884835181810949

`A175834(A086911(n+1))`
-/

namespace A366344.P4855884835181810949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175834 (A086911 (n + 1)).toNat

end

end A366344.P4855884835181810949

/-! ## A366344.P11303999115851387524

`A059126(A025480(n)%A048054(n+1))`
-/

namespace A366344.P11303999115851387524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059126 (Int.tmod (A025480 n) (A048054 (n + 1))).toNat

end

end A366344.P11303999115851387524

/-! ## A366344.P6005412509227538463

`A050430(A097706(n+1)%A062572(n+1))`
-/

namespace A366344.P6005412509227538463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050430 (Int.tmod (A097706 (n + 1)) (A062572 (n + 1))).toNat

end

end A366344.P6005412509227538463

/-!
# A366346: a(n) = A002070(n) + A036689(n).

The programs for A366346, there is no canonical definition to state claims against.
-/

/-! ## A366346.P14299677763757292677

`A002070(n+1)+A036689(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366346.P14299677763757292677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002070 (n + 1) + A036689 (n + 1)

end

end A366346.P14299677763757292677

/-! ## A366346.P12355723614957842192

`A366362(C(A000040(n+1), 2)+1)`
-/

namespace A366346.P12355723614957842192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366362 (Nat.choose (A000040 (n + 1)).toNat 2 + 1)

end

end A366346.P12355723614957842192

/-! ## A366346.P4219092074841089896

`A001248(n+1)-A376073(n+1)`
-/

namespace A366346.P4219092074841089896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A376073 (n + 1)

end

end A366346.P4219092074841089896

/-! ## A366346.P5961801506059819751

`A000040(n+1)²-A376073(n+1)`
-/

namespace A366346.P5961801506059819751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 - A376073 (n + 1)

end

end A366346.P5961801506059819751

/-! ## A366346.P8850167859600288496

`A002618(sqrt(A001248(n+1)))+A002070(n+1)`
-/

namespace A366346.P8850167859600288496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002618 (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ))).toNat + A002070 (n + 1)

end

end A366346.P8850167859600288496

/-! ## A366346.P9776275370361776138

`A002618(A040976(n+1)+2)+A002070(n+1)`
-/

namespace A366346.P9776275370361776138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002618 (A040976 (n + 1) + 2).toNat + A002070 (n + 1)

end

end A366346.P9776275370361776138

/-! ## A366346.P7822371789805720330

`A002070(n+1)+A000010(A001248(n+1))`
-/

namespace A366346.P7822371789805720330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002070 (n + 1) + A000010 (A001248 (n + 1)).toNat

end

end A366346.P7822371789805720330

/-!
# A366347: a(n) has as many prime factors as the ternary expansion of n has runs of nonzero digits; if the k-th run corresponds to A032924(e) and appears after m-1 0's then the p-adic valuation of a(n) is e (where p corresponds to the m-th prime number).

The programs for A366347, there is no canonical definition to state claims against.
-/

/-! ## A366347.P5453397543800337727

`A332815(A365279(n))`
-/

namespace A366347.P5453397543800337727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332815 (A365279 n).toNat

end

end A366347.P5453397543800337727

/-! ## A366347.P8698032932560607968

`A005940(A365279(n)+1)`
-/

namespace A366347.P8698032932560607968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A365279 n + 1).toNat

end

end A366347.P8698032932560607968

/-! ## A366347.P13866155379601945452

`A122111(∑[A353392(n)!])`
-/

namespace A366347.P13866155379601945452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A353392 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A366347.P13866155379601945452

/-! ## A366347.P11392200054599629349

`A243052(∑[A339163(n)!])`
-/

namespace A366347.P11392200054599629349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A339163 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243052 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A366347.P11392200054599629349

/-!
# A366348: Inverse to A366347.

The programs for A366348, there is no canonical definition to state claims against.
-/

/-! ## A366348.P753406533369118412

`A365278(A156552(n+1))`
-/

namespace A366348.P753406533369118412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365278 (A156552 (n + 1)).toNat

end

end A366348.P753406533369118412

/-!
# A366352: Lesser of 2 successive primes (k, k+4) sandwiching 3 consecutive nonsquarefree numbers.

The programs for A366352, there is no canonical definition to state claims against.
-/

/-! ## A366352.P8137685669248730336

`filter[A061400(n+1), A070563(#)]`
-/

namespace A366352.P8137685669248730336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A070563 (f1 j).toNat = 1) n)

end

end A366352.P8137685669248730336

/-! ## A366352.P9366373163035260704

`filter[A061400(n+1), A319691(#)]`
-/

namespace A366352.P9366373163035260704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319691 (f1 j).toNat = 1) n)

end

end A366352.P9366373163035260704

/-! ## A366352.P12985149412522942858

`filter[A061400(n+1), A354982(#)]`
-/

namespace A366352.P12985149412522942858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354982 (f1 j).toNat = 1) n)

end

end A366352.P12985149412522942858

/-! ## A366352.P9436069858344842744

`filter[A061400(n+1), A374053(#)]`
-/

namespace A366352.P9436069858344842744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374053 (f1 j).toNat = 1) n)

end

end A366352.P9436069858344842744

/-! ## A366352.P4750262023392194175

`filter[A061400(n+1), A379476(#)]`
-/

namespace A366352.P4750262023392194175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379476 (f1 j).toNat = 1) n)

end

end A366352.P4750262023392194175

/-!
# A366353: a(0) = 0; for n > 0, a(n) is the largest taxicab distance on a square spiral between a(n-1) and any previous occurrence of a(n-1). If a(n-1) has not previously occurred then a(n) = 0.

The programs for A366353, there is no canonical definition to state claims against.
-/

/-! ## A366353.P13201557789918058024

`A144741(A077168(n+1))`
-/

namespace A366353.P13201557789918058024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144741 (A077168 (n + 1)).toNat

end

end A366353.P13201557789918058024

/-! ## A366353.P12815951276951141182

`A382135(A308692(n+2))`
-/

namespace A366353.P12815951276951141182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382135 (A308692 (n + 2)).toNat

end

end A366353.P12815951276951141182

/-! ## A366353.P1361144524970646027

`A360677(A394383(n+2))`
-/

namespace A366353.P1361144524970646027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360677 (A394383 (n + 2)).toNat

end

end A366353.P1361144524970646027

/-! ## A366353.P18294122328851278055

`A341793(A116420(n))`
-/

namespace A366353.P18294122328851278055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341793 ((A116420 n).toNat + 10)

end

end A366353.P18294122328851278055

/-!
# A366355: a(n) = (-1)^n * QPochhammer(n, n, n).

The programs for A366355, there is no canonical definition to state claims against.
-/

/-! ## A366355.P7484409057905093395

`A320354(2*n²)`
-/

namespace A366355.P7484409057905093395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320354 (2 * n ^ 2)

end

end A366355.P7484409057905093395

/-!
# A366357: G.f. satisfies A(x) = 1/(1 - x) + x/A(x)^2.

The programs for A366357, there is no canonical definition to state claims against.
-/

/-! ## A366357.P5936342572656520756

`A319685(n+1)+A203999(A397646(n))`
-/

namespace A366357.P5936342572656520756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319685 (n + 1) + A203999 (A397646 n).toNat

end

end A366357.P5936342572656520756

/-!
# A366358: G.f. satisfies A(x) = 1/(1 - x) + x/A(x)^3.

The programs for A366358, there is no canonical definition to state claims against.
-/

/-! ## A366358.P5850817701630377907

`A374630(3*n)+A023900(A291677(n))`
-/

namespace A366358.P5850817701630377907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374630 (3 * n) + A023900 (A291677 n).toNat

end

end A366358.P5850817701630377907

/-!
# A366363: G.f. satisfies A(x) = (1 + x/A(x))/(1 - x).

The programs for A366363, the canonical program `A366363.P9235955088430741880` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366363 has offset 0).

The definition of A366363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A366363.P16986649709480603643

`∑[A100238(n-char[1])]`
-/

namespace A366363.P16986649709480603643
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100238 (n - (if ∃ j, f2 j = n then 1 else 0))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366363.P16986649709480603643

namespace A366363

/-- `∑[A100238(n-char[1])]` -/
def P16986649709480603643.Spec : Prop :=
  ∀ n, P16986649709480603643.a n = A366363 n

end A366363

/-! ## A366363.P270200014379906520

`A100238(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A366363.P270200014379906520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A100238 n + a (n - 1)

end

end A366363.P270200014379906520

namespace A366363

/-- `A100238(n)+a(n-1)` -/
def P270200014379906520.Spec : Prop :=
  ∀ n, P270200014379906520.a n = A366363 n

end A366363

/-! ## A366363.P16269047757823675337

`A052709(n)*(-1)^(n+1)+1`
-/

namespace A366363.P16269047757823675337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052709 n * (-1) ^ (n + 1) + 1

end

end A366363.P16269047757823675337

namespace A366363

/-- `A052709(n)*(-1)^(n+1)+1` -/
def P16269047757823675337.Spec : Prop :=
  ∀ n, P16269047757823675337.a n = A366363 n

/-- Found by the tactic `unfold_references`. -/
theorem P16269047757823675337.correct : P16269047757823675337.Spec := by
  intro n
  simp only [A366363, Nat.add_sub_cancel, A366363.P16269047757823675337.a, A366363.P9235955088430741880.a, A033999, A033999.P17703899380244199787.a, A052709, A052709.P1366407883328971621.a, A025227, A025227.P50262673374817720.f1, A025227.P50262673374817720.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A366363

/-! ## A366363.P10134647614429939667

`A057428(n)+∑[A100238(n)]`
-/

namespace A366363.P10134647614429939667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366363.P10134647614429939667

namespace A366363

/-- `A057428(n)+∑[A100238(n)]` -/
def P10134647614429939667.Spec : Prop :=
  ∀ n, P10134647614429939667.a n = A366363 n

end A366363

/-! ## A366363.P690919636692795109

`∑[A100238(n)]-A057427(n)`
-/

namespace A366363.P690919636692795109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A057427 n

end

end A366363.P690919636692795109

namespace A366363

/-- `∑[A100238(n)]-A057427(n)` -/
def P690919636692795109.Spec : Prop :=
  ∀ n, P690919636692795109.a n = A366363 n

end A366363

/-! ## A366363.P9235955088430741880

`1-A033999(n)*A052709(n)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A366363

/-- `1-A033999(n)*A052709(n)` -/
def P9235955088430741880.Spec : Prop :=
  ∀ n, P9235955088430741880.a n = A366363 n

theorem P9235955088430741880.correct : P9235955088430741880.Spec := by
  intro n
  simp only [A366363]

end A366363

/-! ## A366363.P9362429950124865203

`A033999(3*n+1)*A052709(n)+1`
-/

namespace A366363.P9362429950124865203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (3 * n + 1) * A052709 n + 1

end

end A366363.P9362429950124865203

namespace A366363

/-- `A033999(3*n+1)*A052709(n)+1` -/
def P9362429950124865203.Spec : Prop :=
  ∀ n, P9362429950124865203.a n = A366363 n

end A366363

/-!
# A366364: G.f. satisfies A(x) = (1 + x/A(x)^2)/(1 - x).

The programs for A366364, there is no canonical definition to state claims against.
-/

/-! ## A366364.P7473978908756409037

`∑[A366434(n)]`
-/

namespace A366364.P7473978908756409037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366434 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366364.P7473978908756409037

/-! ## A366364.P12026099821436323678

`∑{#}[n, C(n, #)*A366499(#)]`
-/

namespace A366364.P12026099821436323678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A366499 k

end

end A366364.P12026099821436323678

/-!
# A366365: G.f. satisfies A(x) = (1 + x/A(x)^3)/(1 - x).

The programs for A366365, there is no canonical definition to state claims against.
-/

/-! ## A366365.P18152682902415369170

`∑[A366436(n)]`
-/

namespace A366365.P18152682902415369170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366436 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366365.P18152682902415369170

/-! ## A366365.P8012658271465185207

`A366436(n)+a(abs(A024000(n)))` with `a(0)=1`
-/

namespace A366365.P8012658271465185207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A366436 n + a |A024000 n|.toNat

end

end A366365.P8012658271465185207

/-!
# A366367: Number of simplicial-free connected simple graphs on n unlabeled vertices.

The programs for A366367, there is no canonical definition to state claims against.
-/

/-! ## A366367.P17560380641171458211

`A402522(∑[n])`
-/

namespace A366367.P17560380641171458211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402522 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A366367.P17560380641171458211

/-! ## A366367.P9178547199193749900

`A367144(n)-A083893(A000244(n))`
-/

namespace A366367.P9178547199193749900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367144 n - A083893 (A000244 n).toNat

end

end A366367.P9178547199193749900

/-! ## A366367.P17673553419576998004

`A367144(n)-A083893(A082700(n+1))`
-/

namespace A366367.P17673553419576998004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367144 n - A083893 (A082700 (n + 1)).toNat

end

end A366367.P17673553419576998004

/-! ## A366367.P4834548010401542686

`A241067(A263847(n+2))`
-/

namespace A366367.P4834548010401542686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241067 (A263847 (n + 2)).toNat

end

end A366367.P4834548010401542686

/-!
# A366368: a(n) = LCM of pairwise products of distinct integers from {1,2,...,n}.

The programs for A366368, the canonical program `A366368.P8633765823509835394` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366368 has offset 0).

The definition of A366368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A366368.P8633765823509835394

`A003418(n)*A139550(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A366368

/-- `A003418(n)*A139550(n)` -/
def P8633765823509835394.Spec : Prop :=
  ∀ n, P8633765823509835394.a n = A366368 n

theorem P8633765823509835394.correct : P8633765823509835394.Spec := by
  intro n
  simp only [A366368]

end A366368

/-! ## A366368.P5488717832187943178

`A003418(n)*A003418(floor(n/2))`
-/

namespace A366368.P5488717832187943178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 n * A003418 ⌊(n : ℚ) / 2⌋.toNat

end

end A366368.P5488717832187943178

namespace A366368

/-- `A003418(n)*A003418(floor(n/2))` -/
def P5488717832187943178.Spec : Prop :=
  ∀ n, P5488717832187943178.a n = A366368 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5488717832187943178.correct : P5488717832187943178.Spec := by
  sequence_tactic Tactics.offset_window_closers [A366368] [A366368.P5488717832187943178.a, A366368.P8633765823509835394.a] []

end A366368

/-! ## A366368.P14161008463558777996

`A003418(n)²/A366369(n)`
-/

namespace A366368.P14161008463558777996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 n ^ 2 : ℚ) / (A366369 n : ℚ)

end

end A366368.P14161008463558777996

namespace A366368

/-- `A003418(n)²/A366369(n)` -/
def P14161008463558777996.Spec : Prop :=
  ∀ n, P14161008463558777996.a n = (A366368 n : ℚ)

end A366368

/-! ## A366368.P16770470571264247198

`A139550(n)²*A366369(n)`
-/

namespace A366368.P16770470571264247198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139550 n ^ 2 * A366369 n

end

end A366368.P16770470571264247198

namespace A366368

/-- `A139550(n)²*A366369(n)` -/
def P16770470571264247198.Spec : Prop :=
  ∀ n, P16770470571264247198.a n = A366368 n

end A366368

/-! ## A366368.P6012874749813711423

`(A075059(n)-1)*A139550(n)`
-/

namespace A366368.P6012874749813711423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A075059 n - 1) * A139550 n

end

end A366368.P6012874749813711423

namespace A366368

/-- `(A075059(n)-1)*A139550(n)` -/
def P6012874749813711423.Spec : Prop :=
  ∀ n, P6012874749813711423.a n = A366368 n

/-- Found by the tactic `unfold_references`. -/
theorem P6012874749813711423.correct : P6012874749813711423.Spec := by
  intro n
  simp only [A366368, Nat.add_sub_cancel, A366368.P6012874749813711423.a, A366368.P8633765823509835394.a, A003418, A003418.P6976248655893080794.a, A075059, A075059.P13005941669399506084.a, A139550, A139550.P7288531121830713770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A366368

/-! ## A366368.P10474521075045150489

`A003418(n)*A139554(2*n)`
-/

namespace A366368.P10474521075045150489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 n * A139554 (2 * n)

end

end A366368.P10474521075045150489

namespace A366368

/-- `A003418(n)*A139554(2*n)` -/
def P10474521075045150489.Spec : Prop :=
  ∀ n, P10474521075045150489.a n = A366368 n

/-- Found by the tactic `unfold_references`. -/
theorem P10474521075045150489.correct : P10474521075045150489.Spec := by
  intro n
  simp only [A366368, Nat.add_sub_cancel, A366368.P10474521075045150489.a, A366368.P8633765823509835394.a, A003418, A003418.P6976248655893080794.a, A139550, A139550.P7288531121830713770.a, A139554, A139554.P10411335472978282588.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A366368

/-! ## A366368.P9599915511651061374

`A139550(2*n)*A139550(n)`
-/

namespace A366368.P9599915511651061374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139550 (2 * n) * A139550 n

end

end A366368.P9599915511651061374

namespace A366368

/-- `A139550(2*n)*A139550(n)` -/
def P9599915511651061374.Spec : Prop :=
  ∀ n, P9599915511651061374.a n = A366368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9599915511651061374.correct : P9599915511651061374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A366368] [A366368.P9599915511651061374.a, A366368.P8633765823509835394.a] [A003418, A003418.P6976248655893080794.a, A139550, A139550.P7288531121830713770.a]

end A366368

/-!
# A366369: a(n) = product of primes p such that p^k <= n < 2*p^k for some k >= 1.

The programs for A366369, the canonical program `A366369.P15037694032256763167` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366369 has offset 0).

The definition of A366369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A366369.P15037694032256763167

`A003418(n)/A139550(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A366369

/-- `A003418(n)/A139550(n)` -/
def P15037694032256763167.Spec : Prop :=
  ∀ n, P15037694032256763167.a n = (A366369 n : ℚ)

end A366369

/-! ## A366369.P8572997997016736822

`A003418(n)/A003418(floor(n/2))`
-/

namespace A366369.P8572997997016736822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 n : ℚ) / (A003418 ⌊(n : ℚ) / 2⌋.toNat : ℚ)

end

end A366369.P8572997997016736822

namespace A366369

/-- `A003418(n)/A003418(floor(n/2))` -/
def P8572997997016736822.Spec : Prop :=
  ∀ n, P8572997997016736822.a n = (A366369 n : ℚ)

end A366369

/-! ## A366369.P940529486013867998

`A003418(n)²/A366368(n)`
-/

namespace A366369.P940529486013867998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 n ^ 2 : ℚ) / (A366368 n : ℚ)

end

end A366369.P940529486013867998

namespace A366369

/-- `A003418(n)²/A366368(n)` -/
def P940529486013867998.Spec : Prop :=
  ∀ n, P940529486013867998.a n = (A366369 n : ℚ)

end A366369

/-! ## A366369.P10728660092059878191

`A003418(n)/A139554(2*n)`
-/

namespace A366369.P10728660092059878191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003418 n : ℚ) / (A139554 (2 * n) : ℚ)

end

end A366369.P10728660092059878191

namespace A366369

/-- `A003418(n)/A139554(2*n)` -/
def P10728660092059878191.Spec : Prop :=
  ∀ n, P10728660092059878191.a n = (A366369 n : ℚ)

end A366369

/-! ## A366369.P4720972554129272153

`A139550(2*n)/A139550(n)`
-/

namespace A366369.P4720972554129272153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139550 (2 * n) : ℚ) / (A139550 n : ℚ)

end

end A366369.P4720972554129272153

namespace A366369

/-- `A139550(2*n)/A139550(n)` -/
def P4720972554129272153.Spec : Prop :=
  ∀ n, P4720972554129272153.a n = (A366369 n : ℚ)

end A366369

/-! ## A366369.P7866006182745471452

`A366368(n)/A139550(n)²`
-/

namespace A366369.P7866006182745471452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A366368 n : ℚ) / (A139550 n ^ 2 : ℚ)

end

end A366369.P7866006182745471452

namespace A366369

/-- `A366368(n)/A139550(n)²` -/
def P7866006182745471452.Spec : Prop :=
  ∀ n, P7866006182745471452.a n = (A366369 n : ℚ)

end A366369

/-!
# A366370: Square array A(n,k) giving the length of the least significant run of 0-bits in binary expansion of A000225(n)^k, or 0 if A000225(n)^k is a binary repunit.

The programs for A366370, the canonical program `A366370.P2794676469599154442` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366370 has offset 1).

The definition of A366370 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A285097, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366370.P2794676469599154442

`A285097(1+A000225(col(n)+1)^(row(n)-col(n)+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A366370

/-- `A285097(1+A000225(col(n)+1)^(row(n)-col(n)+1))` -/
def P2794676469599154442.Spec : Prop :=
  ∀ n, P2794676469599154442.a n = A366370 (n + 1)

theorem P2794676469599154442.correct : P2794676469599154442.Spec := by
  intro n
  simp only [A366370, Nat.add_sub_cancel]

end A366370

/-! ## A366370.P14140730944070521924

`A344616(A096334(n))%A375353(n+1)`
-/

namespace A366370.P14140730944070521924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A344616 (A096334 n).toNat) (A375353 (n + 1))

end

end A366370.P14140730944070521924

namespace A366370

/-- `A344616(A096334(n))%A375353(n+1)` -/
def P14140730944070521924.Spec : Prop :=
  ∀ n, P14140730944070521924.a n = A366370 (n + 1)

end A366370

/-! ## A366370.P13019964198072299491

`A092779(A379712(n))`
-/

namespace A366370.P13019964198072299491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092779 (A379712 n).toNat

end

end A366370.P13019964198072299491

namespace A366370

/-- `A092779(A379712(n))` -/
def P13019964198072299491.Spec : Prop :=
  ∀ n, P13019964198072299491.a n = A366370 (n + 1)

end A366370

/-! ## A366370.P15471215142688752336

`A089311(A245789(n+1))`
-/

namespace A366370.P15471215142688752336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089311 (A245789 (n + 1)).toNat

end

end A366370.P15471215142688752336

namespace A366370

/-- `A089311(A245789(n+1))` -/
def P15471215142688752336.Spec : Prop :=
  ∀ n, P15471215142688752336.a n = A366370 (n + 1)

end A366370

/-! ## A366370.P9535795248926422688

`∑{e}[A232464(A160870(n+1)), #]`
-/

namespace A366370.P9535795248926422688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232464 (A160870 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A366370.P9535795248926422688

namespace A366370

/-- `∑{e}[A232464(A160870(n+1)), #]` -/
def P9535795248926422688.Spec : Prop :=
  ∀ n, (P9535795248926422688.a n : ℤ) = A366370 (n + 1)

end A366370

/-!
# A366371: Number of divisors of n that are either an odd prime power > 1 or twice such a number.

The programs for A366371, the canonical program `A366371.P15725241029858370905` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366371 has offset 1).

The definition of A366371 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A354108, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366371.P15725241029858370905

`∑{d}[n+1, 1-A354108(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A366371

/-- `∑{d}[n+1, 1-A354108(#)]` -/
def P15725241029858370905.Spec : Prop :=
  ∀ n, P15725241029858370905.a n = A366371 (n + 1)

theorem P15725241029858370905.correct : P15725241029858370905.Spec := by
  intro n
  simp only [A366371, Nat.add_sub_cancel]

end A366371

/-! ## A366371.P14370821198890235971

`(1+n%2)*(∑{e}[n+1, #]-val(n+1, 2))`
-/

namespace A366371.P14370821198890235971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * (((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - (SequenceMachineLib.valuation (n + 1) 2 : ℤ))

end

end A366371.P14370821198890235971

namespace A366371

/-- `(1+n%2)*(∑{e}[n+1, #]-val(n+1, 2))` -/
def P14370821198890235971.Spec : Prop :=
  ∀ n, P14370821198890235971.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P6056399776718489159

`(1+n%2)*A087436(n+1)`
-/

namespace A366371.P6056399776718489159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * A087436 (n + 1)

end

end A366371.P6056399776718489159

namespace A366371

/-- `(1+n%2)*A087436(n+1)` -/
def P6056399776718489159.Spec : Prop :=
  ∀ n, P6056399776718489159.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P8866340748911418397

`A000034(n)*A087436(n+1)`
-/

namespace A366371.P8866340748911418397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A087436 (n + 1)

end

end A366371.P8866340748911418397

namespace A366371

/-- `A000034(n)*A087436(n+1)` -/
def P8866340748911418397.Spec : Prop :=
  ∀ n, P8866340748911418397.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P6825765087247327309

`A084642(n)*A087436(n+1)`
-/

namespace A366371.P6825765087247327309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084642 n * A087436 (n + 1)

end

end A366371.P6825765087247327309

namespace A366371

/-- `A084642(n)*A087436(n+1)` -/
def P6825765087247327309.Spec : Prop :=
  ∀ n, P6825765087247327309.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P15492993876669342531

`∑{d}[n+1, A000034(#-1)*A174275((n+1)/#)]`
-/

namespace A366371.P15492993876669342531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000034 (d - 1) * A174275 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A366371.P15492993876669342531

namespace A366371

/-- `∑{d}[n+1, A000034(#-1)*A174275((n+1)/#)]` -/
def P15492993876669342531.Spec : Prop :=
  ∀ n, P15492993876669342531.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P17956770842503079746

`A087436(A079097(n))`
-/

namespace A366371.P17956770842503079746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A079097 n).toNat

end

end A366371.P17956770842503079746

namespace A366371

/-- `A087436(A079097(n))` -/
def P17956770842503079746.Spec : Prop :=
  ∀ n, P17956770842503079746.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P17691522429235918375

`gcd(2, A038754(n))*A087436(n+1)`
-/

namespace A366371.P17691522429235918375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A038754 n) : ℤ) * A087436 (n + 1)

end

end A366371.P17691522429235918375

namespace A366371

/-- `gcd(2, A038754(n))*A087436(n+1)` -/
def P17691522429235918375.Spec : Prop :=
  ∀ n, P17691522429235918375.a n = A366371 (n + 1)

end A366371

/-! ## A366371.P15321041523192641328

`A087436((n+1)*gcd(floor((n+1)/2), n+1))`
-/

namespace A366371.P15321041523192641328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 ((n + 1) * Int.gcd ⌊(n + 1 : ℚ) / 2⌋ (n + 1 : ℤ))

end

end A366371.P15321041523192641328

namespace A366371

/-- `A087436((n+1)*gcd(floor((n+1)/2), n+1))` -/
def P15321041523192641328.Spec : Prop :=
  ∀ n, P15321041523192641328.a n = A366371 (n + 1)

end A366371

/-!
# A366372: a(n) = A332214(n) - n, where A332214 is the Mersenne-prime fixing variant of permutation A163511.

The programs for A366372, there is no canonical definition to state claims against.
-/

/-! ## A366372.P15843368485348793151

`A332214(n)-n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366372.P15843368485348793151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332214 n - (n : ℤ)

end

end A366372.P15843368485348793151

/-! ## A366372.P7846974158442499811

`A366373(n)*A366375(n)-n`
-/

namespace A366372.P7846974158442499811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366373 n * A366375 n - (n : ℤ)

end

end A366372.P7846974158442499811

/-! ## A366372.P5264732407655218553

`A332212(A163511(n))-n`
-/

namespace A366372.P5264732407655218553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332212 (A163511 n).toNat - (n : ℤ)

end

end A366372.P5264732407655218553

/-! ## A366372.P5951757194505916071

`A332212(A108548(A332817(n)))-n`
-/

namespace A366372.P5951757194505916071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332212 (A108548 (A332817 n).toNat).toNat - (n : ℤ)

end

end A366372.P5951757194505916071

/-! ## A366372.P11588360645386162609

`A023456(A332214(n))+A022970(n)`
-/

namespace A366372.P11588360645386162609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A332214 n).toNat + A022970 n

end

end A366372.P11588360645386162609

/-!
# A366373: a(n) = gcd(n, A332214(n)), where A332214 is the Mersenne-prime fixing variant of permutation A163511.

The programs for A366373, there is no canonical definition to state claims against.
-/

/-! ## A366373.P13142087374212667301

`gcd(n, A332214(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366373.P13142087374212667301
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A332214 n)

end

end A366373.P13142087374212667301

/-! ## A366373.P14232864964535553464

`gcd(n, A366372(n))`
-/

namespace A366373.P14232864964535553464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A366372 n)

end

end A366373.P14232864964535553464

/-! ## A366373.P1084894542149659239

`A332214(n)/A366375(n)`
-/

namespace A366373.P1084894542149659239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332214 n : ℚ) / (A366375 n : ℚ)

end

end A366373.P1084894542149659239

/-! ## A366373.P17311658408353446091

`(A366372(n)+n)/A366375(n)`
-/

namespace A366373.P17311658408353446091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A366372 n + (n : ℤ) : ℚ) / (A366375 n : ℚ)

end

end A366373.P17311658408353446091

/-! ## A366373.P4831863817883301166

`A008458(n)/A008458(A366374(n))`
-/

namespace A366373.P4831863817883301166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008458 n : ℚ) / (A008458 (A366374 n).toNat : ℚ)

end

end A366373.P4831863817883301166

/-! ## A366373.P345508862982238696

`A008574(n)/A008574(A366374(n))`
-/

namespace A366373.P345508862982238696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008574 n : ℚ) / (A008574 (A366374 n).toNat : ℚ)

end

end A366373.P345508862982238696

/-! ## A366373.P11358341602079378279

`A123108(2*n)/A366374(A123108(2*n))`
-/

namespace A366373.P11358341602079378279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123108 (2 * n) : ℚ) / (A366374 (A123108 (2 * n)).toNat : ℚ)

end

end A366373.P11358341602079378279

/-! ## A366373.P15386838299007007058

`A332212(A163511(n))/A366375(n)`
-/

namespace A366373.P15386838299007007058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332212 (A163511 n).toNat : ℚ) / (A366375 n : ℚ)

end

end A366373.P15386838299007007058

/-! ## A366373.P420545651118517381

`A364254(A332214(n))`
-/

namespace A366373.P420545651118517381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364254 (A332214 n).toNat

end

end A366373.P420545651118517381

/-!
# A366374: a(n) = n / gcd(n, A332214(n)), where A332214 is the Mersenne-prime fixing variant of permutation A163511.

The programs for A366374, there is no canonical definition to state claims against.
-/

/-! ## A366374.P13098680810451386639

`n/A366373(n)`
-/

namespace A366374.P13098680810451386639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A366373 n : ℚ)

end

end A366374.P13098680810451386639

/-! ## A366374.P1070909814955715086

`n/gcd(n, A332214(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366374.P1070909814955715086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (n : ℤ) (A332214 n) : ℚ)

end

end A366374.P1070909814955715086

/-! ## A366374.P9724367679674356670

`n/A332214(n)*A366375(n)`
-/

namespace A366374.P9724367679674356670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A332214 n : ℚ) * (A366375 n : ℚ)

end

end A366374.P9724367679674356670

/-! ## A366374.P17308842185518549712

`n/gcd(A028310(n), A366372(n))`
-/

namespace A366374.P17308842185518549712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (A028310 n) (A366372 n) : ℚ)

end

end A366374.P17308842185518549712

/-! ## A366374.P12620636981398186939

`n/A364254(A332214(n))`
-/

namespace A366374.P12620636981398186939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A364254 (A332214 n).toNat : ℚ)

end

end A366374.P12620636981398186939

/-!
# A366375: a(n) = A332214(n) / gcd(n, A332214(n)), where A332214 is the Mersenne-prime fixing variant of permutation A163511.

The programs for A366375, there is no canonical definition to state claims against.
-/

/-! ## A366375.P6799575815509699641

`A332214(n)/A366373(n)`
-/

namespace A366375.P6799575815509699641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332214 n : ℚ) / (A366373 n : ℚ)

end

end A366375.P6799575815509699641

/-! ## A366375.P10503730474987548400

`A332214(n)/gcd(n, A332214(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366375.P10503730474987548400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332214 n : ℚ) / (Int.gcd (n : ℤ) (A332214 n) : ℚ)

end

end A366375.P10503730474987548400

/-! ## A366375.P9536554737531505362

`(A366372(n)+n)/A366373(n)`
-/

namespace A366375.P9536554737531505362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A366372 n + (n : ℤ) : ℚ) / (A366373 n : ℚ)

end

end A366375.P9536554737531505362

/-! ## A366375.P4469340609794589123

`A332212(A163511(n))/A366373(n)`
-/

namespace A366375.P4469340609794589123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A332212 (A163511 n).toNat : ℚ) / (A366373 n : ℚ)

end

end A366375.P4469340609794589123

/-!
# A366376: Lexicographically earliest infinite sequence such that a(i) = a(j) => A366375(i) = A366375(j) for all i, j >= 0, where A366375(n) is the denominator of n / A332214(n).

The programs for A366376, there is no canonical definition to state claims against.
-/

/-! ## A366376.P6973040622161046790

`A279612(A000118(n/2*2^(n+1)))`
-/

namespace A366376.P6973040622161046790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279612 (A000118 (SequenceMachineLib.roundAway ((n : ℚ) / 2 * (2 ^ (n + 1) : ℚ))).toNat).toNat

end

end A366376.P6973040622161046790

/-! ## A366376.P1869345229984551563

`A001222(A173271(n)+A000005(3*(n+1)))`
-/

namespace A366376.P1869345229984551563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A173271 n + A000005 (3 * (n + 1))).toNat

end

end A366376.P1869345229984551563

/-! ## A366376.P15433186460831396509

`A112049(A367657(n)+A072774(n+1))`
-/

namespace A366376.P15433186460831396509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112049 (A367657 n + A072774 (n + 1)).toNat

end

end A366376.P15433186460831396509

/-! ## A366376.P5218597857462158416

`A082370(A378282(n+1)+A282072(n))`
-/

namespace A366376.P5218597857462158416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082370 (A378282 (n + 1) + A282072 n).toNat

end

end A366376.P5218597857462158416

/-! ## A366376.P510177333477429491

`A067029(lcm(A039755(n), A297607(n+1)))`
-/

namespace A366376.P510177333477429491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (Int.lcm (A039755 n) (A297607 (n + 1)))

end

end A366376.P510177333477429491

/-!
# A366377: Number of branching factorizations of the primorial inflation of n.

The programs for A366377, there is no canonical definition to state claims against.
-/

/-! ## A366377.P10562791374607335413

`A366884(A329901(n+1))`
-/

namespace A366377.P10562791374607335413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366884 (A329901 (n + 1)).toNat

end

end A366377.P10562791374607335413

/-! ## A366377.P1995207904581488173

`A277120(A108951(n+1))`
-/

namespace A366377.P1995207904581488173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277120 (A108951 (n + 1)).toNat

end

end A366377.P1995207904581488173

/-! ## A366377.P15259228663142954348

`A104725(A108951(n+1)%A003198(2*n))`
-/

namespace A366377.P15259228663142954348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 (Int.tmod (A108951 (n + 1)) (A003198 (2 * n))).toNat

end

end A366377.P15259228663142954348

/-!
# A366378: Numbers k such that A057889(k) == k (mod 3), where A057889 is the bijective bit-reverse.

The programs for A366378, the canonical program `A366378.P2407206345280088483` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366378 has offset 1).

The definition of A366378 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5799 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A366378.P13767933299693762329

`comp[A366379(1+n)]`
-/

namespace A366378.P13767933299693762329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366379 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A366378.P13767933299693762329

namespace A366378

/-- `comp[A366379(1+n)]` -/
def P13767933299693762329.Spec : Prop :=
  ∀ n, (P13767933299693762329.a n : ℤ) = A366378 (n + 1)

end A366378

/-! ## A366378.P2783547907057335266

`eq[n, A366389(A057889(n))]`
-/

namespace A366378.P2783547907057335266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366389 (A057889 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A366378.P2783547907057335266

namespace A366378

/-- `eq[n, A366389(A057889(n))]` -/
def P2783547907057335266.Spec : Prop :=
  ∀ n, (P2783547907057335266.a n : ℤ) = A366378 (n + 1)

end A366378

/-! ## A366378.P2407206345280088483

`eq[A010872(n), A010872(A057889(n))]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A366378

/-- `eq[A010872(n), A010872(A057889(n))]` -/
def P2407206345280088483.Spec : Prop :=
  ∀ n, (P2407206345280088483.a n : ℤ) = A366378 (n + 1)

theorem P2407206345280088483.correct : P2407206345280088483.Spec := by
  intro n
  simp only [A366378, Nat.add_sub_cancel]

end A366378

/-! ## A366378.P7006115073610666620

`eq[A010892(n), A010892(A057889(n))]`
-/

namespace A366378.P7006115073610666620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A057889 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A366378.P7006115073610666620

namespace A366378

/-- `eq[A010892(n), A010892(A057889(n))]` -/
def P7006115073610666620.Spec : Prop :=
  ∀ n, (P7006115073610666620.a n : ℤ) = A366378 (n + 1)

end A366378

/-! ## A366378.P11669388439046899874

`eq[A057079(n), A057079(A057889(n))]`
-/

namespace A366378.P11669388439046899874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (A057889 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A366378.P11669388439046899874

namespace A366378

/-- `eq[A057079(n), A057079(A057889(n))]` -/
def P11669388439046899874.Spec : Prop :=
  ∀ n, (P11669388439046899874.a n : ℤ) = A366378 (n + 1)

end A366378

/-! ## A366378.P5112999211241455090

`eq[A139329(n), A139329(A366389(n))]`
-/

namespace A366378.P5112999211241455090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139329 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139329 (A366389 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A366378.P5112999211241455090

namespace A366378

/-- `eq[A139329(n), A139329(A366389(n))]` -/
def P5112999211241455090.Spec : Prop :=
  ∀ n, (P5112999211241455090.a n : ℤ) = A366378 (n + 1)

end A366378

/-!
# A366379: Numbers k such that A057889(k) != k (mod 3), where A057889 is the bijective bit-reverse.

The programs for A366379, the canonical program `A366379.P6112676943661771266` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366379 has offset 1).

The definition of A366379 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5754 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A366379.P6112676943661771266

`comp[A366378(1+n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A366379

/-- `comp[A366378(1+n)]` -/
def P6112676943661771266.Spec : Prop :=
  ∀ n, (P6112676943661771266.a n : ℤ) = A366379 (n + 1)

theorem P6112676943661771266.correct : P6112676943661771266.Spec := by
  intro n
  simp only [A366379, Nat.add_sub_cancel]

end A366379

/-! ## A366379.P8481481480788980306

`eq[3, A010872(n)+A010872(A057889(n))]`
-/

namespace A366379.P8481481480788980306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 n + A010872 (A057889 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A366379.P8481481480788980306

namespace A366379

/-- `eq[3, A010872(n)+A010872(A057889(n))]` -/
def P8481481480788980306.Spec : Prop :=
  ∀ n, (P8481481480788980306.a n : ℤ) = A366379 (n + 1)

end A366379

/-!
# A366381: Lexicographically earliest infinite sequence such that a(i) = a(j) => A336466(i) = A336466(j) and A336467(i) = A336467(j) for all i, j >= 1, where A336466 is fully multiplicative with a(p) = oddpart(p-1) for any prime p and A336467 is fully multiplicative with a(2) = 1 and a(p) = oddpart(p+1) for odd primes p.

The programs for A366381, there is no canonical definition to state claims against.
-/

/-! ## A366381.P9385486776422475902

`A348330(A140215(n+1))`
-/

namespace A366381.P9385486776422475902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348330 (A140215 (n + 1)).toNat

end

end A366381.P9385486776422475902

/-! ## A366381.P5868194813084015337

`A292375(A244634(n+1))`
-/

namespace A366381.P5868194813084015337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292375 (A244634 (n + 1)).toNat

end

end A366381.P5868194813084015337

/-! ## A366381.P6942554585108004462

`A243055(A195321(n+1))`
-/

namespace A366381.P6942554585108004462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243055 (A195321 (n + 1)).toNat

end

end A366381.P6942554585108004462

/-! ## A366381.P1294715399960466299

`A000005(A000005(A034386(A064989(A064989(n+1)))))`
-/

namespace A366381.P1294715399960466299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000005 (A034386 (A064989 (A064989 (n + 1)).toNat).toNat).toNat).toNat

end

end A366381.P1294715399960466299

/-!
# A366384: Lexicographically earliest infinite sequence such that a(i) = a(j) => A355828(i) = A355828(j) for all i, j >= 1, where A355828 is Dirichlet inverse of A342671, the greatest common divisor of sigma(n) and A003961(n).

The programs for A366384, there is no canonical definition to state claims against.
-/

/-! ## A366384.P329903650966352417

`A305891(n+1)%A089473(2*n+3)`
-/

namespace A366384.P329903650966352417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305891 (n + 1)) (A089473 (2 * n + 3))

end

end A366384.P329903650966352417

/-! ## A366384.P4910490695875172278

`A291761(n+1)%A061425(A049213(n+1))`
-/

namespace A366384.P4910490695875172278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291761 (n + 1)) (A061425 (A049213 (n + 1)).toNat)

end

end A366384.P4910490695875172278

/-! ## A366384.P17741945105052958173

`A319347(n+1)%A002496(A199921(n+1))`
-/

namespace A366384.P17741945105052958173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319347 (n + 1)) (A002496 (A199921 (n + 1)).toNat)

end

end A366384.P17741945105052958173

/-! ## A366384.P1115892715172535166

`A305891(n+1)%A182798(A080079(n+1))`
-/

namespace A366384.P1115892715172535166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305891 (n + 1)) (A182798 (A080079 (n + 1)).toNat)

end

end A366384.P1115892715172535166

/-! ## A366384.P10954206666042934506

`A319337(n+1)%A305939(A003961(n+1))`
-/

namespace A366384.P10954206666042934506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319337 (n + 1)) (A305939 (A003961 (n + 1)).toNat)

end

end A366384.P10954206666042934506

/-!
# A366385: Divide n by its largest prime factor, then multiply with the index of that same prime; a(1) = 0 by convention.

The programs for A366385, the canonical program `A366385.P9857088472437292857` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366385 has offset 1).

The definition of A366385 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A366385.P9857088472437292857

`A052126(n+1)*A061395(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A366385

/-- `A052126(n+1)*A061395(n+1)` -/
def P9857088472437292857.Spec : Prop :=
  ∀ n, P9857088472437292857.a n = A366385 (n + 1)

theorem P9857088472437292857.correct : P9857088472437292857.Spec := by
  intro n
  simp only [A366385, Nat.add_sub_cancel]

end A366385

/-! ## A366385.P1906183617407417674

`(n+1)/A006530(n+1)*A000720(A006530(n+1))`
-/

namespace A366385.P1906183617407417674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A006530 (n + 1) : ℚ) * (A000720 (A006530 (n + 1)).toNat : ℚ)

end

end A366385.P1906183617407417674

namespace A366385

/-- `(n+1)/A006530(n+1)*A000720(A006530(n+1))` -/
def P1906183617407417674.Spec : Prop :=
  ∀ n, P1906183617407417674.a n = (A366385 (n + 1) : ℚ)

end A366385

/-! ## A366385.P8364626952535649679

`A052126(n+1)*A297113(∏{p}[n+1, #])`
-/

namespace A366385.P8364626952535649679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A297113 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A366385.P8364626952535649679

namespace A366385

/-- `A052126(n+1)*A297113(∏{p}[n+1, #])` -/
def P8364626952535649679.Spec : Prop :=
  ∀ n, P8364626952535649679.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P6053180777628081769

`A061395(n+1)*(n+1)/A006530(n+1)`
-/

namespace A366385.P6053180777628081769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061395 (n + 1) * (n + 1 : ℤ) : ℚ) / (A006530 (n + 1) : ℚ)

end

end A366385.P6053180777628081769

namespace A366385

/-- `A061395(n+1)*(n+1)/A006530(n+1)` -/
def P6053180777628081769.Spec : Prop :=
  ∀ n, P6053180777628081769.a n = (A366385 (n + 1) : ℚ)

end A366385

/-! ## A366385.P2277687788589138695

`A061395(n+1)/gcd(n+1, A083717(n+1))*(n+1)`
-/

namespace A366385.P2277687788589138695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061395 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A083717 (n + 1)) : ℚ) * (n + 1 : ℚ)

end

end A366385.P2277687788589138695

namespace A366385

/-- `A061395(n+1)/gcd(n+1, A083717(n+1))*(n+1)` -/
def P2277687788589138695.Spec : Prop :=
  ∀ n, P2277687788589138695.a n = (A366385 (n + 1) : ℚ)

end A366385

/-! ## A366385.P206084780699515743

`A000720(A006530(n+1))*A052126(n+1)`
-/

namespace A366385.P206084780699515743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A006530 (n + 1)).toNat * A052126 (n + 1)

end

end A366385.P206084780699515743

namespace A366385

/-- `A000720(A006530(n+1))*A052126(n+1)` -/
def P206084780699515743.Spec : Prop :=
  ∀ n, P206084780699515743.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P9068449970194010978

`A052126(n+1)*A065770(A088835(n+1))`
-/

namespace A366385.P9068449970194010978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A065770 (A088835 (n + 1)).toNat

end

end A366385.P9068449970194010978

namespace A366385

/-- `A052126(n+1)*A065770(A088835(n+1))` -/
def P9068449970194010978.Spec : Prop :=
  ∀ n, P9068449970194010978.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P10333750061359190769

`A032742(A130065(n+1))*A061395(n+1)`
-/

namespace A366385.P10333750061359190769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A130065 (n + 1)).toNat * A061395 (n + 1)

end

end A366385.P10333750061359190769

namespace A366385

/-- `A032742(A130065(n+1))*A061395(n+1)` -/
def P10333750061359190769.Spec : Prop :=
  ∀ n, P10333750061359190769.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P4103485730188168237

`A052126(n+1)*A079067(A117366(n+1))`
-/

namespace A366385.P4103485730188168237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A079067 (A117366 (n + 1)).toNat

end

end A366385.P4103485730188168237

namespace A366385

/-- `A052126(n+1)*A079067(A117366(n+1))` -/
def P4103485730188168237.Spec : Prop :=
  ∀ n, P4103485730188168237.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P13390669272383400239

`A052126(n+1)*A289508(A323129(n+1))`
-/

namespace A366385.P13390669272383400239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A289508 (A323129 (n + 1)).toNat

end

end A366385.P13390669272383400239

namespace A366385

/-- `A052126(n+1)*A289508(A323129(n+1))` -/
def P13390669272383400239.Spec : Prop :=
  ∀ n, P13390669272383400239.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P15555643415837882641

`A000720(A025492(∏{p}[n+1, #]))*A052126(n+1)`
-/

namespace A366385.P15555643415837882641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A025492 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat * A052126 (n + 1)

end

end A366385.P15555643415837882641

namespace A366385

/-- `A000720(A025492(∏{p}[n+1, #]))*A052126(n+1)` -/
def P15555643415837882641.Spec : Prop :=
  ∀ n, P15555643415837882641.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P4274968004347443642

`A000720(A304180(∏{p}[n+1, #]))*A052126(n+1)`
-/

namespace A366385.P4274968004347443642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A304180 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat * A052126 (n + 1)

end

end A366385.P4274968004347443642

namespace A366385

/-- `A000720(A304180(∏{p}[n+1, #]))*A052126(n+1)` -/
def P4274968004347443642.Spec : Prop :=
  ∀ n, P4274968004347443642.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P1444664818023635221

`(A243055(n+1)+A055396(n+1))*A052126(n+1)`
-/

namespace A366385.P1444664818023635221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A243055 (n + 1) + A055396 (n + 1)) * A052126 (n + 1)

end

end A366385.P1444664818023635221

namespace A366385

/-- `(A243055(n+1)+A055396(n+1))*A052126(n+1)` -/
def P1444664818023635221.Spec : Prop :=
  ∀ n, P1444664818023635221.a n = A366385 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1444664818023635221.correct : P1444664818023635221.Spec := by
  intro n
  simp only [A366385, Nat.add_sub_cancel, A366385.P1444664818023635221.a, A366385.P9857088472437292857.a, A052126, A052126.P1944428405920482243.a, A055396, A055396.P17826085050628259744.a, A061395, A061395.P8431317036300486107.a, A243055, A243055.P16603287015984232085.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A029837, A029837.P1050578713049589.a, A049084, A049084.P10934933317972537770.a, A087207, A087207.P11502774318173954539.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A366385

/-! ## A366385.P5479360798732439569

`(A339894(n+1)-A339895(n+1))*A052126(n+1)`
-/

namespace A366385.P5479360798732439569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A339894 (n + 1) - A339895 (n + 1)) * A052126 (n + 1)

end

end A366385.P5479360798732439569

namespace A366385

/-- `(A339894(n+1)-A339895(n+1))*A052126(n+1)` -/
def P5479360798732439569.Spec : Prop :=
  ∀ n, P5479360798732439569.a n = A366385 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5479360798732439569.correct : P5479360798732439569.Spec := by
  intro n
  simp only [A366385, Nat.add_sub_cancel, A366385.P5479360798732439569.a, A366385.P9857088472437292857.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A339894, A339894.P9202660857362270704.a, A339895, A339895.P17584519496757245287.a, A000523, A000523.P3314682526375882520.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A122111, A122111.P18124015185857335041.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A105560, A105560.P10934841406439867276.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A366385

/-! ## A366385.P9457569131215066821

`A000720(A085392(2*(n+1)))*A052126(n+1)`
-/

namespace A366385.P9457569131215066821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A085392 (2 * (n + 1))).toNat * A052126 (n + 1)

end

end A366385.P9457569131215066821

namespace A366385

/-- `A000720(A085392(2*(n+1)))*A052126(n+1)` -/
def P9457569131215066821.Spec : Prop :=
  ∀ n, P9457569131215066821.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P260214751534896844

`val(A181821(n+1), 2)*A052126(n+1)`
-/

namespace A366385.P260214751534896844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A181821 (n + 1)).toNat 2 : ℤ) * A052126 (n + 1)

end

end A366385.P260214751534896844

namespace A366385

/-- `val(A181821(n+1), 2)*A052126(n+1)` -/
def P260214751534896844.Spec : Prop :=
  ∀ n, P260214751534896844.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P14375501492332506166

`A061395(n+1)*A346704(A342768(n+1))`
-/

namespace A366385.P14375501492332506166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1) * A346704 (A342768 (n + 1)).toNat

end

end A366385.P14375501492332506166

namespace A366385

/-- `A061395(n+1)*A346704(A342768(n+1))` -/
def P14375501492332506166.Spec : Prop :=
  ∀ n, P14375501492332506166.a n = A366385 (n + 1)

end A366385

/-! ## A366385.P2425596130881801062

`A052126(n+1)*A055396(A006530(n+1)²)`
-/

namespace A366385.P2425596130881801062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A055396 (A006530 (n + 1) ^ 2).toNat

end

end A366385.P2425596130881801062

namespace A366385

/-- `A052126(n+1)*A055396(A006530(n+1)²)` -/
def P2425596130881801062.Spec : Prop :=
  ∀ n, P2425596130881801062.a n = A366385 (n + 1)

end A366385

/-!
# A366386: Excess of n when n is factored into factors q(i) = prime(i)/i: a(n) = A196050(n) - A324923(n).

The programs for A366386, there is no canonical definition to state claims against.
-/

/-! ## A366386.P3714159437173216869

`A196050(n+1)-A324923(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A366386.P3714159437173216869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) - A324923 (n + 1)

end

end A366386.P3714159437173216869

/-! ## A366386.P8371894641135741376

`A061775(1+n)-A317713(n+1)`
-/

namespace A366386.P8371894641135741376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (1 + n) - A317713 (n + 1)

end

end A366386.P8371894641135741376

/-! ## A366386.P15988676007778256837

`A061775(n+1)-(A324923(n+1)+1)`
-/

namespace A366386.P15988676007778256837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - (A324923 (n + 1) + 1)

end

end A366386.P15988676007778256837

/-! ## A366386.P3972750163675909657

`A196050(n+1)+1-A317713(n+1)`
-/

namespace A366386.P3972750163675909657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) + (1 - A317713 (n + 1))

end

end A366386.P3972750163675909657

/-! ## A366386.P323238817201338709

`A109129(n+1)+A366388(n+1)-A324923(n+1)`
-/

namespace A366386.P323238817201338709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (n + 1) + (A366388 (n + 1) - A324923 (n + 1))

end

end A366386.P323238817201338709

/-! ## A366386.P13995874812929054807

`Δ[A325544(n)]+1-A317713(n+1)`
-/

namespace A366386.P13995874812929054807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 - A317713 (n + 1)

end

end A366386.P13995874812929054807

/-! ## A366386.P10061052246719427432

`A061775(n+1)-A324923(A000040(n+1))`
-/

namespace A366386.P10061052246719427432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A324923 (A000040 (n + 1)).toNat

end

end A366386.P10061052246719427432

/-! ## A366386.P17246588428544174216

`A196068(n+1)-A196047(n+1)-A324923(A000040(n+1))`
-/

namespace A366386.P17246588428544174216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196068 (n + 1) - A196047 (n + 1) - A324923 (A000040 (n + 1)).toNat

end

end A366386.P17246588428544174216

/-! ## A366386.P16957163861337547754

`∑{e}[A324922(n+1), #-1]`
-/

namespace A366386.P16957163861337547754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)

end

end A366386.P16957163861337547754

/-!
# A366387: Divide n by its smallest prime factor, then multiply with the index of that same prime; a(1) = 0 by convention.

The programs for A366387, the canonical program `A366387.P15839869359282981603` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366387 has offset 1).

The definition of A366387 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A366387.P15839869359282981603

`A032742(n+1)*A055396(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A366387

/-- `A032742(n+1)*A055396(n+1)` -/
def P15839869359282981603.Spec : Prop :=
  ∀ n, P15839869359282981603.a n = A366387 (n + 1)

theorem P15839869359282981603.correct : P15839869359282981603.Spec := by
  intro n
  simp only [A366387, Nat.add_sub_cancel]

end A366387

/-! ## A366387.P15674957015419068845

`(n+1)/A020639(n+1)*A000720(A020639(n+1))`
-/

namespace A366387.P15674957015419068845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A020639 (n + 1) : ℚ) * (A000720 (A020639 (n + 1)).toNat : ℚ)

end

end A366387.P15674957015419068845

namespace A366387

/-- `(n+1)/A020639(n+1)*A000720(A020639(n+1))` -/
def P15674957015419068845.Spec : Prop :=
  ∀ n, P15674957015419068845.a n = (A366387 (n + 1) : ℚ)

end A366387

/-! ## A366387.P6971740479641900508

`col(A285729(n+1))*A055396(n+1)`
-/

namespace A366387.P6971740479641900508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (A285729 (n + 1)).toNat : ℤ) * A055396 (n + 1)

end

end A366387.P6971740479641900508

namespace A366387

/-- `col(A285729(n+1))*A055396(n+1)` -/
def P6971740479641900508.Spec : Prop :=
  ∀ n, P6971740479641900508.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P1984270827246519849

`∑{d}[n+1, A300236(#)]*A055396(n+1)`
-/

namespace A366387.P1984270827246519849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A300236 d) * A055396 (n + 1)

end

end A366387.P1984270827246519849

namespace A366387

/-- `∑{d}[n+1, A300236(#)]*A055396(n+1)` -/
def P1984270827246519849.Spec : Prop :=
  ∀ n, P1984270827246519849.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P11455378553512995939

`A000720(A020639(n+1))*A032742(n+1)`
-/

namespace A366387.P11455378553512995939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A020639 (n + 1)).toNat * A032742 (n + 1)

end

end A366387.P11455378553512995939

namespace A366387

/-- `A000720(A020639(n+1))*A032742(n+1)` -/
def P11455378553512995939.Spec : Prop :=
  ∀ n, P11455378553512995939.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P11443104516962381009

`A032742(n+1)*A049084(sqrt(A088377(n+1)))`
-/

namespace A366387.P11443104516962381009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A049084 (SequenceMachineLib.roundAway (Real.sqrt (A088377 (n + 1) : ℝ))).toNat

end

end A366387.P11443104516962381009

namespace A366387

/-- `A032742(n+1)*A049084(sqrt(A088377(n+1)))` -/
def P11443104516962381009.Spec : Prop :=
  ∀ n, P11443104516962381009.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P4877162491611903620

`A032742(n+1)*A346698(2*A020639(n+1))`
-/

namespace A366387.P4877162491611903620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A346698 (2 * A020639 (n + 1)).toNat

end

end A366387.P4877162491611903620

namespace A366387

/-- `A032742(n+1)*A346698(2*A020639(n+1))` -/
def P4877162491611903620.Spec : Prop :=
  ∀ n, P4877162491611903620.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P8232452491719399850

`∑{d}[A020639(n+1), A056239(#)]*A032742(n+1)`
-/

namespace A366387.P8232452491719399850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n).natAbs, A056239 d) * A032742 (n + 1)

end

end A366387.P8232452491719399850

namespace A366387

/-- `∑{d}[A020639(n+1), A056239(#)]*A032742(n+1)` -/
def P8232452491719399850.Spec : Prop :=
  ∀ n, P8232452491719399850.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P6756849101468035648

`A032742(n+1)*A056239((n+1)/A032742(n+1))`
-/

namespace A366387.P6756849101468035648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A056239 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A032742 (n + 1) : ℚ))).toNat

end

end A366387.P6756849101468035648

namespace A366387

/-- `A032742(n+1)*A056239((n+1)/A032742(n+1))` -/
def P6756849101468035648.Spec : Prop :=
  ∀ n, P6756849101468035648.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P4711213356551814817

`A032742(n+1)*A286471(2*(n+1))`
-/

namespace A366387.P4711213356551814817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A286471 (2 * (n + 1))

end

end A366387.P4711213356551814817

namespace A366387

/-- `A032742(n+1)*A286471(2*(n+1))` -/
def P4711213356551814817.Spec : Prop :=
  ∀ n, P4711213356551814817.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P17388274552346144373

`A055396(n+1)*A283464(A266645(n+1))`
-/

namespace A366387.P17388274552346144373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (n + 1) * A283464 (A266645 (n + 1)).toNat

end

end A366387.P17388274552346144373

namespace A366387

/-- `A055396(n+1)*A283464(A266645(n+1))` -/
def P17388274552346144373.Spec : Prop :=
  ∀ n, P17388274552346144373.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P13450874422335595651

`A055396(n+1)*A283463(A266646(n+1))`
-/

namespace A366387.P13450874422335595651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (n + 1) * A283463 (A266646 (n + 1)).toNat

end

end A366387.P13450874422335595651

namespace A366387

/-- `A055396(n+1)*A283463(A266646(n+1))` -/
def P13450874422335595651.Spec : Prop :=
  ∀ n, P13450874422335595651.a n = A366387 (n + 1)

end A366387

/-! ## A366387.P9590575641733272803

`A032742(n+1)*A346698(A020639(n+1)²)`
-/

namespace A366387.P9590575641733272803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A346698 (A020639 (n + 1) ^ 2).toNat

end

end A366387.P9590575641733272803

namespace A366387

/-- `A032742(n+1)*A346698(A020639(n+1)²)` -/
def P9590575641733272803.Spec : Prop :=
  ∀ n, P9590575641733272803.a n = A366387 (n + 1)

end A366387

/-!
# A366388: The number of edges minus the number of leaves in the rooted tree with Matula-Goebel number n.

The programs for A366388, the canonical program `A366388.P18222890006446978556` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366388 has offset 1).

The definition of A366388 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A109129, A196050, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A366388.P18222890006446978556

`A196050(n+1)-A109129(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A366388

/-- `A196050(n+1)-A109129(n+1)` -/
def P18222890006446978556.Spec : Prop :=
  ∀ n, P18222890006446978556.a n = A366388 (n + 1)

theorem P18222890006446978556.correct : P18222890006446978556.Spec := by
  intro n
  simp only [A366388, Nat.add_sub_cancel]

end A366388

/-! ## A366388.P14757921561162203332

`row(C(A342507(n+1), 2))`
-/

namespace A366388.P14757921561162203332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A342507 (n + 1)).toNat 2)

end

end A366388.P14757921561162203332

namespace A366388

/-- `row(C(A342507(n+1), 2))` -/
def P14757921561162203332.Spec : Prop :=
  ∀ n, (P14757921561162203332.a n : ℤ) = A366388 (n + 1)

end A366388

/-! ## A366388.P4716949043097765208

`A061775(A198328(n+1))-1`
-/

namespace A366388.P4716949043097765208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (A198328 (n + 1)).toNat - 1

end

end A366388.P4716949043097765208

namespace A366388

/-- `A061775(A198328(n+1))-1` -/
def P4716949043097765208.Spec : Prop :=
  ∀ n, P4716949043097765208.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P13759460197104550876

`A122201(C(A342507(n+1), 2))`
-/

namespace A366388.P13759460197104550876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122201 (Nat.choose (A342507 (n + 1)).toNat 2)

end

end A366388.P13759460197104550876

namespace A366388

/-- `A122201(C(A342507(n+1), 2))` -/
def P13759460197104550876.Spec : Prop :=
  ∀ n, P13759460197104550876.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P15357178236092654457

`A342507(n+1)+A057428(n)`
-/

namespace A366388.P15357178236092654457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1) + A057428 n

end

end A366388.P15357178236092654457

namespace A366388

/-- `A342507(n+1)+A057428(n)` -/
def P15357178236092654457.Spec : Prop :=
  ∀ n, P15357178236092654457.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P8147177477473848827

`A342507(n+1)-A057427(n)`
-/

namespace A366388.P8147177477473848827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (n + 1) - A057427 n

end

end A366388.P8147177477473848827

namespace A366388

/-- `A342507(n+1)-A057427(n)` -/
def P8147177477473848827.Spec : Prop :=
  ∀ n, P8147177477473848827.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P2562363807042041870

`A061775(n+1)-(A109129(n+1)+1)`
-/

namespace A366388.P2562363807042041870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - (A109129 (n + 1) + 1)

end

end A366388.P2562363807042041870

namespace A366388

/-- `A061775(n+1)-(A109129(n+1)+1)` -/
def P2562363807042041870.Spec : Prop :=
  ∀ n, P2562363807042041870.a n = A366388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2562363807042041870.correct : P2562363807042041870.Spec := by
  intro n
  simp only [A366388, Nat.add_sub_cancel, A366388.P2562363807042041870.a, A366388.P18222890006446978556.a, A061775, A061775.P427790365559022256.a, A109129, A109129.P5306028924478752351.a, A196050, A196050.P11943135614677890186.a, A324922, A324922.P11869538492641672189.f1, A324922.P11869538492641672189.a, A366385, A366385.P9857088472437292857.a, A003977, A003977.P11857829048812260673.f1, A003977.P11857829048812260673.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A003963, A003963.P6853423646423809573.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A366388

/-! ## A366388.P16012134045867216506

`A325544(n+1)-(A325544(n)+A109129(n+1))`
-/

namespace A366388.P16012134045867216506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325544 (n + 1) - (A325544 n + A109129 (n + 1))

end

end A366388.P16012134045867216506

namespace A366388

/-- `A325544(n+1)-(A325544(n)+A109129(n+1))` -/
def P16012134045867216506.Spec : Prop :=
  ∀ n, P16012134045867216506.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P14015174406570522127

`A342507(2*(n+1))-1`
-/

namespace A366388.P14015174406570522127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342507 (2 * (n + 1)) - 1

end

end A366388.P14015174406570522127

namespace A366388

/-- `A342507(2*(n+1))-1` -/
def P14015174406570522127.Spec : Prop :=
  ∀ n, P14015174406570522127.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P15004090683658499607

`A009996(A342507(2*(n+1)))`
-/

namespace A366388.P15004090683658499607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009996 (A342507 (2 * (n + 1))).toNat

end

end A366388.P15004090683658499607

namespace A366388

/-- `A009996(A342507(2*(n+1)))` -/
def P15004090683658499607.Spec : Prop :=
  ∀ n, P15004090683658499607.a n = A366388 (n + 1)

end A366388

/-! ## A366388.P5790263653989778317

`col(A342507(3*(n+1))+64)`
-/

namespace A366388.P5790263653989778317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A342507 (3 * (n + 1)) + 64).toNat

end

end A366388.P5790263653989778317

namespace A366388

/-- `col(A342507(3*(n+1))+64)` -/
def P5790263653989778317.Spec : Prop :=
  ∀ n, (P5790263653989778317.a n : ℤ) = A366388 (n + 1)

end A366388

/-! ## A366388.P5221759801163436583

`A238949(A342507(n+1)!)`
-/

namespace A366388.P5221759801163436583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238949 (Nat.factorial (A342507 (n + 1)).toNat)

end

end A366388.P5221759801163436583

namespace A366388

/-- `A238949(A342507(n+1)!)` -/
def P5221759801163436583.Spec : Prop :=
  ∀ n, P5221759801163436583.a n = A366388 (n + 1)

end A366388

/-!
# A366390: Dirichlet inverse of A366389.

The programs for A366390, there is no canonical definition to state claims against.
-/

/-! ## A366390.P15116395821909438998

`(A131571(n+1)+1)*A008683(n+1)`
-/

namespace A366390.P15116395821909438998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131571 (n + 1) + 1) * A008683 (n + 1)

end

end A366390.P15116395821909438998

/-!
# A366394: a(n) is the smallest number that can be obtained by deleting n digits from A007908(n).

The programs for A366394, there is no canonical definition to state claims against.
-/

/-! ## A366394.P9624028227579908185

`floor(10^n/9)-A085980(A060884(n))`
-/

namespace A366394.P9624028227579908185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 ^ n : ℚ) / 9⌋ - A085980 (A060884 n).toNat

end

end A366394.P9624028227579908185

/-! ## A366394.P1326261855025819700

`(10^n-1)/9-A175861(A001519(n))`
-/

namespace A366394.P1326261855025819700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℚ) / 9 - (A175861 (A001519 n).toNat : ℚ)

end

end A366394.P1326261855025819700

/-! ## A366394.P589782022197013671

`A002275(A029731(n+1))%or(1, 10^n)`
-/

namespace A366394.P589782022197013671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002275 (A029731 (n + 1)).toNat) (Nat.lor 1 (10 ^ n) : ℤ)

end

end A366394.P589782022197013671

/-! ## A366394.P11209400869640292678

`A002275(A029970(n+1))%or(1, 10^n)`
-/

namespace A366394.P11209400869640292678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002275 (A029970 (n + 1)).toNat) (Nat.lor 1 (10 ^ n) : ℤ)

end

end A366394.P11209400869640292678

/-! ## A366394.P10707875750297230317

`A002275(A097855(n+1))%or(1, 10^n)`
-/

namespace A366394.P10707875750297230317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002275 (A097855 (n + 1)).toNat) (Nat.lor 1 (10 ^ n) : ℤ)

end

end A366394.P10707875750297230317

/-!
# A366395: a(n) = Sum_{k=1..n} (-1)^(k-1) * binomial(floor(n/k)+2,3).

The programs for A366395, the canonical program `A366395.P17403405076728138379` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A366395 has offset 1).

The definition of A366395 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(floor((n+1)/(#+1))+2, 3)]` (program `A366395.P17403405076728138379`, by `A366395.P17403405076728138379.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A366395.P17403405076728138379

`∑{#}[n, (-1)^#*C(floor((n+1)/(#+1))+2, 3)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A366395

/-- `∑{#}[n, (-1)^#*C(floor((n+1)/(#+1))+2, 3)]` -/
def P17403405076728138379.Spec : Prop :=
  ∀ n, P17403405076728138379.a n = A366395 (n + 1)

theorem P17403405076728138379.correct : P17403405076728138379.Spec := by
  intro n
  simp only [A366395, Nat.add_sub_cancel]

end A366395

/-! ## A366395.P7154557617074760243

`∑[-∑{d}[n+1, (-1)^((n+1)/#)*C(#+1, 2)]]`
-/

namespace A366395.P7154557617074760243
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  -(∑ d ∈ Nat.divisors (f2 n), (-1 : ℝ) ^ ((n + 1 : ℚ) / (d : ℚ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P7154557617074760243

namespace A366395

/-- `∑[-∑{d}[n+1, (-1)^((n+1)/#)*C(#+1, 2)]]` -/
def P7154557617074760243.Spec : Prop :=
  ∀ n, P7154557617074760243.a n = (A366395 (n + 1) : ℝ)

end A366395

/-! ## A366395.P16479507994399585804

`∑[A365007(1+n)]`
-/

namespace A366395.P16479507994399585804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365007 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P16479507994399585804

namespace A366395

/-- `∑[A365007(1+n)]` -/
def P16479507994399585804.Spec : Prop :=
  ∀ n, P16479507994399585804.a n = A366395 (n + 1)

end A366395

/-! ## A366395.P6054780493555039656

`∑[∑{d}[n+1, A390802(#)]]`
-/

namespace A366395.P6054780493555039656
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A390802 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P6054780493555039656

namespace A366395

/-- `∑[∑{d}[n+1, A390802(#)]]` -/
def P6054780493555039656.Spec : Prop :=
  ∀ n, P6054780493555039656.a n = A366395 (n + 1)

end A366395

/-! ## A366395.P1320556113059780659

`∑[A363969(n+1)+A346759(n+1)]`
-/

namespace A366395.P1320556113059780659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363969 (n + 1) + A346759 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P1320556113059780659

namespace A366395

/-- `∑[A363969(n+1)+A346759(n+1)]` -/
def P1320556113059780659.Spec : Prop :=
  ∀ n, P1320556113059780659.a n = A366395 (n + 1)

end A366395

/-! ## A366395.P17311576901664615869

`∑[∑{d}[n+1, A007438(#)*A048272((n+1)/#)]]`
-/

namespace A366395.P17311576901664615869
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A007438 d * A048272 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P17311576901664615869

namespace A366395

/-- `∑[∑{d}[n+1, A007438(#)*A048272((n+1)/#)]]` -/
def P17311576901664615869.Spec : Prop :=
  ∀ n, P17311576901664615869.a n = A366395 (n + 1)

end A366395

/-! ## A366395.P13211484630374366951

`∑[∑{d}[n+1, A057661(#)*A193356((n+1)/#)]]`
-/

namespace A366395.P13211484630374366951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A057661 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P13211484630374366951

namespace A366395

/-- `∑[∑{d}[n+1, A057661(#)*A193356((n+1)/#)]]` -/
def P13211484630374366951.Spec : Prop :=
  ∀ n, P13211484630374366951.a n = A366395 (n + 1)

end A366395

/-! ## A366395.P420121105341371769

`∑[∑{d}[n+1, A117212(#)*A309731((n+1)/#)]]`
-/

namespace A366395.P420121105341371769
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A117212 d * A309731 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A366395.P420121105341371769

namespace A366395

/-- `∑[∑{d}[n+1, A117212(#)*A309731((n+1)/#)]]` -/
def P420121105341371769.Spec : Prop :=
  ∀ n, P420121105341371769.a n = A366395 (n + 1)

end A366395

/-!
# A366398: a(n) is the number of distinct triangles with prime sides and whose perimeter is equal to the n-th prime.

The programs for A366398, there is no canonical definition to state claims against.
-/

/-! ## A366398.P16587267553906916693

`A070088(Δ[A007504(n)])`
-/

namespace A366398.P16587267553906916693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070088 (f1 (n + 1) - f1 n).toNat

end

end A366398.P16587267553906916693

/-!
# A366399: Triangle read by rows: T(n,k) is the number of paths traveling orthogonally on an n X k grid that visit every cell.

The programs for A366399, there is no canonical definition to state claims against.
-/

/-! ## A366399.P8814737312230925392

`A332307(A245300(n)+1)`
-/

namespace A366399.P8814737312230925392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332307 (A245300 n + 1).toNat

end

end A366399.P8814737312230925392

/-! ## A366399.P10954490995346367550

`A173675(A100851(n))`
-/

namespace A366399.P10954490995346367550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173675 (A100851 n).toNat

end

end A366399.P10954490995346367550

/-! ## A366399.P6142340651613560363

`A213373(A122366(n))`
-/

namespace A366399.P6142340651613560363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213373 (A122366 n).toNat

end

end A366399.P6142340651613560363

