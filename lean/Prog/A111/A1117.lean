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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
# A111700: Number of integers between p(n) and p(n+1) which are coprime to (p(n+1)-p(n)), where p(n) is the n-th prime.

The programs for A111700, the canonical program `A111700.P7237590889447094118` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111700 has offset 1).

The definition of A111700 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111700.P7237590889447094118

`A000010(A000040(n+2)-A000040(n+1))-1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A111700

/-- `A000010(A000040(n+2)-A000040(n+1))-1` -/
def P7237590889447094118.Spec : Prop :=
  ∀ n, P7237590889447094118.a n = A111700 (n + 1)

theorem P7237590889447094118.correct : P7237590889447094118.Spec := by
  intro n
  simp only [A111700, Nat.add_sub_cancel]

end A111700

/-! ## A111700.P6594523798842740434

`floor(round(sqrt(A001223(n+1)))²/3)`
-/

namespace A111700.P6594523798842740434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.roundAway (Real.sqrt (A001223 (n + 1) : ℝ)) ^ 2 : ℚ) / 3⌋

end

end A111700.P6594523798842740434

namespace A111700

/-- `floor(round(sqrt(A001223(n+1)))²/3)` -/
def P6594523798842740434.Spec : Prop :=
  ∀ n, P6594523798842740434.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P569879027431134001

`A072106(A001223(1+n))`
-/

namespace A111700.P569879027431134001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072106 (A001223 (1 + n)).toNat

end

end A111700.P569879027431134001

namespace A111700

/-- `A072106(A001223(1+n))` -/
def P569879027431134001.Spec : Prop :=
  ∀ n, P569879027431134001.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P6515006171547841522

`A101290(A100820(n+1))`
-/

namespace A111700.P6515006171547841522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101290 (A100820 (n + 1)).toNat

end

end A111700.P6515006171547841522

namespace A111700

/-- `A101290(A100820(n+1))` -/
def P6515006171547841522.Spec : Prop :=
  ∀ n, P6515006171547841522.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P8475381162637147870

`A085599(A125266(n+2))`
-/

namespace A111700.P8475381162637147870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085599 (A125266 (n + 2)).toNat

end

end A111700.P8475381162637147870

namespace A111700

/-- `A085599(A125266(n+2))` -/
def P8475381162637147870.Spec : Prop :=
  ∀ n, P8475381162637147870.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P7757851898754901001

`A332801(A076368(n+2))`
-/

namespace A111700.P7757851898754901001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332801 (A076368 (n + 2)).toNat

end

end A111700.P7757851898754901001

namespace A111700

/-- `A332801(A076368(n+2))` -/
def P7757851898754901001.Spec : Prop :=
  ∀ n, P7757851898754901001.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P2943876097235782479

`A109606(Δ[A000040(n+1)])`
-/

namespace A111700.P2943876097235782479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (f1 (n + 1) - f1 n).toNat

end

end A111700.P2943876097235782479

namespace A111700

/-- `A109606(Δ[A000040(n+1)])` -/
def P2943876097235782479.Spec : Prop :=
  ∀ n, P2943876097235782479.a n = A111700 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2943876097235782479.correct : P2943876097235782479.Spec := by
  intro n
  simp only [A111700, Nat.add_sub_cancel, A111700.P2943876097235782479.f1, A111700.P2943876097235782479.a, A111700.P7237590889447094118.a, A000010, A000010.P4673923239450215316.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A111700

/-! ## A111700.P4114656588756715213

`A318830(Δ[A000040(n+1)])`
-/

namespace A111700.P4114656588756715213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318830 (f1 (n + 1) - f1 n).toNat

end

end A111700.P4114656588756715213

namespace A111700

/-- `A318830(Δ[A000040(n+1)])` -/
def P4114656588756715213.Spec : Prop :=
  ∀ n, P4114656588756715213.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P4514282304656664507

`A318840(Δ[A000040(n+1)])`
-/

namespace A111700.P4514282304656664507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318840 (f1 (n + 1) - f1 n).toNat

end

end A111700.P4514282304656664507

namespace A111700

/-- `A318840(Δ[A000040(n+1)])` -/
def P4514282304656664507.Spec : Prop :=
  ∀ n, P4514282304656664507.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P14397009613748447357

`A000010(A001223(n+1))-1`
-/

namespace A111700.P14397009613748447357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A001223 (n + 1)).toNat - 1

end

end A111700.P14397009613748447357

namespace A111700

/-- `A000010(A001223(n+1))-1` -/
def P14397009613748447357.Spec : Prop :=
  ∀ n, P14397009613748447357.a n = A111700 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14397009613748447357.correct : P14397009613748447357.Spec := by
  sequence_tactic Tactics.offset_window_closers [A111700] [A111700.P14397009613748447357.a, A111700.P7237590889447094118.a] []

end A111700

/-! ## A111700.P17793755800206316979

`A078772(A000040(n+2))-1`
-/

namespace A111700.P17793755800206316979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078772 (A000040 (n + 2)).toNat - 1

end

end A111700.P17793755800206316979

namespace A111700

/-- `A078772(A000040(n+2))-1` -/
def P17793755800206316979.Spec : Prop :=
  ∀ n, P17793755800206316979.a n = A111700 (n + 1)

end A111700

/-! ## A111700.P10671674640344798098

`A000010(Δ[Δ[A007504(n)]])-1`
-/

namespace A111700.P10671674640344798098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (n + 1) - f1 n).toNat - 1

end

end A111700.P10671674640344798098

namespace A111700

/-- `A000010(Δ[Δ[A007504(n)]])-1` -/
def P10671674640344798098.Spec : Prop :=
  ∀ n, P10671674640344798098.a n = A111700 (n + 1)

end A111700

/-!
# A111701: Least integer obtained when n is divided by prime(1), then by prime(2), then by prime(3), ..., stopping as soon as one of the primes does not divide it. In particular, a(2n-1) = 2n-1.

The programs for A111701, the canonical program `A111701.P17953957090547606954` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111701 has offset 1).

The definition of A111701 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111701.P17953957090547606954

`(n+1)/A053589(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A111701

/-- `(n+1)/A053589(n+1)` -/
def P17953957090547606954.Spec : Prop :=
  ∀ n, P17953957090547606954.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P6430736767230014993

`(1+n)²/A114562(n+1)`
-/

namespace A111701.P6430736767230014993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℚ) / (A114562 (n + 1) : ℚ)

end

end A111701.P6430736767230014993

namespace A111701

/-- `(1+n)²/A114562(n+1)` -/
def P6430736767230014993.Spec : Prop :=
  ∀ n, P6430736767230014993.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P9290857043779020124

`(n+1)/∏{p}[A328479(n+1), #]`
-/

namespace A111701.P9290857043779020124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328479 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A111701.P9290857043779020124

namespace A111701

/-- `(n+1)/∏{p}[A328479(n+1), #]` -/
def P9290857043779020124.Spec : Prop :=
  ∀ n, P9290857043779020124.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P4209804534032475599

`(n+1)/(n+1-A276151(n+1))`
-/

namespace A111701.P4209804534032475599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((n + 1 : ℤ) - A276151 (n + 1) : ℚ)

end

end A111701.P4209804534032475599

namespace A111701

/-- `(n+1)/(n+1-A276151(n+1))` -/
def P4209804534032475599.Spec : Prop :=
  ∀ n, P4209804534032475599.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P3215936581801969510

`(n+1)/∏{p}[n+1, #]*A328478(∏{p}[n+1, #])`
-/

namespace A111701.P3215936581801969510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A328478 (∏ p ∈ Nat.primeFactors (f2 n), p) : ℚ)

end

end A111701.P3215936581801969510

namespace A111701

/-- `(n+1)/∏{p}[n+1, #]*A328478(∏{p}[n+1, #])` -/
def P3215936581801969510.Spec : Prop :=
  ∀ n, P3215936581801969510.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P6840789122069976219

`A087560(n+1)/A276152(n+1)`
-/

namespace A111701.P6840789122069976219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087560 (n + 1) : ℚ) / (A276152 (n + 1) : ℚ)

end

end A111701.P6840789122069976219

namespace A111701

/-- `A087560(n+1)/A276152(n+1)` -/
def P6840789122069976219.Spec : Prop :=
  ∀ n, P6840789122069976219.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P17685967854766201017

`lcm(A003557(n+1), A328478(n+1))`
-/

namespace A111701.P17685967854766201017
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A003557 (n + 1)) (A328478 (n + 1))

end

end A111701.P17685967854766201017

namespace A111701

/-- `lcm(A003557(n+1), A328478(n+1))` -/
def P17685967854766201017.Spec : Prop :=
  ∀ n, (P17685967854766201017.a n : ℤ) = A111701 (n + 1)

end A111701

/-! ## A111701.P18117283637062176629

`(n+1)/A049559(A053590(n+1)+1)`
-/

namespace A111701.P18117283637062176629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A049559 (A053590 (n + 1) + 1).toNat : ℚ)

end

end A111701.P18117283637062176629

namespace A111701

/-- `(n+1)/A049559(A053590(n+1)+1)` -/
def P18117283637062176629.Spec : Prop :=
  ∀ n, P18117283637062176629.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P13030898418455640571

`lcm(A066043(n+1), A276152(n+1))/A276152(n+1)`
-/

namespace A111701.P13030898418455640571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A066043 (n + 1)) (A276152 (n + 1)) : ℚ) / (A276152 (n + 1) : ℚ)

end

end A111701.P13030898418455640571

namespace A111701

/-- `lcm(A066043(n+1), A276152(n+1))/A276152(n+1)` -/
def P13030898418455640571.Spec : Prop :=
  ∀ n, P13030898418455640571.a n = (A111701 (n + 1) : ℚ)

end A111701

/-! ## A111701.P6675202510248033474

`(n+1)/A340346(A007947(n+1))`
-/

namespace A111701.P6675202510248033474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A340346 (A007947 (n + 1)).toNat : ℚ)

end

end A111701.P6675202510248033474

namespace A111701

/-- `(n+1)/A340346(A007947(n+1))` -/
def P6675202510248033474.Spec : Prop :=
  ∀ n, P6675202510248033474.a n = (A111701 (n + 1) : ℚ)

end A111701

/-!
# A111702: a(1) = 3, then n multiples of n such that every partial sum is a prime.

The programs for A111702, there is no canonical definition to state claims against.
-/

/-! ## A111702.P17859552166184256221

`Δ[A111703(abs(1-n)+1)%(49*n+5)]`
-/

namespace A111702.P17859552166184256221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111703 (|1 - (n : ℤ)| + 1).toNat) (49 * n + 5 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111702.P17859552166184256221

/-! ## A111702.P7737838741389353960

`Δ[A057427(n)*A111703(abs(1-n)+1)]`
-/

namespace A111702.P7737838741389353960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A111703 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111702.P7737838741389353960

/-! ## A111702.P17656129299767934463

`Δ[A111703(abs(1-n)+1)*A178489(n)]`
-/

namespace A111702.P17656129299767934463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111703 (|1 - (n : ℤ)| + 1).toNat * A178489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111702.P17656129299767934463

/-! ## A111702.P15159178311702870847

`A111703(n+1)%A111703(abs(1-n)+1)`
-/

namespace A111702.P15159178311702870847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111703 (n + 1)) (A111703 (|1 - (n : ℤ)| + 1).toNat)

end

end A111702.P15159178311702870847

/-! ## A111702.P14705376533322247644

`Δ[A111703(abs(1-n)+1)*A130654(2*n+1)]`
-/

namespace A111702.P14705376533322247644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111703 (|1 - (n : ℤ)| + 1).toNat * A130654 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111702.P14705376533322247644

/-!
# A111703: Primes arising as partial sums in A111702.

The programs for A111703, there is no canonical definition to state claims against.
-/

/-! ## A111703.P10755940338680179588

`∑[A111702(1+n)]`
-/

namespace A111703.P10755940338680179588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111702 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111703.P10755940338680179588

/-! ## A111703.P2805936535602323463

`∑[A065033(2*A111702(-xor(n, -1)))]`
-/

namespace A111703.P2805936535602323463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * A111702 (-Int.xor (n : ℤ) (-1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111703.P2805936535602323463

/-! ## A111703.P2465686151614396612

`A144433(a(n-1)-1)+A111702(n+1)` with `a(0)=3`
-/

namespace A111703.P2465686151614396612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A144433 (a (n - 1) - 1).toNat + A111702 (n + 1)

end

end A111703.P2465686151614396612

/-! ## A111703.P16117061291315915627

`A223491(lcm(2, a(n-1)))+A111702(n+1)` with `a(0)=3`
-/

namespace A111703.P16117061291315915627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A223491 (Int.lcm 2 (a (n - 1))) + A111702 (n + 1)

end

end A111703.P16117061291315915627

/-!
# A111704: a(n) = concatenation of (n times each digit of n).

The programs for A111704, there is no canonical definition to state claims against.
-/

/-! ## A111704.P4730648571763622960

`(n+1)*A111705(n+1)`
-/

namespace A111704.P4730648571763622960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A111705 (n + 1)

end

end A111704.P4730648571763622960

/-! ## A111704.P9169701979082996262

`(n+1)*∑[A131821((n+6)^3)]`
-/

namespace A111704.P9169701979082996262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131821 ((n + 6) ^ 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111704.P9169701979082996262

/-! ## A111704.P4475710188969812938

`(n+1)*∑[91%A020639(A242843(n+9))]`
-/

namespace A111704.P4475710188969812938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 91 (A020639 (A242843 (n + 9)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111704.P4475710188969812938

/-! ## A111704.P15696063988390062695

`(n+1)*(A051022(n)%A152693(n+1)+1)`
-/

namespace A111704.P15696063988390062695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (Int.tmod (A051022 n) (A152693 (n + 1)) + 1)

end

end A111704.P15696063988390062695

/-! ## A111704.P14948763416687602685

`(n+1)*A188649(A188649(A071274(n+1)))`
-/

namespace A111704.P14948763416687602685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A188649 (A188649 (A071274 (n + 1)).toNat).toNat

end

end A111704.P14948763416687602685

/-!
# A111705: a(n) = concatenation of n times each digit of n divided by n.

The programs for A111705, there is no canonical definition to state claims against.
-/

/-! ## A111705.P11070985217009878021

`A111704(n+1)/(n+1)`
-/

namespace A111705.P11070985217009878021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111704 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A111705.P11070985217009878021

/-! ## A111705.P3983186487674492427

`abs(A111704(n-log2(1/2))/xor(n, -1))`
-/

namespace A111705.P3983186487674492427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A111704 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat : ℚ) / (Int.xor (n : ℤ) (-1) : ℚ)|

end

end A111705.P3983186487674492427

/-! ## A111705.P13405849259917952852

`-(A111704(A008619(2*n))/xor(n, -1))`
-/

namespace A111705.P13405849259917952852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A111704 (A008619 (2 * n)).toNat : ℚ) / (Int.xor (n : ℤ) (-1) : ℚ))

end

end A111705.P13405849259917952852

/-! ## A111705.P7704592577049084378

`record[A111704(A008619(2*n))]/A000005(2^n)`
-/

namespace A111705.P7704592577049084378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111704 (A008619 (2 * n)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A000005 (2 ^ n) : ℚ)

end

end A111705.P7704592577049084378

/-! ## A111705.P1988339915848825362

`∑[A131821((n+6)^3)]`
-/

namespace A111705.P1988339915848825362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131821 ((n + 6) ^ 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111705.P1988339915848825362

/-!
# A111706: a(n) = concatenation of k times the k-th digit of n.

The programs for A111706, there is no canonical definition to state claims against.
-/

/-! ## A111706.P16975406954242342060

`∑[11^val(n+1, 10)]`
-/

namespace A111706.P16975406954242342060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ SequenceMachineLib.valuation (n + 1) 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111706.P16975406954242342060

/-! ## A111706.P5298606289233297749

`∑[C(11, val(n+1, 10))]`
-/

namespace A111706.P5298606289233297749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 11 (SequenceMachineLib.valuation (n + 1) 10)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111706.P5298606289233297749

/-! ## A111706.P329867341269358425

`∑[11^Δ[floor(n/10)]]`
-/

namespace A111706.P329867341269358425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 10⌋

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111706.P329867341269358425

/-! ## A111706.P5027327994372714196

`lt[floor(n/10)%2*n, n]`
-/

namespace A111706.P5027327994372714196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℚ) / 10⌋ 2 * (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A111706.P5027327994372714196

/-! ## A111706.P18414483514728371614

`2*(n+1)-(1+n)%10`
-/

namespace A111706.P18414483514728371614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (((1 + n) % 10 : ℕ) : ℤ)

end

end A111706.P18414483514728371614

/-! ## A111706.P388599857283198262

`A102491(n+2)`
-/

namespace A111706.P388599857283198262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102491 (n + 2)

end

end A111706.P388599857283198262

/-! ## A111706.P5820534802535136220

`A103205(a(n-1))+1` with `a(0)=1`
-/

namespace A111706.P5820534802535136220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A103205 (a (n - 1)).toNat + 1

end

end A111706.P5820534802535136220

/-! ## A111706.P9629935360540590471

`A169932(n+1)+1+n`
-/

namespace A111706.P9629935360540590471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169932 (n + 1) + 1 + (n : ℤ)

end

end A111706.P9629935360540590471

/-! ## A111706.P8501008532822235904

`2*(n+1)-A010879(n+1)`
-/

namespace A111706.P8501008532822235904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A010879 (n + 1)

end

end A111706.P8501008532822235904

/-!
# A111707: a(n) = Sum_{k = 1..ceiling(w/2)} d(k) * d(w+1-k), where (d(1), ..., d(w)) is the decimal expansion of n.

The programs for A111707, there is no canonical definition to state claims against.
-/

/-! ## A111707.P8284245175071793178

`A010879(n)*A010879(A082216(n))`
-/

namespace A111707.P8284245175071793178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 n * A010879 (A082216 n).toNat

end

end A111707.P8284245175071793178

/-! ## A111707.P11734689849320273322

`∏{digits}[n, #^(n+2-#)!]`
-/

namespace A111707.P11734689849320273322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x ^ Nat.factorial ((n + 2 : ℤ) - (x : ℤ)).toNat).prod

end

end A111707.P11734689849320273322

/-! ## A111707.P9343251508829954612

`A347470(A109052(n))`
-/

namespace A111707.P9343251508829954612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347470 (A109052 n).toNat

end

end A111707.P9343251508829954612

/-! ## A111707.P5796407302553764079

`A007954(A336682(A336383(n)))²`
-/

namespace A111707.P5796407302553764079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (A336682 (A336383 n).toNat).toNat ^ 2

end

end A111707.P5796407302553764079

/-!
# A111708: a(n) = n concatenated with 9's complement of n.

The programs for A111708, the canonical program `A111708.P12660484392209682792` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111708 has offset 0).

The definition of A111708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111708.P12660484392209682792

`(1+n)*(A061601(n)+n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A111708

/-- `(1+n)*(A061601(n)+n)` -/
def P12660484392209682792.Spec : Prop :=
  ∀ n, P12660484392209682792.a n = A111708 n

theorem P12660484392209682792.correct : P12660484392209682792.Spec := by
  intro n
  simp only [A111708]

end A111708

/-!
# A111709: Expansion of (x^8-x^7+x^5-x+1)*(x^4+1) / ((x+1)*(x^2+1)*(x^4-x^2+1)*(x^2-x+1)*(x^2+x+1)*(x-1)^2).

The programs for A111709, the canonical program `A111709.P16853860314271384865` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111709 has offset 0).

The definition of A111709 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+x^4-x^7+x^8+x^9-x^11+x^12)/(1-x-x^12+x^13))` (program `A111709.P16853860314271384865`, by `A111709.P16853860314271384865.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111709.P16853860314271384865

`ogf((1-x+x^4-x^7+x^8+x^9-x^11+x^12)/(1-x-x^12+x^13))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111709

/-- `ogf((1-x+x^4-x^7+x^8+x^9-x^11+x^12)/(1-x-x^12+x^13))` -/
def P16853860314271384865.Spec : Prop :=
  ∀ n, P16853860314271384865.a n = A111709 n

theorem P16853860314271384865.correct : P16853860314271384865.Spec := by
  intro n
  simp only [A111709]

end A111709

/-! ## A111709.P4120535823635281991

`A008612(∑[A135313(A035363(n))])`
-/

namespace A111709.P4120535823635281991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135313 (A035363 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111709.P4120535823635281991

namespace A111709

/-- `A008612(∑[A135313(A035363(n))])` -/
def P4120535823635281991.Spec : Prop :=
  ∀ n, P4120535823635281991.a n = A111709 n

end A111709

/-! ## A111709.P236143930083996647

`A332761(A193536(n)+A057427(n))`
-/

namespace A111709.P236143930083996647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332761 (A193536 n + A057427 n).toNat

end

end A111709.P236143930083996647

namespace A111709

/-- `A332761(A193536(n)+A057427(n))` -/
def P236143930083996647.Spec : Prop :=
  ∀ n, P236143930083996647.a n = A111709 n

end A111709

/-! ## A111709.P5013985387245701847

`A103221(A280913(A329435(n+1)²))`
-/

namespace A111709.P5013985387245701847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A280913 (A329435 (n + 1) ^ 2).toNat).toNat

end

end A111709.P5013985387245701847

namespace A111709

/-- `A103221(A280913(A329435(n+1)²))` -/
def P5013985387245701847.Spec : Prop :=
  ∀ n, P5013985387245701847.a n = A111709 n

end A111709

/-! ## A111709.P14918614689747573038

`∑{d}[A000196(n)-A330942(n), A062494(#)]`
-/

namespace A111709.P14918614689747573038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n - A330942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A062494 d

end

end A111709.P14918614689747573038

namespace A111709

/-- `∑{d}[A000196(n)-A330942(n), A062494(#)]` -/
def P14918614689747573038.Spec : Prop :=
  ∀ n, P14918614689747573038.a n = A111709 n

end A111709

/-!
# A111710: Consider the triangle shown below in which the n-th row contains the n smallest numbers greater than those in the previous row such that the arithmetic mean is an integer. Sequence contains the leading diagonal.

The programs for A111710, the canonical program `A111710.P16314698516922248771` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111710 has offset 1).

The definition of A111710 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111710.P16314698516922248771

`ogf((1+3x+x^2)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111710

/-- `ogf((1+3x+x^2)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P16314698516922248771.Spec : Prop :=
  ∀ n, P16314698516922248771.a n = A111710 (n + 1)

theorem P16314698516922248771.correct : P16314698516922248771.Spec := by
  intro n
  simp only [A111710, Nat.add_sub_cancel]

end A111710

/-! ## A111710.P13247344249113989777

`(10*(n+1)²+2*(-1)^(n+1)*(n+1)+10*(n+1)+(-1)^(n+1)-1)/16`
-/

namespace A111710.P13247344249113989777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * (n + 1) ^ 2 : ℤ) + 2 * (-1) ^ (n + 1) * (n + 1 : ℤ) + (10 * (n + 1) : ℤ) + (-1) ^ (n + 1) - 1 : ℚ) / 16

end

end A111710.P13247344249113989777

namespace A111710

/-- `(10*(n+1)²+2*(-1)^(n+1)*(n+1)+10*(n+1)+(-1)^(n+1)-1)/16` -/
def P13247344249113989777.Spec : Prop :=
  ∀ n, P13247344249113989777.a n = (A111710 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13247344249113989777.correct : P13247344249113989777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111710, Nat.add_sub_cancel, A111710.P13247344249113989777.a, A111710.P16314698516922248771.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A111710

/-! ## A111710.P11838633775361432182

`∑[∑[2-Δ[lcm(2, n)/2]]]`
-/

namespace A111710.P11838633775361432182
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 - (f3 (n + 1) - f3 n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P11838633775361432182

namespace A111710

/-- `∑[∑[2-Δ[lcm(2, n)/2]]]` -/
def P11838633775361432182.Spec : Prop :=
  ∀ n, P11838633775361432182.a n = (A111710 (n + 1) : ℚ)

end A111710

/-! ## A111710.P5633270116646520545

`∑[3/a(n-1)*∑[n]]` with `a(0)=1`
-/

namespace A111710.P5633270116646520545
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  3 / f1 (n - 1) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P5633270116646520545

namespace A111710

/-- `∑[3/a(n-1)*∑[n]]` -/
def P5633270116646520545.Spec : Prop :=
  ∀ n, P5633270116646520545.a n = (A111710 (n + 1) : ℚ)

end A111710

/-! ## A111710.P5325535821286675026

`∑[1+n+∑[n]%(n+1)]`
-/

namespace A111710.P5325535821286675026
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (n + (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P5325535821286675026

namespace A111710

/-- `∑[1+n+∑[n]%(n+1)]` -/
def P5325535821286675026.Spec : Prop :=
  ∀ n, (P5325535821286675026.a n : ℤ) = A111710 (n + 1)

end A111710

/-! ## A111710.P12813459133979518098

`∑[∑[a(n-2)-(-1)^n]]` with `a(0)=1, a(1)=2`
-/

namespace A111710.P12813459133979518098
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  f2 (n - 2) - (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P12813459133979518098

namespace A111710

/-- `∑[∑[a(n-2)-(-1)^n]]` -/
def P12813459133979518098.Spec : Prop :=
  ∀ n, P12813459133979518098.a n = A111710 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12813459133979518098.correct : P12813459133979518098.Spec := by
  sequence_tactic Tactics.keepers_merged [A111710] [A111710.P12813459133979518098.f2, A111710.P12813459133979518098.f1, A111710.P12813459133979518098.a, A111710.P16314698516922248771.a] []

end A111710

/-! ## A111710.P138319457210599471

`∑[n+1]+C(floor((n+3)/2), 2)`
-/

namespace A111710.P138319457210599471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose ⌊(n + 3 : ℚ) / 2⌋.toNat 2

end

end A111710.P138319457210599471

namespace A111710

/-- `∑[n+1]+C(floor((n+3)/2), 2)` -/
def P138319457210599471.Spec : Prop :=
  ∀ n, (P138319457210599471.a n : ℤ) = A111710 (n + 1)

end A111710

/-! ## A111710.P15651129392815983110

`∑[gcd(n+3, floor((n+3)/2))+n]`
-/

namespace A111710.P15651129392815983110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 3 : ℤ) ⌊(n + 3 : ℚ) / 2⌋ + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P15651129392815983110

namespace A111710

/-- `∑[gcd(n+3, floor((n+3)/2))+n]` -/
def P15651129392815983110.Spec : Prop :=
  ∀ n, (P15651129392815983110.a n : ℤ) = A111710 (n + 1)

end A111710

/-! ## A111710.P2579963713284068976

`∑[2*(n+1)-gcd(n+1, ∑[n])]`
-/

namespace A111710.P2579963713284068976
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P2579963713284068976

namespace A111710

/-- `∑[2*(n+1)-gcd(n+1, ∑[n])]` -/
def P2579963713284068976.Spec : Prop :=
  ∀ n, P2579963713284068976.a n = A111710 (n + 1)

end A111710

/-! ## A111710.P11486693203036858619

`∑[a(n-2)+5]-a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A111710.P11486693203036858619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) + 5

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A111710.P11486693203036858619

namespace A111710

/-- `∑[a(n-2)+5]-a(n-1)` -/
def P11486693203036858619.Spec : Prop :=
  ∀ n, P11486693203036858619.a n = A111710 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11486693203036858619.correct : P11486693203036858619.Spec := by
  sequence_tactic Tactics.keepers_merged [A111710] [A111710.P11486693203036858619.f1, A111710.P11486693203036858619.a, A111710.P16314698516922248771.a] []

end A111710

/-! ## A111710.P11742033544064301013

`floor(5*((n+1)/2)²-a(n-1))` with `a(0)=1`
-/

namespace A111710.P11742033544064301013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊5 * ((n + 1 : ℚ) / 2) ^ 2 - (a (n - 1) : ℚ)⌋

end

end A111710.P11742033544064301013

namespace A111710

/-- `floor(5*((n+1)/2)²-a(n-1))` -/
def P11742033544064301013.Spec : Prop :=
  ∀ n, P11742033544064301013.a n = A111710 (n + 1)

end A111710

/-! ## A111710.P7683502525311044561

`floor(5/(2/(n+1))²)-a(n-1)` with `a(0)=1`
-/

namespace A111710.P7683502525311044561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊5 / (2 / (n + 1 : ℚ)) ^ 2⌋ - a (n - 1)

end

end A111710.P7683502525311044561

namespace A111710

/-- `floor(5/(2/(n+1))²)-a(n-1)` -/
def P7683502525311044561.Spec : Prop :=
  ∀ n, P7683502525311044561.a n = A111710 (n + 1)

end A111710

/-! ## A111710.P15331836536769272441

`∑[∑[5-a(n-1)]-a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A111710.P15331836536769272441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  5 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P15331836536769272441

namespace A111710

/-- `∑[∑[5-a(n-1)]-a(n-1)]` -/
def P15331836536769272441.Spec : Prop :=
  ∀ n, P15331836536769272441.a n = A111710 (n + 1)

end A111710

/-! ## A111710.P16323155404741294215

`A085787(n+1)`
-/

namespace A111710.P16323155404741294215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 (n + 1)

end

end A111710.P16323155404741294215

namespace A111710

/-- `A085787(n+1)` -/
def P16323155404741294215.Spec : Prop :=
  ∀ n, P16323155404741294215.a n = A111710 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16323155404741294215.correct : P16323155404741294215.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111710, Nat.add_sub_cancel, A111710.P16323155404741294215.a, A111710.P16314698516922248771.a, A085787, A085787.P15793213974452487297.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111710

/-! ## A111710.P11201318688174166572

`∑[A080512(n+1)]`
-/

namespace A111710.P11201318688174166572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080512 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P11201318688174166572

namespace A111710

/-- `∑[A080512(n+1)]` -/
def P11201318688174166572.Spec : Prop :=
  ∀ n, P11201318688174166572.a n = A111710 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11201318688174166572.correct : P11201318688174166572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111710, Nat.add_sub_cancel, A111710.P11201318688174166572.f1, A111710.P11201318688174166572.a, A111710.P16314698516922248771.a, A080512, A080512.P58491541858882156.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111710

/-! ## A111710.P9286512048093559052

`record[A085787(abs(1-n))]`
-/

namespace A111710.P9286512048093559052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111710.P9286512048093559052

namespace A111710

/-- `record[A085787(abs(1-n))]` -/
def P9286512048093559052.Spec : Prop :=
  ∀ n, P9286512048093559052.a n = A111710 (n + 1)

end A111710

/-! ## A111710.P13759608903255842695

`∑[A106832(n+1)/2]`
-/

namespace A111710.P13759608903255842695
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106832 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P13759608903255842695

namespace A111710

/-- `∑[A106832(n+1)/2]` -/
def P13759608903255842695.Spec : Prop :=
  ∀ n, P13759608903255842695.a n = (A111710 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13759608903255842695.correct : P13759608903255842695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111710, Nat.add_sub_cancel, A111710.P13759608903255842695.f1, A111710.P13759608903255842695.a, A111710.P16314698516922248771.a, A106832, A106832.P9330382667277418725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111710

/-! ## A111710.P9437565440248857275

`(n+1)²-A211539(n)`
-/

namespace A111710.P9437565440248857275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A211539 n

end

end A111710.P9437565440248857275

namespace A111710

/-- `(n+1)²-A211539(n)` -/
def P9437565440248857275.Spec : Prop :=
  ∀ n, P9437565440248857275.a n = A111710 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9437565440248857275.correct : P9437565440248857275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111710, Nat.add_sub_cancel, A111710.P9437565440248857275.a, A111710.P16314698516922248771.a, A211539, A211539.P10983255820154818639.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111710

/-! ## A111710.P5527219114604903114

`A165157(n+1)+∑[n]`
-/

namespace A111710.P5527219114604903114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165157 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A111710.P5527219114604903114

namespace A111710

/-- `A165157(n+1)+∑[n]` -/
def P5527219114604903114.Spec : Prop :=
  ∀ n, P5527219114604903114.a n = A111710 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5527219114604903114.correct : P5527219114604903114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111710] [A111710.P5527219114604903114.f1, A111710.P5527219114604903114.a, A111710.P16314698516922248771.a] [A165157, A165157.P4182987027322002924.a]

end A111710

/-! ## A111710.P2596416026922639709

`(n+1)²-∑[A065423(n+1)]`
-/

namespace A111710.P2596416026922639709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111710.P2596416026922639709

namespace A111710

/-- `(n+1)²-∑[A065423(n+1)]` -/
def P2596416026922639709.Spec : Prop :=
  ∀ n, P2596416026922639709.a n = A111710 (n + 1)

end A111710

/-!
# A111711: Leading column of triangle mentioned in A111710.

The programs for A111711, the canonical program `A111711.P3275032020224457499` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111711 has offset 1).

The definition of A111711 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111711.P17121833228379768447

`ogf((1+x+x^2+x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A111711.P17121833228379768447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1, 1] [1, -1, -2, 2, 1, -1] n

end

end A111711.P17121833228379768447

namespace A111711

/-- `ogf((1+x+x^2+x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P17121833228379768447.Spec : Prop :=
  ∀ n, P17121833228379768447.a n = A111711 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17121833228379768447.correct : P17121833228379768447.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111711, Nat.add_sub_cancel, A111711.P17121833228379768447.a, A111711.P3275032020224457499.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A111711

/-! ## A111711.P16575163641886350066

`(10*(n+1)*n+(-1)^(n+1)*(1-2*(n+1))+15)/16`
-/

namespace A111711.P16575163641886350066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * (n + 1) * n : ℤ) + (-1) ^ (n + 1) * (1 - (2 * (n + 1) : ℤ)) + 15 : ℚ) / 16

end

end A111711.P16575163641886350066

namespace A111711

/-- `(10*(n+1)*n+(-1)^(n+1)*(1-2*(n+1))+15)/16` -/
def P16575163641886350066.Spec : Prop :=
  ∀ n, P16575163641886350066.a n = (A111711 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16575163641886350066.correct : P16575163641886350066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A111711, Nat.add_sub_cancel, A111711.P16575163641886350066.a, A111711.P3275032020224457499.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A111711, Nat.add_sub_cancel, A111711.P16575163641886350066.a, A111711.P3275032020224457499.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A111711

/-! ## A111711.P3275032020224457499

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=8, a(4)=14`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111711

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P3275032020224457499.Spec : Prop :=
  ∀ n, P3275032020224457499.a n = A111711 (n + 1)

theorem P3275032020224457499.correct : P3275032020224457499.Spec := by
  intro n
  simp only [A111711, Nat.add_sub_cancel]

end A111711

/-! ## A111711.P16329763462199474728

`∑[or(1, n)]+C(floor(n/2), 2)`
-/

namespace A111711.P16329763462199474728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2

end

end A111711.P16329763462199474728

namespace A111711

/-- `∑[or(1, n)]+C(floor(n/2), 2)` -/
def P16329763462199474728.Spec : Prop :=
  ∀ n, (P16329763462199474728.a n : ℤ) = A111711 (n + 1)

end A111711

/-! ## A111711.P9258869733437160793

`∑[2*n-gcd(n, ∑[n])]+1`
-/

namespace A111711.P9258869733437160793
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111711.P9258869733437160793

namespace A111711

/-- `∑[2*n-gcd(n, ∑[n])]+1` -/
def P9258869733437160793.Spec : Prop :=
  ∀ n, P9258869733437160793.a n = A111711 (n + 1)

end A111711

/-! ## A111711.P220364964550034045

`∑[2*n-lcm(2, n)/2]+1`
-/

namespace A111711.P220364964550034045
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) - (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A111711.P220364964550034045

namespace A111711

/-- `∑[2*n-lcm(2, n)/2]+1` -/
def P220364964550034045.Spec : Prop :=
  ∀ n, P220364964550034045.a n = (A111711 (n + 1) : ℚ)

end A111711

/-! ## A111711.P14029316582841454010

`∑[3/a(n-1)*C(n, 2)]` with `a(0)=1, a(1)=1`
-/

namespace A111711.P14029316582841454010
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 / f1 (n - 1) * (Nat.choose n 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P14029316582841454010

namespace A111711

/-- `∑[3/a(n-1)*C(n, 2)]` -/
def P14029316582841454010.Spec : Prop :=
  ∀ n, P14029316582841454010.a n = (A111711 (n + 1) : ℚ)

end A111711

/-! ## A111711.P17743836955597414687

`∑[floor(C(n, a(n-1))/2+n)]` with `a(0)=1`
-/

namespace A111711.P17743836955597414687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(Nat.choose n (f1 (n - 1)).toNat : ℚ) / 2 + (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P17743836955597414687

namespace A111711

/-- `∑[floor(C(n, a(n-1))/2+n)]` -/
def P17743836955597414687.Spec : Prop :=
  ∀ n, P17743836955597414687.a n = A111711 (n + 1)

end A111711

/-! ## A111711.P11403098974905219041

`∑[a(n-2)/(1-2/n)]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A111711.P11403098974905219041
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  f1 (n - 2) / (1 - 2 / (n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P11403098974905219041

namespace A111711

/-- `∑[a(n-2)/(1-2/n)]` -/
def P11403098974905219041.Spec : Prop :=
  ∀ n, P11403098974905219041.a n = (A111711 (n + 1) : ℚ)

end A111711

/-! ## A111711.P6796949325326693390

`∑[5-a(n-1)]+a(n-2)-2` with `a(0)=1, a(1)=2`
-/

namespace A111711.P6796949325326693390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (a (n - 2) - 2)

end

end A111711.P6796949325326693390

namespace A111711

/-- `∑[5-a(n-1)]+a(n-2)-2` -/
def P6796949325326693390.Spec : Prop :=
  ∀ n, P6796949325326693390.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6796949325326693390.correct : P6796949325326693390.Spec := by
  sequence_tactic Tactics.keepers_merged [A111711] [A111711.P6796949325326693390.f1, A111711.P6796949325326693390.a, A111711.P3275032020224457499.a] []

end A111711

/-! ## A111711.P3183095705299597793

`∑[5-a(n-1)]-(2-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A111711.P3183095705299597793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  5 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (2 - a (n - 2))

end

end A111711.P3183095705299597793

namespace A111711

/-- `∑[5-a(n-1)]-(2-a(n-2))` -/
def P3183095705299597793.Spec : Prop :=
  ∀ n, P3183095705299597793.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3183095705299597793.correct : P3183095705299597793.Spec := by
  sequence_tactic Tactics.keepers_merged [A111711] [A111711.P3183095705299597793.f1, A111711.P3183095705299597793.a, A111711.P3275032020224457499.a] []

end A111711

/-! ## A111711.P13428052324238943669

`∑[A257143(n)]`
-/

namespace A111711.P13428052324238943669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257143 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P13428052324238943669

namespace A111711

/-- `∑[A257143(n)]` -/
def P13428052324238943669.Spec : Prop :=
  ∀ n, P13428052324238943669.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13428052324238943669.correct : P13428052324238943669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111711] [A111711.P13428052324238943669.f1, A111711.P13428052324238943669.a, A111711.P3275032020224457499.a] [A257143, A257143.P16077465447306700189.a]

end A111711

/-! ## A111711.P17298293335579862992

`A085787(n)+1`
-/

namespace A111711.P17298293335579862992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 n + 1

end

end A111711.P17298293335579862992

namespace A111711

/-- `A085787(n)+1` -/
def P17298293335579862992.Spec : Prop :=
  ∀ n, P17298293335579862992.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17298293335579862992.correct : P17298293335579862992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111711] [A111711.P17298293335579862992.a, A111711.P3275032020224457499.a] [A085787, A085787.P15793213974452487297.a]

end A111711

/-! ## A111711.P843429053251575337

`∑[abs(A280167(n))]`
-/

namespace A111711.P843429053251575337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A280167 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P843429053251575337

namespace A111711

/-- `∑[abs(A280167(n))]` -/
def P843429053251575337.Spec : Prop :=
  ∀ n, P843429053251575337.a n = A111711 (n + 1)

end A111711

/-! ## A111711.P7311259291232744991

`ceil(A247643(n)/2)`
-/

namespace A111711.P7311259291232744991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A247643 n : ℚ) / 2⌉

end

end A111711.P7311259291232744991

namespace A111711

/-- `ceil(A247643(n)/2)` -/
def P7311259291232744991.Spec : Prop :=
  ∀ n, P7311259291232744991.a n = A111711 (n + 1)

end A111711

/-! ## A111711.P12235454339151962199

`∑[A184418(n)-n]`
-/

namespace A111711.P12235454339151962199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184418 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P12235454339151962199

namespace A111711

/-- `∑[A184418(n)-n]` -/
def P12235454339151962199.Spec : Prop :=
  ∀ n, P12235454339151962199.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12235454339151962199.correct : P12235454339151962199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111711] [A111711.P12235454339151962199.f1, A111711.P12235454339151962199.a, A111711.P3275032020224457499.a] [A184418, A184418.P558784470050211911.a]

end A111711

/-! ## A111711.P320790177254800582

`A273368(n)/4+1`
-/

namespace A111711.P320790177254800582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273368 n : ℚ) / 4 + 1

end

end A111711.P320790177254800582

namespace A111711

/-- `A273368(n)/4+1` -/
def P320790177254800582.Spec : Prop :=
  ∀ n, P320790177254800582.a n = (A111711 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P320790177254800582.correct : P320790177254800582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111711] [A111711.P320790177254800582.a, A111711.P3275032020224457499.a] [A273368, A273368.P9948727436950837733.a]

end A111711

/-! ## A111711.P1797143274009372480

`A210977(n+1)-n`
-/

namespace A111711.P1797143274009372480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210977 (n + 1) - (n : ℤ)

end

end A111711.P1797143274009372480

namespace A111711

/-- `A210977(n+1)-n` -/
def P1797143274009372480.Spec : Prop :=
  ∀ n, P1797143274009372480.a n = A111711 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1797143274009372480.correct : P1797143274009372480.Spec := by
  sequence_tactic Tactics.window7_closers_references [A111711] [A111711.P1797143274009372480.a, A111711.P3275032020224457499.a] [A210977, A210977.P3830443690950206102.a]

end A111711

/-! ## A111711.P15592793107936787957

`A080512(n)+a(n-1)` with `a(0)=1`
-/

namespace A111711.P15592793107936787957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A080512 n + a (n - 1)

end

end A111711.P15592793107936787957

namespace A111711

/-- `A080512(n)+a(n-1)` -/
def P15592793107936787957.Spec : Prop :=
  ∀ n, P15592793107936787957.a n = A111711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15592793107936787957.correct : P15592793107936787957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111711] [A111711.P15592793107936787957.a, A111711.P3275032020224457499.a] [A080512, A080512.P58491541858882156.a]

end A111711

/-! ## A111711.P2353301276701971860

`∑[A004277(n)-gcd(n, ∑[n])]`
-/

namespace A111711.P2353301276701971860
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111711.P2353301276701971860

namespace A111711

/-- `∑[A004277(n)-gcd(n, ∑[n])]` -/
def P2353301276701971860.Spec : Prop :=
  ∀ n, P2353301276701971860.a n = A111711 (n + 1)

end A111711

/-!
# A111712: Arithmetic mean of the n-th row of triangle mentioned in A111710.

The programs for A111712, the canonical program `A111712.P5924832502542303436` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111712 has offset 1).

The definition of A111712 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111712.P739881755898129096

`ogf((1+2x+x^2+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A111712.P739881755898129096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 0, 1] [1, -1, -2, 2, 1, -1] n

end

end A111712.P739881755898129096

namespace A111712

/-- `ogf((1+2x+x^2+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P739881755898129096.Spec : Prop :=
  ∀ n, P739881755898129096.a n = A111712 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P739881755898129096.correct : P739881755898129096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111712, Nat.add_sub_cancel, A111712.P739881755898129096.a, A111712.P5924832502542303436.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A111712

/-! ## A111712.P5924832502542303436

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=10, a(4)=16`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111712

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P5924832502542303436.Spec : Prop :=
  ∀ n, P5924832502542303436.a n = A111712 (n + 1)

theorem P5924832502542303436.correct : P5924832502542303436.Spec := by
  intro n
  simp only [A111712, Nat.add_sub_cancel]

end A111712

/-! ## A111712.P15462082296940713939

`A111711(n+1)+floor((n+1)/2)`
-/

namespace A111712.P15462082296940713939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111711 (n + 1) + ⌊(n + 1 : ℚ) / 2⌋

end

end A111712.P15462082296940713939

namespace A111712

/-- `A111711(n+1)+floor((n+1)/2)` -/
def P15462082296940713939.Spec : Prop :=
  ∀ n, P15462082296940713939.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P16687247395318878609

`∑[n+1]+C(floor(n/2), 2)`
-/

namespace A111712.P16687247395318878609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2

end

end A111712.P16687247395318878609

namespace A111712

/-- `∑[n+1]+C(floor(n/2), 2)` -/
def P16687247395318878609.Spec : Prop :=
  ∀ n, (P16687247395318878609.a n : ℤ) = A111712 (n + 1)

end A111712

/-! ## A111712.P1207174626958411730

`n²-∑[(n-2)/gcd(2, n)]`
-/

namespace A111712.P1207174626958411730
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P1207174626958411730

namespace A111712

/-- `n²-∑[(n-2)/gcd(2, n)]` -/
def P1207174626958411730.Spec : Prop :=
  ∀ n, P1207174626958411730.a n = (A111712 (n + 1) : ℚ)

end A111712

/-! ## A111712.P579616409898778677

`floor(a(n-2)+5*n/2)` with `a(0)=1, a(1)=3`
-/

namespace A111712.P579616409898778677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ⌊(a (n - 2) : ℚ) + 5 * ((n : ℚ) / 2)⌋

end

end A111712.P579616409898778677

namespace A111712

/-- `floor(a(n-2)+5*n/2)` -/
def P579616409898778677.Spec : Prop :=
  ∀ n, P579616409898778677.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P3722442311196917722

`∪[∑[n+2], ∑[n]]+∑[n+1]-n`
-/

namespace A111712.P3722442311196917722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = x) n + ∑ j ∈ Finset.range (n + 1), f5 j : ℕ) : ℤ) - (n : ℤ)

end

end A111712.P3722442311196917722

namespace A111712

/-- `∪[∑[n+2], ∑[n]]+∑[n+1]-n` -/
def P3722442311196917722.Spec : Prop :=
  ∀ n, P3722442311196917722.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P8142861118319152190

`∑[(n*C(3*n, 2))%comp[3*n]+1]`
-/

namespace A111712.P8142861118319152190
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.choose (3 * n) 2 % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P8142861118319152190

namespace A111712

/-- `∑[(n*C(3*n, 2))%comp[3*n]+1]` -/
def P8142861118319152190.Spec : Prop :=
  ∀ n, (P8142861118319152190.a n : ℤ) = A111712 (n + 1)

end A111712

/-! ## A111712.P12261325397498118654

`∑[(n/2)^∑[(-1)^n]+n+1]-n`
-/

namespace A111712.P12261325397498118654
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ) + (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℚ)

end

end A111712.P12261325397498118654

namespace A111712

/-- `∑[(n/2)^∑[(-1)^n]+n+1]-n` -/
def P12261325397498118654.Spec : Prop :=
  ∀ n, P12261325397498118654.a n = (A111712 (n + 1) : ℚ)

end A111712

/-! ## A111712.P3620005235654397239

`abs(n-∑[A071054(n)])`
-/

namespace A111712.P3620005235654397239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A111712.P3620005235654397239

namespace A111712

/-- `abs(n-∑[A071054(n)])` -/
def P3620005235654397239.Spec : Prop :=
  ∀ n, P3620005235654397239.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P2676278022364438191

`∑[gcd(n, A065033(n))+n]`
-/

namespace A111712.P2676278022364438191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A065033 n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P2676278022364438191

namespace A111712

/-- `∑[gcd(n, A065033(n))+n]` -/
def P2676278022364438191.Spec : Prop :=
  ∀ n, (P2676278022364438191.a n : ℤ) = A111712 (n + 1)

end A111712

/-! ## A111712.P5380507725907563712

`A195013(n)+a(n-1)` with `a(0)=1`
-/

namespace A111712.P5380507725907563712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A195013 n + a (n - 1)

end

end A111712.P5380507725907563712

namespace A111712

/-- `A195013(n)+a(n-1)` -/
def P5380507725907563712.Spec : Prop :=
  ∀ n, P5380507725907563712.a n = A111712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5380507725907563712.correct : P5380507725907563712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111712] [A111712.P5380507725907563712.a, A111712.P5924832502542303436.a] [A195013, A195013.P8773584190457477827.a]

end A111712

/-! ## A111712.P14693832246674817972

`∑[A028310(A142150(n))+n]`
-/

namespace A111712.P14693832246674817972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A142150 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P14693832246674817972

namespace A111712

/-- `∑[A028310(A142150(n))+n]` -/
def P14693832246674817972.Spec : Prop :=
  ∀ n, P14693832246674817972.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P9841068919911792849

`∪[A140066(n+1), A005891(n)]`
-/

namespace A111712.P9841068919911792849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140066 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A111712.P9841068919911792849

namespace A111712

/-- `∪[A140066(n+1), A005891(n)]` -/
def P9841068919911792849.Spec : Prop :=
  ∀ n, (P9841068919911792849.a n : ℤ) = A111712 (n + 1)

end A111712

/-! ## A111712.P18305515558091355644

`∑[abs(A004277(n)-A006370(n))]`
-/

namespace A111712.P18305515558091355644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A004277 n - A006370 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P18305515558091355644

namespace A111712

/-- `∑[abs(A004277(n)-A006370(n))]` -/
def P18305515558091355644.Spec : Prop :=
  ∀ n, P18305515558091355644.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P4594546397411094831

`∑[A000007(n)+2*n-A029578(n)]`
-/

namespace A111712.P4594546397411094831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (2 * n : ℤ) - A029578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P4594546397411094831

namespace A111712

/-- `∑[A000007(n)+2*n-A029578(n)]` -/
def P4594546397411094831.Spec : Prop :=
  ∀ n, P4594546397411094831.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P12923140675055706608

`∑[A057979(C(2, n)+n+1)+n]`
-/

namespace A111712.P12923140675055706608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (Nat.choose 2 n + (n + 1)) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P12923140675055706608

namespace A111712

/-- `∑[A057979(C(2, n)+n+1)+n]` -/
def P12923140675055706608.Spec : Prop :=
  ∀ n, P12923140675055706608.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P9658420117666063779

`∑[A152271(A014681(n))+n]`
-/

namespace A111712.P9658420117666063779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 (A014681 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P9658420117666063779

namespace A111712

/-- `∑[A152271(A014681(n))+n]` -/
def P9658420117666063779.Spec : Prop :=
  ∀ n, P9658420117666063779.a n = A111712 (n + 1)

end A111712

/-! ## A111712.P5676343341661333682

`∑[A057979(n+1)+A028310(n)]`
-/

namespace A111712.P5676343341661333682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (n + 1) + A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P5676343341661333682

namespace A111712

/-- `∑[A057979(n+1)+A028310(n)]` -/
def P5676343341661333682.Spec : Prop :=
  ∀ n, P5676343341661333682.a n = A111712 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5676343341661333682.correct : P5676343341661333682.Spec := by
  sequence_tactic Tactics.window7_closers_references [A111712] [A111712.P5676343341661333682.f1, A111712.P5676343341661333682.a, A111712.P5924832502542303436.a] [A028310, A028310.P18130301328277559831.a, A057979, A057979.P16537735927241777837.a]

end A111712

/-! ## A111712.P10528249580171005939

`∑[A110654(n)+A110654(A257088(n))]`
-/

namespace A111712.P10528249580171005939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A110654 (A257088 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111712.P10528249580171005939

namespace A111712

/-- `∑[A110654(n)+A110654(A257088(n))]` -/
def P10528249580171005939.Spec : Prop :=
  ∀ n, P10528249580171005939.a n = A111712 (n + 1)

end A111712

/-!
# A111713: Number of reduced tree pairs of n-carets.

The programs for A111713, there is no canonical definition to state claims against.
-/

/-! ## A111713.P442966988496823642

`A004524(∑[A141371(n+1)-(n-1)])`
-/

namespace A111713.P442966988496823642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141371 (n + 1) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111713.P442966988496823642

/-! ## A111713.P11991815996055606266

`A002264(A137972(n)+A115216(n))`
-/

namespace A111713.P11991815996055606266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A137972 n + A115216 n).toNat

end

end A111713.P11991815996055606266

/-!
# A111715: Sum of the squares of the first n squarefree numbers.

The programs for A111715, there is no canonical definition to state claims against.
-/

/-! ## A111715.P11658470212680725307

`∑[eq[1, ∏{e}[n, #]]²]`
-/

namespace A111715.P11658470212680725307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111715.P11658470212680725307

/-! ## A111715.P13037495064829614072

`∑[lt[∏{e}[n, #], 2]²]`
-/

namespace A111715.P13037495064829614072
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111715.P13037495064829614072

/-! ## A111715.P16880971345158162692

`∑[record[n*∏{p}[n, #]]]`
-/

namespace A111715.P16880971345158162692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∏ p ∈ Nat.primeFactors (f3 n), p)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111715.P16880971345158162692

/-! ## A111715.P17256276488147148275

`∑[eq[1, ∏{e}[n, #-1]]]`
-/

namespace A111715.P17256276488147148275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), ((Nat.factorization (f4 n) p : ℤ) - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111715.P17256276488147148275

/-! ## A111715.P17150295127015749671

`∑[record[(n/∏{e}[n, #])²]]`
-/

namespace A111715.P17150295127015749671
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p : ℕ) : ℚ)) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111715.P17150295127015749671

/-!
# A111721: a(n) = a(n-1) + a(n-2) + 5 where a(0) = a(1) = 1.

The programs for A111721, the canonical program `A111721.P8996990318149202434` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111721 has offset 0).

The definition of A111721 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+5` (program `A111721.P8996990318149202434`, by `A111721.P8996990318149202434.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111721.P9627371575905572103

`ogf((1-x+5x^2)/(1-2x+x^3))`
-/

namespace A111721.P9627371575905572103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 5] [1, -2, 0, 1] n

end

end A111721.P9627371575905572103

namespace A111721

/-- `ogf((1-x+5x^2)/(1-2x+x^3))` -/
def P9627371575905572103.Spec : Prop :=
  ∀ n, P9627371575905572103.a n = A111721 n

/-- Found by the tactic `generating_function`. -/
theorem P9627371575905572103.correct : P9627371575905572103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111721, Nat.add_sub_cancel, A111721.P9627371575905572103.a, A111721.P8996990318149202434.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A111721

/-! ## A111721.P8996990318149202434

`a(n-1)+a(n-2)+5` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111721

/-- `a(n-1)+a(n-2)+5` -/
def P8996990318149202434.Spec : Prop :=
  ∀ n, (P8996990318149202434.a n : ℤ) = A111721 n

theorem P8996990318149202434.correct : P8996990318149202434.Spec := by
  intro n
  simp only [A111721]

end A111721

/-! ## A111721.P15233660895990166233

`6*A000045(n+1)-5`
-/

namespace A111721.P15233660895990166233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A000045 (n + 1) - 5

end

end A111721.P15233660895990166233

namespace A111721

/-- `6*A000045(n+1)-5` -/
def P15233660895990166233.Spec : Prop :=
  ∀ n, P15233660895990166233.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15233660895990166233.correct : P15233660895990166233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P15233660895990166233.a, A111721.P8996990318149202434.a] [A000045, A000045.P11838749114346432762.a]

end A111721

/-! ## A111721.P344694725708747044

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=7`
-/

namespace A111721.P344694725708747044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A111721.P344694725708747044

namespace A111721

/-- `2*a(n-1)-a(n-3)` -/
def P344694725708747044.Spec : Prop :=
  ∀ n, P344694725708747044.a n = A111721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P344694725708747044.correct : P344694725708747044.Spec := by
  sequence_tactic Tactics.keepers_merged [A111721] [A111721.P344694725708747044.a, A111721.P8996990318149202434.a] []

end A111721

/-! ## A111721.P3426777146052099356

`∑[a(n-1)-ceil(-a(n-2))]` with `a(0)=1, a(1)=0, a(2)=6`

`ceil` is left out, it is the identity on integers.
-/

namespace A111721.P3426777146052099356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 6] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111721.P3426777146052099356

namespace A111721

/-- `∑[a(n-1)-ceil(-a(n-2))]` -/
def P3426777146052099356.Spec : Prop :=
  ∀ n, P3426777146052099356.a n = A111721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3426777146052099356.correct : P3426777146052099356.Spec := by
  sequence_tactic Tactics.keepers_merged [A111721] [A111721.P3426777146052099356.f1, A111721.P3426777146052099356.a, A111721.P8996990318149202434.a] []

end A111721

/-! ## A111721.P6094442646933338577

`a(n-1)-floor(a(n-3)-a(n-1))` with `a(0)=1, a(1)=1, a(2)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A111721.P6094442646933338577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7] fun n a =>
  a (n - 1) - (a (n - 3) - a (n - 1))

end

end A111721.P6094442646933338577

namespace A111721

/-- `a(n-1)-floor(a(n-3)-a(n-1))` -/
def P6094442646933338577.Spec : Prop :=
  ∀ n, P6094442646933338577.a n = A111721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6094442646933338577.correct : P6094442646933338577.Spec := by
  sequence_tactic Tactics.keepers_merged [A111721] [A111721.P6094442646933338577.a, A111721.P8996990318149202434.a] []

end A111721

/-! ## A111721.P1093610511309732277

`2*A111314(n)-1`
-/

namespace A111721.P1093610511309732277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111314 n - 1

end

end A111721.P1093610511309732277

namespace A111721

/-- `2*A111314(n)-1` -/
def P1093610511309732277.Spec : Prop :=
  ∀ n, P1093610511309732277.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1093610511309732277.correct : P1093610511309732277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P1093610511309732277.a, A111721.P8996990318149202434.a] [A111314, A111314.P12517068158908780936.a]

end A111721

/-! ## A111721.P18279961648674547834

`A022089(n+1)-5`
-/

namespace A111721.P18279961648674547834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022089 (n + 1) - 5

end

end A111721.P18279961648674547834

namespace A111721

/-- `A022089(n+1)-5` -/
def P18279961648674547834.Spec : Prop :=
  ∀ n, P18279961648674547834.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18279961648674547834.correct : P18279961648674547834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P18279961648674547834.a, A111721.P8996990318149202434.a] [A022089, A022089.P2526634343507700002.a, A000045, A000045.P11838749114346432762.a]

end A111721

/-! ## A111721.P9686018211939470016

`3*A001595(n)-2`
-/

namespace A111721.P9686018211939470016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001595 n - 2

end

end A111721.P9686018211939470016

namespace A111721

/-- `3*A001595(n)-2` -/
def P9686018211939470016.Spec : Prop :=
  ∀ n, P9686018211939470016.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9686018211939470016.correct : P9686018211939470016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P9686018211939470016.a, A111721.P8996990318149202434.a] [A001595, A001595.P7415644279485961533.a]

end A111721

/-! ## A111721.P4118903806555512949

`2*A377628(n)-3`
-/

namespace A111721.P4118903806555512949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A377628 n - 3

end

end A111721.P4118903806555512949

namespace A111721

/-- `2*A377628(n)-3` -/
def P4118903806555512949.Spec : Prop :=
  ∀ n, P4118903806555512949.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4118903806555512949.correct : P4118903806555512949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P4118903806555512949.a, A111721.P8996990318149202434.a] [A377628, A377628.P5901676351159437754.a]

end A111721

/-! ## A111721.P9759365493559995870

`A192958(n)+2*n`
-/

namespace A111721.P9759365493559995870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192958 n + (2 * n : ℤ)

end

end A111721.P9759365493559995870

namespace A111721

/-- `A192958(n)+2*n` -/
def P9759365493559995870.Spec : Prop :=
  ∀ n, P9759365493559995870.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9759365493559995870.correct : P9759365493559995870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P9759365493559995870.a, A111721.P8996990318149202434.a] [A192958, A192958.P1520078472035309085.a]

end A111721

/-! ## A111721.P15293220390585635255

`∑[3*A006355(n)]-2`
-/

namespace A111721.P15293220390585635255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A111721.P15293220390585635255

namespace A111721

/-- `∑[3*A006355(n)]-2` -/
def P15293220390585635255.Spec : Prop :=
  ∀ n, P15293220390585635255.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15293220390585635255.correct : P15293220390585635255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P15293220390585635255.f1, A111721.P15293220390585635255.a, A111721.P8996990318149202434.a] [A006355, A006355.P1385237304681338080.a]

end A111721

/-! ## A111721.P1677161369504593047

`3*A019274(n+1)+1`
-/

namespace A111721.P1677161369504593047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A019274 (n + 1) + 1

end

end A111721.P1677161369504593047

namespace A111721

/-- `3*A019274(n+1)+1` -/
def P1677161369504593047.Spec : Prop :=
  ∀ n, P1677161369504593047.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1677161369504593047.correct : P1677161369504593047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P1677161369504593047.a, A111721.P8996990318149202434.a] [A019274, A019274.P14139806031149399444.a]

end A111721

/-! ## A111721.P1306380365278487475

`A210678(n)-A065220(n)`
-/

namespace A111721.P1306380365278487475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n - A065220 n

end

end A111721.P1306380365278487475

namespace A111721

/-- `A210678(n)-A065220(n)` -/
def P1306380365278487475.Spec : Prop :=
  ∀ n, P1306380365278487475.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1306380365278487475.correct : P1306380365278487475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P1306380365278487475.a, A111721.P8996990318149202434.a] [A065220, A065220.P6653459094866898540.a, A210678, A210678.P13397637260736914319.a, A000045, A000045.P11838749114346432762.a]

end A111721

/-! ## A111721.P8781777546178101339

`A192969(n)-A210673(n)`
-/

namespace A111721.P8781777546178101339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n - A210673 n

end

end A111721.P8781777546178101339

namespace A111721

/-- `A192969(n)-A210673(n)` -/
def P8781777546178101339.Spec : Prop :=
  ∀ n, P8781777546178101339.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8781777546178101339.correct : P8781777546178101339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P8781777546178101339.a, A111721.P8996990318149202434.a] [A192969, A192969.P7873228549813334430.a, A210673, A210673.P16713211653767744176.a]

end A111721

/-! ## A111721.P1727558995751701463

`A210731(n)+1-A065220(n)`
-/

namespace A111721.P1727558995751701463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + (1 - A065220 n)

end

end A111721.P1727558995751701463

namespace A111721

/-- `A210731(n)+1-A065220(n)` -/
def P1727558995751701463.Spec : Prop :=
  ∀ n, P1727558995751701463.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1727558995751701463.correct : P1727558995751701463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P1727558995751701463.a, A111721.P8996990318149202434.a] [A065220, A065220.P6653459094866898540.a, A210731, A210731.P15806880978871814020.a, A000045, A000045.P11838749114346432762.a]

end A111721

/-! ## A111721.P11188110410604490388

`A182415(n)+A212804(n)-1`
-/

namespace A111721.P11188110410604490388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + (A212804 n - 1)

end

end A111721.P11188110410604490388

namespace A111721

/-- `A182415(n)+A212804(n)-1` -/
def P11188110410604490388.Spec : Prop :=
  ∀ n, P11188110410604490388.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11188110410604490388.correct : P11188110410604490388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P11188110410604490388.a, A111721.P8996990318149202434.a] [A182415, A182415.P17969464901256259987.a, A212804, A212804.P11720252403142705008.a]

end A111721

/-! ## A111721.P885901937469813553

`A192761(n)+1-A210673(n)`
-/

namespace A111721.P885901937469813553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192761 n + (1 - A210673 n)

end

end A111721.P885901937469813553

namespace A111721

/-- `A192761(n)+1-A210673(n)` -/
def P885901937469813553.Spec : Prop :=
  ∀ n, P885901937469813553.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P885901937469813553.correct : P885901937469813553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P885901937469813553.a, A111721.P8996990318149202434.a] [A192761, A192761.P3688288370924065045.a, A210673, A210673.P16713211653767744176.a]

end A111721

/-! ## A111721.P12053897072760257035

`A000032(n)+A171516(n)-2`
-/

namespace A111721.P12053897072760257035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A171516 n - 2)

end

end A111721.P12053897072760257035

namespace A111721

/-- `A000032(n)+A171516(n)-2` -/
def P12053897072760257035.Spec : Prop :=
  ∀ n, P12053897072760257035.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12053897072760257035.correct : P12053897072760257035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P12053897072760257035.a, A111721.P8996990318149202434.a] [A000032, A000032.P8352177345629330861.a, A171516, A171516.P3433251004724366765.a]

end A111721

/-! ## A111721.P4582584001978275863

`A182415(n)+A000071(n+1)-A000045(n)`
-/

namespace A111721.P4582584001978275863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182415 n + A000071 (n + 1) - A000045 n

end

end A111721.P4582584001978275863

namespace A111721

/-- `A182415(n)+A000071(n+1)-A000045(n)` -/
def P4582584001978275863.Spec : Prop :=
  ∀ n, P4582584001978275863.a n = A111721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4582584001978275863.correct : P4582584001978275863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111721] [A111721.P4582584001978275863.a, A111721.P8996990318149202434.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A182415, A182415.P17969464901256259987.a]

end A111721

/-!
# A111723: Number of partitions of an n-set with an odd number of blocks of size 1.

The programs for A111723, there is no canonical definition to state claims against.
-/

/-! ## A111723.P14653086670450582680

`record[A095149(n)]-A111724(n+1)`
-/

namespace A111723.P14653086670450582680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P14653086670450582680

/-! ## A111723.P14223401854373043787

`record[A108087(n)]-A111724(n+1)`
-/

namespace A111723.P14223401854373043787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P14223401854373043787

/-! ## A111723.P2042185458460881354

`record[A186020(n)]-A111724(n+1)`
-/

namespace A111723.P2042185458460881354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P2042185458460881354

/-! ## A111723.P11116672216774919574

`record[A212431(n)]-A111724(n+1)`
-/

namespace A111723.P11116672216774919574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P11116672216774919574

/-! ## A111723.P14066761944985812954

`record[A327884(n)]-A111724(n+1)`
-/

namespace A111723.P14066761944985812954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327884 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P14066761944985812954

/-! ## A111723.P11350599951219355770

`record[A346500(n)]-A111724(n+1)`
-/

namespace A111723.P11350599951219355770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346500 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111724 (n + 1)

end

end A111723.P11350599951219355770

/-! ## A111723.P6303732451975869996

`A000110(n+1)-A111724(n+1)`
-/

namespace A111723.P6303732451975869996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (n + 1) - A111724 (n + 1)

end

end A111723.P6303732451975869996

/-! ## A111723.P14443535480183114773

`A111724(n+1)-A126617(n+1)`
-/

namespace A111723.P14443535480183114773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111724 (n + 1) - A126617 (n + 1)

end

end A111723.P14443535480183114773

/-!
# A111724: Number of partitions of an n-set with an even number of blocks of size 1.

The programs for A111724, there is no canonical definition to state claims against.
-/

/-! ## A111724.P13929158870763451250

`A224271(1+n)-A126617(n)`
-/

namespace A111724.P13929158870763451250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224271 (1 + n) - A126617 n

end

end A111724.P13929158870763451250

/-! ## A111724.P6280013183418565169

`record[A095149(n)]-A111723(n+1)`
-/

namespace A111724.P6280013183418565169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P6280013183418565169

/-! ## A111724.P4314881612679974205

`record[A108087(n)]-A111723(n+1)`
-/

namespace A111724.P4314881612679974205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P4314881612679974205

/-! ## A111724.P17691154353191529161

`record[A186020(n)]-A111723(n+1)`
-/

namespace A111724.P17691154353191529161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P17691154353191529161

/-! ## A111724.P1729422335516770568

`record[A212431(n)]-A111723(n+1)`
-/

namespace A111724.P1729422335516770568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212431 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P1729422335516770568

/-! ## A111724.P16556148654641688428

`record[A327884(n)]-A111723(n+1)`
-/

namespace A111724.P16556148654641688428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327884 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P16556148654641688428

/-! ## A111724.P5691948692791554206

`record[A346500(n)]-A111723(n+1)`
-/

namespace A111724.P5691948692791554206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346500 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A111723 (n + 1)

end

end A111724.P5691948692791554206

/-! ## A111724.P1862302195230935964

`A000110(n+1)-A111723(n+1)`
-/

namespace A111724.P1862302195230935964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (n + 1) - A111723 (n + 1)

end

end A111724.P1862302195230935964

/-! ## A111724.P13278689493843278056

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A224271(#+1)]`
-/

namespace A111724.P13278689493843278056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A224271 (k + 1) : ℚ)

end

end A111724.P13278689493843278056

/-!
# A111725: Number of residues modulo n of the maximum order.

The programs for A111725, there is no canonical definition to state claims against.
-/

/-! ## A111725.P15640946339663458066

`A265120(∑[A066800(n+1)])`
-/

namespace A111725.P15640946339663458066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265120 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A111725.P15640946339663458066

/-! ## A111725.P728341681828327481

`A252911(A162578(1+n))`
-/

namespace A111725.P728341681828327481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252911 (A162578 (1 + n)).toNat

end

end A111725.P728341681828327481

/-! ## A111725.P6432416685063934932

`A247349(A188881(n+1))`
-/

namespace A111725.P6432416685063934932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247349 (A188881 (n + 1)).toNat

end

end A111725.P6432416685063934932

/-! ## A111725.P17794157639947490937

`A302257(A077168(n))`
-/

namespace A111725.P17794157639947490937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302257 (A077168 n).toNat

end

end A111725.P17794157639947490937

/-! ## A111725.P15495670005105734347

`A308972(A398760(n+1))`
-/

namespace A111725.P15495670005105734347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308972 (A398760 (n + 1)).toNat

end

end A111725.P15495670005105734347

/-!
# A111726: Values of m corresponding to A111227.

The programs for A111726, there is no canonical definition to state claims against.
-/

/-! ## A111726.P10454075028683892548

`A019294(A111227(n+1))`
-/

namespace A111726.P10454075028683892548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019294 (A111227 (n + 1)).toNat

end

end A111726.P10454075028683892548

/-!
# A111732: Sum of the squares of the first n nonsquarefree numbers (A013929).

The programs for A111732, there is no canonical definition to state claims against.
-/

/-! ## A111732.P3775143201714574072

`∑[comp[∏{p}[n, #]]²]`
-/

namespace A111732.P3775143201714574072
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111732.P3775143201714574072

/-! ## A111732.P4244137167723270223

`∑[record[A105570(n)²]]`
-/

namespace A111732.P4244137167723270223
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111732.P4244137167723270223

/-! ## A111732.P17568278930153439074

`∑[comp[A364900(n)]²]`
-/

namespace A111732.P17568278930153439074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364900 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111732.P17568278930153439074

/-! ## A111732.P7690291650790756850

`∑[comp[A005117(n+1)]²]`
-/

namespace A111732.P7690291650790756850
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111732.P7690291650790756850

/-! ## A111732.P12678093492110814942

`∑[comp[A007913(n+1)]²]`
-/

namespace A111732.P12678093492110814942
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111732.P12678093492110814942

/-!
# A111733: a(n) = a(n-1) + a(n-2) + 7 where a(0) = a(1) = 1.

The programs for A111733, the canonical program `A111733.P2359672636634858164` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111733 has offset 0).

The definition of A111733 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+7` (program `A111733.P2359672636634858164`, by `A111733.P2359672636634858164.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111733.P17525117275676416617

`ogf((1-x+7x^2)/(1-2x+x^3))`
-/

namespace A111733.P17525117275676416617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 7] [1, -2, 0, 1] n

end

end A111733.P17525117275676416617

namespace A111733

/-- `ogf((1-x+7x^2)/(1-2x+x^3))` -/
def P17525117275676416617.Spec : Prop :=
  ∀ n, P17525117275676416617.a n = A111733 n

/-- Found by the tactic `generating_function`. -/
theorem P17525117275676416617.correct : P17525117275676416617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111733, Nat.add_sub_cancel, A111733.P17525117275676416617.a, A111733.P2359672636634858164.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A111733

/-! ## A111733.P2359672636634858164

`a(n-1)+a(n-2)+7` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111733

/-- `a(n-1)+a(n-2)+7` -/
def P2359672636634858164.Spec : Prop :=
  ∀ n, (P2359672636634858164.a n : ℤ) = A111733 n

theorem P2359672636634858164.correct : P2359672636634858164.Spec := by
  intro n
  simp only [A111733]

end A111733

/-! ## A111733.P15646399701592123949

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=9`
-/

namespace A111733.P15646399701592123949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 9] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A111733.P15646399701592123949

namespace A111733

/-- `2*a(n-1)-a(n-3)` -/
def P15646399701592123949.Spec : Prop :=
  ∀ n, P15646399701592123949.a n = A111733 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15646399701592123949.correct : P15646399701592123949.Spec := by
  sequence_tactic Tactics.keepers_merged [A111733] [A111733.P15646399701592123949.a, A111733.P2359672636634858164.a] []

end A111733

/-! ## A111733.P11034966748459865486

`8*A000045(n+1)-7`
-/

namespace A111733.P11034966748459865486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A000045 (n + 1) - 7

end

end A111733.P11034966748459865486

namespace A111733

/-- `8*A000045(n+1)-7` -/
def P11034966748459865486.Spec : Prop :=
  ∀ n, P11034966748459865486.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11034966748459865486.correct : P11034966748459865486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P11034966748459865486.a, A111733.P2359672636634858164.a] [A000045, A000045.P11838749114346432762.a]

end A111733

/-! ## A111733.P1112926304876405165

`7+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A111733.P1112926304876405165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  7 + a (n - 1) + a (n - 2)

end

end A111733.P1112926304876405165

namespace A111733

/-- `7+a(n-1)+a(n-2)` -/
def P1112926304876405165.Spec : Prop :=
  ∀ n, (P1112926304876405165.a n : ℤ) = A111733 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1112926304876405165.correct : P1112926304876405165.Spec := by
  intro n
  simp only [A111733, Nat.add_sub_cancel, A111733.P1112926304876405165.a, A111733.P2359672636634858164.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A111733

/-! ## A111733.P16108291021344846380

`a(n-1)-xor(7, -a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A111733.P16108291021344846380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - Int.xor 7 (-a (n - 2))

end

end A111733.P16108291021344846380

namespace A111733

/-- `a(n-1)-xor(7, -a(n-2))` -/
def P16108291021344846380.Spec : Prop :=
  ∀ n, P16108291021344846380.a n = A111733 n

end A111733

/-! ## A111733.P3427375532905462841

`A022091(n+1)-7`
-/

namespace A111733.P3427375532905462841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 (n + 1) - 7

end

end A111733.P3427375532905462841

namespace A111733

/-- `A022091(n+1)-7` -/
def P3427375532905462841.Spec : Prop :=
  ∀ n, P3427375532905462841.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3427375532905462841.correct : P3427375532905462841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P3427375532905462841.a, A111733.P2359672636634858164.a] [A022091, A022091.P8466803900234881799.a, A000045, A000045.P11838749114346432762.a]

end A111733

/-! ## A111733.P12387060262377114910

`4*A001595(n)-3`
-/

namespace A111733.P12387060262377114910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001595 n - 3

end

end A111733.P12387060262377114910

namespace A111733

/-- `4*A001595(n)-3` -/
def P12387060262377114910.Spec : Prop :=
  ∀ n, P12387060262377114910.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12387060262377114910.correct : P12387060262377114910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P12387060262377114910.a, A111733.P2359672636634858164.a] [A001595, A001595.P7415644279485961533.a]

end A111733

/-! ## A111733.P1071061431360593244

`2*A022403(n)-5`
-/

namespace A111733.P1071061431360593244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022403 n - 5

end

end A111733.P1071061431360593244

namespace A111733

/-- `2*A022403(n)-5` -/
def P1071061431360593244.Spec : Prop :=
  ∀ n, P1071061431360593244.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1071061431360593244.correct : P1071061431360593244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P1071061431360593244.a, A111733.P2359672636634858164.a] [A022403, A022403.P9976567656786197575.a]

end A111733

/-! ## A111733.P16701234226217215801

`2*Δ[A192952(n)]-1`
-/

namespace A111733.P16701234226217215801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) - 1

end

end A111733.P16701234226217215801

namespace A111733

/-- `2*Δ[A192952(n)]-1` -/
def P16701234226217215801.Spec : Prop :=
  ∀ n, P16701234226217215801.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16701234226217215801.correct : P16701234226217215801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P16701234226217215801.f1, A111733.P16701234226217215801.a, A111733.P2359672636634858164.a] [A192952, A192952.P9322582250482871052.a]

end A111733

/-! ## A111733.P9887722264498261797

`4*A019274(n+1)+1`
-/

namespace A111733.P9887722264498261797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A019274 (n + 1) + 1

end

end A111733.P9887722264498261797

namespace A111733

/-- `4*A019274(n+1)+1` -/
def P9887722264498261797.Spec : Prop :=
  ∀ n, P9887722264498261797.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9887722264498261797.correct : P9887722264498261797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P9887722264498261797.a, A111733.P2359672636634858164.a] [A019274, A019274.P14139806031149399444.a]

end A111733

/-! ## A111733.P11415243671285355208

`8*A000071(n+1)+1`
-/

namespace A111733.P11415243671285355208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A000071 (n + 1) + 1

end

end A111733.P11415243671285355208

namespace A111733

/-- `8*A000071(n+1)+1` -/
def P11415243671285355208.Spec : Prop :=
  ∀ n, P11415243671285355208.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11415243671285355208.correct : P11415243671285355208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P11415243671285355208.a, A111733.P2359672636634858164.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A111733

/-! ## A111733.P13117337592758486789

`a(n-1)+4*A006355(n)` with `a(0)=1`
-/

namespace A111733.P13117337592758486789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 4 * A006355 n

end

end A111733.P13117337592758486789

namespace A111733

/-- `a(n-1)+4*A006355(n)` -/
def P13117337592758486789.Spec : Prop :=
  ∀ n, P13117337592758486789.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13117337592758486789.correct : P13117337592758486789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P13117337592758486789.a, A111733.P2359672636634858164.a] [A006355, A006355.P1385237304681338080.a]

end A111733

/-! ## A111733.P13454958145405853599

`A210729(n)-A210673(n)`
-/

namespace A111733.P13454958145405853599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210729 n - A210673 n

end

end A111733.P13454958145405853599

namespace A111733

/-- `A210729(n)-A210673(n)` -/
def P13454958145405853599.Spec : Prop :=
  ∀ n, P13454958145405853599.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13454958145405853599.correct : P13454958145405853599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P13454958145405853599.a, A111733.P2359672636634858164.a] [A210673, A210673.P16713211653767744176.a, A210729, A210729.P9558890215228474818.a]

end A111733

/-! ## A111733.P917621080751616669

`A111721(n)+A019274(n+1)`
-/

namespace A111733.P917621080751616669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111721 n + A019274 (n + 1)

end

end A111733.P917621080751616669

namespace A111733

/-- `A111721(n)+A019274(n+1)` -/
def P917621080751616669.Spec : Prop :=
  ∀ n, P917621080751616669.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P917621080751616669.correct : P917621080751616669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P917621080751616669.a, A111733.P2359672636634858164.a] [A019274, A019274.P14139806031149399444.a, A111721, A111721.P8996990318149202434.a]

end A111733

/-! ## A111733.P394080006739213569

`A210675(n)+1-A210673(n)`
-/

namespace A111733.P394080006739213569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210675 n + (1 - A210673 n)

end

end A111733.P394080006739213569

namespace A111733

/-- `A210675(n)+1-A210673(n)` -/
def P394080006739213569.Spec : Prop :=
  ∀ n, P394080006739213569.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P394080006739213569.correct : P394080006739213569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P394080006739213569.a, A111733.P2359672636634858164.a] [A210673, A210673.P16713211653767744176.a, A210675, A210675.P1225516485260691960.a]

end A111733

/-! ## A111733.P10430398347491446428

`2*A171516(n)-A001588(n)`
-/

namespace A111733.P10430398347491446428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A171516 n - A001588 n

end

end A111733.P10430398347491446428

namespace A111733

/-- `2*A171516(n)-A001588(n)` -/
def P10430398347491446428.Spec : Prop :=
  ∀ n, P10430398347491446428.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10430398347491446428.correct : P10430398347491446428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P10430398347491446428.a, A111733.P2359672636634858164.a] [A001588, A001588.P17789746109592414280.a, A171516, A171516.P3433251004724366765.a]

end A111733

/-! ## A111733.P5322524622531518976

`A192960(n)-2*A210673(n)`
-/

namespace A111733.P5322524622531518976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 n - 2 * A210673 n

end

end A111733.P5322524622531518976

namespace A111733

/-- `A192960(n)-2*A210673(n)` -/
def P5322524622531518976.Spec : Prop :=
  ∀ n, P5322524622531518976.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5322524622531518976.correct : P5322524622531518976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P5322524622531518976.a, A111733.P2359672636634858164.a] [A192960, A192960.P12818881350754432385.a, A210673, A210673.P16713211653767744176.a]

end A111733

/-! ## A111733.P2236565906747814868

`A022313(n+1)-A187179(n+2)`
-/

namespace A111733.P2236565906747814868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022313 (n + 1) - A187179 (n + 2)

end

end A111733.P2236565906747814868

namespace A111733

/-- `A022313(n+1)-A187179(n+2)` -/
def P2236565906747814868.Spec : Prop :=
  ∀ n, P2236565906747814868.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2236565906747814868.correct : P2236565906747814868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P2236565906747814868.a, A111733.P2359672636634858164.a] [A022313, A022313.P12092447351323080129.a, A187179, A187179.P8637583078986797248.a]

end A111733

/-! ## A111733.P7848982998016387736

`A210729(n)+A210729(n)-A192960(n)`
-/

namespace A111733.P7848982998016387736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210729 n + (A210729 n - A192960 n)

end

end A111733.P7848982998016387736

namespace A111733

/-- `A210729(n)+A210729(n)-A192960(n)` -/
def P7848982998016387736.Spec : Prop :=
  ∀ n, P7848982998016387736.a n = A111733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7848982998016387736.correct : P7848982998016387736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111733] [A111733.P7848982998016387736.a, A111733.P2359672636634858164.a] [A192960, A192960.P12818881350754432385.a, A210729, A210729.P9558890215228474818.a]

end A111733

/-!
# A111734: Expansion of (1-x)*(2*x^2+2*x+1) / ((x^2-x-1)*(x^2+x+1)).

The programs for A111734, the canonical program `A111734.P7498938481571769222` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111734 has offset 1).

The definition of A111734 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-1-x+2x^3)/(1+2x+x^2-x^4))` (program `A111734.P7498938481571769222`, by `A111734.P7498938481571769222.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A111734.P7498938481571769222

`ogf((-1-x+2x^3)/(1+2x+x^2-x^4))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111734

/-- `ogf((-1-x+2x^3)/(1+2x+x^2-x^4))` -/
def P7498938481571769222.Spec : Prop :=
  ∀ n, P7498938481571769222.a n = A111734 (n + 1)

theorem P7498938481571769222.correct : P7498938481571769222.Spec := by
  intro n
  simp only [A111734, Nat.add_sub_cancel]

end A111734

/-! ## A111734.P495135364154829237

`(-1)^(n+1)/2*A007039(n+1)`
-/

namespace A111734.P495135364154829237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 1) : ℚ) / 2 * (A007039 (n + 1) : ℚ)

end

end A111734.P495135364154829237

namespace A111734

/-- `(-1)^(n+1)/2*A007039(n+1)` -/
def P495135364154829237.Spec : Prop :=
  ∀ n, P495135364154829237.a n = (A111734 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P495135364154829237.correct : P495135364154829237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111734] [A111734.P495135364154829237.a, A111734.P7498938481571769222.a] [A007039, A007039.P410524086066766333.a]

end A111734

/-! ## A111734.P4227379648675872862

`A061084(n)-(a(n-1)-(char[1]-a(n-2)))` with `a(0)=-1, a(1)=1`
-/

namespace A111734.P4227379648675872862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n a =>
  A061084 n - (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A111734.P4227379648675872862

namespace A111734

/-- `A061084(n)-(a(n-1)-(char[1]-a(n-2)))` -/
def P4227379648675872862.Spec : Prop :=
  ∀ n, P4227379648675872862.a n = A111734 (n + 1)

end A111734

/-! ## A111734.P12314175265102162575

`Δ[A112469(n)+A106511(n)]`
-/

namespace A111734.P12314175265102162575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112469 n + A106511 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A111734.P12314175265102162575

namespace A111734

/-- `Δ[A112469(n)+A106511(n)]` -/
def P12314175265102162575.Spec : Prop :=
  ∀ n, P12314175265102162575.a n = A111734 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12314175265102162575.correct : P12314175265102162575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111734, Nat.add_sub_cancel, A111734.P12314175265102162575.f1, A111734.P12314175265102162575.a, A111734.P7498938481571769222.a, A106511, A106511.P12246738515813669141.a, A112469, A112469.P390399600049466155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [-1, -1, 0, 2] [1, 2, 1, 0, -1] [1, 0, -2, 1] [1, 2, -1, -3, -1, 1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 2, 1] [1, 2, 1, 0, -1] [1, 0, -2, 1] [1, 2, -1, -3, -1, 1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 2, 1] [1, 2, 1, 0, -1] [1, 0, -2, 1] [1, 2, -1, -3, -1, 1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A111734

/-!
# A111735: Distance between k*(n-th prime) and next prime, k=3 case.

The programs for A111735, the canonical program `A111735.P13841724041236737776` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111735 has offset 1).

The definition of A111735 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111735.P13841724041236737776

`A370009(n+1)-A001748(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111735

/-- `A370009(n+1)-A001748(n+1)` -/
def P13841724041236737776.Spec : Prop :=
  ∀ n, P13841724041236737776.a n = A111735 (n + 1)

theorem P13841724041236737776.correct : P13841724041236737776.Spec := by
  intro n
  simp only [A111735, Nat.add_sub_cancel]

end A111735

/-! ## A111735.P10190543514254471513

`A370009(n+1)%A000040(n+1)`
-/

namespace A111735.P10190543514254471513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A370009 (n + 1)) (A000040 (n + 1))

end

end A111735.P10190543514254471513

namespace A111735

/-- `A370009(n+1)%A000040(n+1)` -/
def P10190543514254471513.Spec : Prop :=
  ∀ n, P10190543514254471513.a n = A111735 (n + 1)

end A111735

/-! ## A111735.P10324355698437093577

`A151800(A370008(n+1))-A001748(n+1)`
-/

namespace A111735.P10324355698437093577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A370008 (n + 1)).toNat - A001748 (n + 1)

end

end A111735.P10324355698437093577

namespace A111735

/-- `A151800(A370008(n+1))-A001748(n+1)` -/
def P10324355698437093577.Spec : Prop :=
  ∀ n, P10324355698437093577.a n = A111735 (n + 1)

end A111735

/-! ## A111735.P16979383772377003188

`A007920(3*p?[xor(1, n)+1])`
-/

namespace A111735.P16979383772377003188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111735.P16979383772377003188

namespace A111735

/-- `A007920(3*p?[xor(1, n)+1])` -/
def P16979383772377003188.Spec : Prop :=
  ∀ n, P16979383772377003188.a n = A111735 (n + 1)

end A111735

/-! ## A111735.P16918534958411405726

`A013632(3*p?[xor(1, n)+1])`
-/

namespace A111735.P16918534958411405726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111735.P16918534958411405726

namespace A111735

/-- `A013632(3*p?[xor(1, n)+1])` -/
def P16918534958411405726.Spec : Prop :=
  ∀ n, P16918534958411405726.a n = A111735 (n + 1)

end A111735

/-! ## A111735.P8640926495171029915

`A053542(A163489(n+1))`
-/

namespace A111735.P8640926495171029915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053542 (A163489 (n + 1)).toNat

end

end A111735.P8640926495171029915

namespace A111735

/-- `A053542(A163489(n+1))` -/
def P8640926495171029915.Spec : Prop :=
  ∀ n, P8640926495171029915.a n = A111735 (n + 1)

end A111735

/-!
# A111736: Distance between k*(n-th prime) and next prime, k=4 case.

The programs for A111736, there is no canonical definition to state claims against.
-/

/-! ## A111736.P12685146728513449292

`A370011(n+1)-A001749(n+1)`
-/

namespace A111736.P12685146728513449292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370011 (n + 1) - A001749 (n + 1)

end

end A111736.P12685146728513449292

/-! ## A111736.P14034007469727538922

`A060266(4*p?[round(8*n/7)]/2)`
-/

namespace A111736.P14034007469727538922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060266 (SequenceMachineLib.roundAway ((4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2)).toNat

end

end A111736.P14034007469727538922

/-! ## A111736.P17641389053550722693

`A007920(4*p?[xor(1, n)+1])`
-/

namespace A111736.P17641389053550722693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111736.P17641389053550722693

/-! ## A111736.P16371237057082201853

`A013632(4*p?[xor(1, n)+1])`
-/

namespace A111736.P16371237057082201853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111736.P16371237057082201853

/-!
# A111737: Distance between k*(n-th prime) and next prime, k=5 case.

The programs for A111737, the canonical program `A111737.P5999545701186017771` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111737 has offset 1).

The definition of A111737 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 303 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111737.P13097885917324817225

`A007920(5*p?[xor(1, n)+1])`
-/

namespace A111737.P13097885917324817225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (5 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111737.P13097885917324817225

namespace A111737

/-- `A007920(5*p?[xor(1, n)+1])` -/
def P13097885917324817225.Spec : Prop :=
  ∀ n, P13097885917324817225.a n = A111737 (n + 1)

end A111737

/-! ## A111737.P5999545701186017771

`A013632(5*p?[xor(1, n)+1])`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A111737

/-- `A013632(5*p?[xor(1, n)+1])` -/
def P5999545701186017771.Spec : Prop :=
  ∀ n, P5999545701186017771.a n = A111737 (n + 1)

theorem P5999545701186017771.correct : P5999545701186017771.Spec := by
  intro n
  simp only [A111737, Nat.add_sub_cancel]

end A111737

/-!
# A111738: Distance between k*(n-th prime) and next prime, k=6 case.

The programs for A111738, the canonical program `A111738.P5078444431760926607` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111738 has offset 1).

The definition of A111738 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 470 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111738.P5078444431760926607

`A060266(3*p?[abs(xor(n, -2))])`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111738

/-- `A060266(3*p?[abs(xor(n, -2))])` -/
def P5078444431760926607.Spec : Prop :=
  ∀ n, P5078444431760926607.a n = A111738 (n + 1)

theorem P5078444431760926607.correct : P5078444431760926607.Spec := by
  intro n
  simp only [A111738, Nat.add_sub_cancel]

end A111738

/-! ## A111738.P12574578250147463464

`A013632(6*p?[xor(1, n)+1])`
-/

namespace A111738.P12574578250147463464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (6 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111738.P12574578250147463464

namespace A111738

/-- `A013632(6*p?[xor(1, n)+1])` -/
def P12574578250147463464.Spec : Prop :=
  ∀ n, P12574578250147463464.a n = A111738 (n + 1)

end A111738

/-! ## A111738.P8656187851401753519

`A007920(3*2*p?[abs(xor(n, -2))])`
-/

namespace A111738.P8656187851401753519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (3 * (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))).toNat

end

end A111738.P8656187851401753519

namespace A111738

/-- `A007920(3*2*p?[abs(xor(n, -2))])` -/
def P8656187851401753519.Spec : Prop :=
  ∀ n, P8656187851401753519.a n = A111738 (n + 1)

end A111738

/-! ## A111738.P10720694672686516258

`A071960(A330410(n+1))`
-/

namespace A111738.P10720694672686516258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071960 (A330410 (n + 1)).toNat

end

end A111738.P10720694672686516258

namespace A111738

/-- `A071960(A330410(n+1))` -/
def P10720694672686516258.Spec : Prop :=
  ∀ n, P10720694672686516258.a n = A111738 (n + 1)

end A111738

/-!
# A111739: Distance between k*(n-th prime) and next prime, k=7 case.

The programs for A111739, the canonical program `A111739.P2337404656181389244` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111739 has offset 1).

The definition of A111739 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1676 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111739.P2337404656181389244

`A151800(A272470(n+1))-A272470(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A111739

/-- `A151800(A272470(n+1))-A272470(n+1)` -/
def P2337404656181389244.Spec : Prop :=
  ∀ n, P2337404656181389244.a n = A111739 (n + 1)

theorem P2337404656181389244.correct : P2337404656181389244.Spec := by
  intro n
  simp only [A111739, Nat.add_sub_cancel]

end A111739

/-! ## A111739.P3165226038863955723

`A151800(7*A000040(n+1))-7*A000040(n+1)`
-/

namespace A111739.P3165226038863955723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (7 * A000040 (n + 1)).toNat - 7 * A000040 (n + 1)

end

end A111739.P3165226038863955723

namespace A111739

/-- `A151800(7*A000040(n+1))-7*A000040(n+1)` -/
def P3165226038863955723.Spec : Prop :=
  ∀ n, P3165226038863955723.a n = A111739 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3165226038863955723.correct : P3165226038863955723.Spec := by
  sequence_tactic Tactics.offset_window_closers [A111739] [A111739.P3165226038863955723.a, A111739.P2337404656181389244.a] []

end A111739

/-! ## A111739.P15882164677470494323

`A007920(7*p?[xor(1, n)+1])`
-/

namespace A111739.P15882164677470494323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111739.P15882164677470494323

namespace A111739

/-- `A007920(7*p?[xor(1, n)+1])` -/
def P15882164677470494323.Spec : Prop :=
  ∀ n, P15882164677470494323.a n = A111739 (n + 1)

end A111739

/-! ## A111739.P3323487459723924508

`A013632(7*p?[xor(1, n)+1])`
-/

namespace A111739.P3323487459723924508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111739.P3323487459723924508

namespace A111739

/-- `A013632(7*p?[xor(1, n)+1])` -/
def P3323487459723924508.Spec : Prop :=
  ∀ n, P3323487459723924508.a n = A111739 (n + 1)

end A111739

/-!
# A111740: Distance between k*(n-th prime) and next prime, k=8 case.

The programs for A111740, the canonical program `A111740.P10235014839868050827` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111740 has offset 1).

The definition of A111740 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 367 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111740.P10235014839868050827

`A060266(4*p?[round(8*n/7)])`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111740

/-- `A060266(4*p?[round(8*n/7)])` -/
def P10235014839868050827.Spec : Prop :=
  ∀ n, P10235014839868050827.a n = A111740 (n + 1)

theorem P10235014839868050827.correct : P10235014839868050827.Spec := by
  intro n
  simp only [A111740, Nat.add_sub_cancel]

end A111740

/-! ## A111740.P17462532170640176063

`A007920(8*p?[xor(1, n)+1])`
-/

namespace A111740.P17462532170640176063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (8 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111740.P17462532170640176063

namespace A111740

/-- `A007920(8*p?[xor(1, n)+1])` -/
def P17462532170640176063.Spec : Prop :=
  ∀ n, P17462532170640176063.a n = A111740 (n + 1)

end A111740

/-! ## A111740.P12916758866404564317

`A013632(8*p?[xor(1, n)+1])`
-/

namespace A111740.P12916758866404564317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (8 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111740.P12916758866404564317

namespace A111740

/-- `A013632(8*p?[xor(1, n)+1])` -/
def P12916758866404564317.Spec : Prop :=
  ∀ n, P12916758866404564317.a n = A111740 (n + 1)

end A111740

/-!
# A111741: Distance between k*(n-th prime) and next prime, k=9 case.

The programs for A111741, the canonical program `A111741.P6922834761270398492` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111741 has offset 1).

The definition of A111741 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 186 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111741.P6922834761270398492

`A013632(9*p?[xor(1, n)+1])`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A111741

/-- `A013632(9*p?[xor(1, n)+1])` -/
def P6922834761270398492.Spec : Prop :=
  ∀ n, P6922834761270398492.a n = A111741 (n + 1)

theorem P6922834761270398492.correct : P6922834761270398492.Spec := by
  intro n
  simp only [A111741, Nat.add_sub_cancel]

end A111741

/-! ## A111741.P18077850783588315989

`A007920(3*3*p?[round(8*n/7)])`
-/

namespace A111741.P18077850783588315989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (3 * (3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))).toNat

end

end A111741.P18077850783588315989

namespace A111741

/-- `A007920(3*3*p?[round(8*n/7)])` -/
def P18077850783588315989.Spec : Prop :=
  ∀ n, P18077850783588315989.a n = A111741 (n + 1)

end A111741

/-!
# A111742: Distance between k*(n-th prime) and next prime, k=10 case.

The programs for A111742, the canonical program `A111742.P14021976938977161081` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111742 has offset 1).

The definition of A111742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111742.P14021976938977161081

`A151800(A142342(n+1))-A142342(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A111742

/-- `A151800(A142342(n+1))-A142342(n+1)` -/
def P14021976938977161081.Spec : Prop :=
  ∀ n, P14021976938977161081.a n = A111742 (n + 1)

theorem P14021976938977161081.correct : P14021976938977161081.Spec := by
  intro n
  simp only [A111742, Nat.add_sub_cancel]

end A111742

/-! ## A111742.P15922268779302674466

`A060266(5*p?[abs(xor(n, -2))])`
-/

namespace A111742.P15922268779302674466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060266 (5 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111742.P15922268779302674466

namespace A111742

/-- `A060266(5*p?[abs(xor(n, -2))])` -/
def P15922268779302674466.Spec : Prop :=
  ∀ n, P15922268779302674466.a n = A111742 (n + 1)

end A111742

/-! ## A111742.P9289646039892486511

`A013632(10*p?[xor(1, n)+1])`
-/

namespace A111742.P9289646039892486511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (10 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A111742.P9289646039892486511

namespace A111742

/-- `A013632(10*p?[xor(1, n)+1])` -/
def P9289646039892486511.Spec : Prop :=
  ∀ n, P9289646039892486511.a n = A111742 (n + 1)

end A111742

/-! ## A111742.P2209878266042057805

`A007920(10*p?[xor(1, n)+1]+1)+1`
-/

namespace A111742.P2209878266042057805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (10 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1) + 1

end

end A111742.P2209878266042057805

namespace A111742

/-- `A007920(10*p?[xor(1, n)+1]+1)+1` -/
def P2209878266042057805.Spec : Prop :=
  ∀ n, P2209878266042057805.a n = A111742 (n + 1)

end A111742

/-! ## A111742.P11356647494579599761

`A007920(A142342(n+1))`
-/

namespace A111742.P11356647494579599761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A142342 (n + 1)).toNat

end

end A111742.P11356647494579599761

namespace A111742

/-- `A007920(A142342(n+1))` -/
def P11356647494579599761.Spec : Prop :=
  ∀ n, P11356647494579599761.a n = A111742 (n + 1)

end A111742

/-!
# A111743: Numbers n such that the largest prime factor p of n is also the largest prime factor of n.p, where the dot means concatenation.

The programs for A111743, there is no canonical definition to state claims against.
-/

/-! ## A111743.P9696844916892606159

`A166275(A119268(n+4))+1`
-/

namespace A111743.P9696844916892606159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166275 (A119268 (n + 4)).toNat + 1

end

end A111743.P9696844916892606159

/-!
# A111744: a(2k-1) = k-th prime of form 1 mod 4, a(2k) = k-th prime of form 3 mod 4.

The programs for A111744, there is no canonical definition to state claims against.
-/

/-! ## A111744.P8476793553919968159

`A108546(xor(1, 2+n))`
-/

namespace A111744.P8476793553919968159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108546 (Nat.xor 1 (2 + n))

end

end A111744.P8476793553919968159

/-! ## A111744.P4971398702570058654

`A267101(A332807(n+2))`
-/

namespace A111744.P4971398702570058654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267101 (A332807 (n + 2)).toNat

end

end A111744.P4971398702570058654

/-! ## A111744.P10774421892310411001

`1-A354104(A108546(n+2))`
-/

namespace A111744.P10774421892310411001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A354104 (A108546 (n + 2)).toNat

end

end A111744.P10774421892310411001

/-! ## A111744.P9085416703410258653

`A267099(A108546(n+2))`
-/

namespace A111744.P9085416703410258653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (A108546 (n + 2)).toNat

end

end A111744.P9085416703410258653

/-! ## A111744.P5555816873443307458

`A111745(xor(1, n)+1)`
-/

namespace A111744.P5555816873443307458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111745 (Nat.xor 1 n + 1)

end

end A111744.P5555816873443307458

/-! ## A111744.P1889215161897406480

`A267099(A111745(n+1))`
-/

namespace A111744.P1889215161897406480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (A111745 (n + 1)).toNat

end

end A111744.P1889215161897406480

/-!
# A111745: a(2k-1) = k-th prime congruent to 3 mod 4, a(2k) = k-th prime congruent to 1 mod 4.

The programs for A111745, there is no canonical definition to state claims against.
-/

/-! ## A111745.P1668124954366934815

`A108546(n+2)`
-/

namespace A111745.P1668124954366934815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108546 (n + 2)

end

end A111745.P1668124954366934815

/-! ## A111745.P10761519076410048311

`p?[A108548(n+3)]`
-/

namespace A111745.P10761519076410048311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A111745.P10761519076410048311

/-! ## A111745.P14841137878747848266

`A332818(a(n-1))` with `a(0)=3`
-/

namespace A111745.P14841137878747848266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A332818 (a (n - 1)).toNat

end

end A111745.P14841137878747848266

/-! ## A111745.P10217383617870245797

`A389073(a(n-1))-1` with `a(0)=3`
-/

namespace A111745.P10217383617870245797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A389073 (a (n - 1)).toNat - 1

end

end A111745.P10217383617870245797

/-! ## A111745.P13736059233598307233

`fo[A332894(n+1)-2]+1`
-/

namespace A111745.P13736059233598307233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332894 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A111745.P13736059233598307233

/-! ## A111745.P12663994121518499987

`fo[A332899(n+1)-2]+1`
-/

namespace A111745.P12663994121518499987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332899 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A111745.P12663994121518499987

/-! ## A111745.P9886303685017229141

`A111744(A004442(n)+1)`
-/

namespace A111745.P9886303685017229141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111744 (A004442 n + 1).toNat

end

end A111745.P9886303685017229141

/-! ## A111745.P5441906294255871078

`A108548(A065091(n+1))`
-/

namespace A111745.P5441906294255871078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (A065091 (n + 1)).toNat

end

end A111745.P5441906294255871078

/-! ## A111745.P14433111155311690295

`A267099(A111744(n+1))`
-/

namespace A111745.P14433111155311690295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (A111744 (n + 1)).toNat

end

end A111745.P14433111155311690295

/-! ## A111745.P3872164387115918897

`A000040(A332807(n+2))`
-/

namespace A111745.P3872164387115918897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A332807 (n + 2)).toNat

end

end A111745.P3872164387115918897

/-! ## A111745.P2633158179773209154

`A008578(A332807(n+2)+1)`
-/

namespace A111745.P2633158179773209154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A332807 (n + 2) + 1).toNat

end

end A111745.P2633158179773209154

/-! ## A111745.P4639293085784540093

`A182986(A332807(n+2)+1)`
-/

namespace A111745.P4639293085784540093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A332807 (n + 2) + 1).toNat

end

end A111745.P4639293085784540093

/-! ## A111745.P18419105593546918584

`filter[A108548(n+3), A010051(#)]`
-/

namespace A111745.P18419105593546918584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A111745.P18419105593546918584

/-! ## A111745.P11920608983563586526

`A388996(C(n+3, 2))`
-/

namespace A111745.P11920608983563586526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388996 (Nat.choose (n + 3) 2)

end

end A111745.P11920608983563586526

/-! ## A111745.P12879570354395231186

`A389088(C(n+3, 2))`
-/

namespace A111745.P12879570354395231186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389088 (Nat.choose (n + 3) 2)

end

end A111745.P12879570354395231186

/-!
# A111746: Number of squares in the interior of the square with vertices (n,0), (0,n), (-n,0) and (0,-n) in a square (x,y)-grid.

The programs for A111746, the canonical program `A111746.P11249351427940693566` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111746 has offset 0).

The definition of A111746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111746.P7435236341216862823

`ogf((5x+2x^2+x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A111746.P7435236341216862823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 2, 1] [1, -3, 2, 2, -3, 1] n

end

end A111746.P7435236341216862823

namespace A111746

/-- `ogf((5x+2x^2+x^3)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P7435236341216862823.Spec : Prop :=
  ∀ n, P7435236341216862823.a n = A111746 n

end A111746

/-! ## A111746.P5058770002541459464

`n*(4*n²+12*n+11)/6+1/4-(-1)^n/4`
-/

namespace A111746.P5058770002541459464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (4 * n ^ 2 + 12 * n + 11) : ℚ) / 6 + (1 : ℚ) / 4 - ((-1) ^ n : ℚ) / 4

end

end A111746.P5058770002541459464

namespace A111746

/-- `n*(4*n²+12*n+11)/6+1/4-(-1)^n/4` -/
def P5058770002541459464.Spec : Prop :=
  ∀ n, P5058770002541459464.a n = (A111746 n : ℚ)

end A111746

/-! ## A111746.P11249351427940693566

`floor(A000447(n+1)/2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111746

/-- `floor(A000447(n+1)/2)` -/
def P11249351427940693566.Spec : Prop :=
  ∀ n, P11249351427940693566.a n = A111746 n

theorem P11249351427940693566.correct : P11249351427940693566.Spec := by
  intro n
  simp only [A111746]

end A111746

/-! ## A111746.P11191510543267514750

`∑[∑[4*n]+n%2]`
-/

namespace A111746.P11191510543267514750
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P11191510543267514750

namespace A111746

/-- `∑[∑[4*n]+n%2]` -/
def P11191510543267514750.Spec : Prop :=
  ∀ n, (P11191510543267514750.a n : ℤ) = A111746 n

end A111746

/-! ## A111746.P7653253413766879665

`∑[and(1, n)+∑[4*n]]`
-/

namespace A111746.P7653253413766879665
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P7653253413766879665

namespace A111746

/-- `∑[and(1, n)+∑[4*n]]` -/
def P7653253413766879665.Spec : Prop :=
  ∀ n, (P7653253413766879665.a n : ℤ) = A111746 n

end A111746

/-! ## A111746.P15621995042802577473

`ceil(∑[sinh(log((2*n+1)²))])`
-/

namespace A111746.P15621995042802577473
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sinh (Real.log ((2 * n + 1) ^ 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A111746.P15621995042802577473

namespace A111746

/-- `ceil(∑[sinh(log((2*n+1)²))])` -/
def P15621995042802577473.Spec : Prop :=
  ∀ n, P15621995042802577473.a n = A111746 n

end A111746

/-! ## A111746.P6750737927457377393

`round(sinh(log(∑[(2*n+1)²])))`
-/

namespace A111746.P6750737927457377393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (Real.log ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)))

end

end A111746.P6750737927457377393

namespace A111746

/-- `round(sinh(log(∑[(2*n+1)²])))` -/
def P6750737927457377393.Spec : Prop :=
  ∀ n, P6750737927457377393.a n = A111746 n

end A111746

/-! ## A111746.P6000919123360160043

`∑[∑[a(n-2)+8]]` with `a(0)=0, a(1)=5, a(2)=7`
-/

namespace A111746.P6000919123360160043
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 5, 7] fun n f2 =>
  f2 (n - 2) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P6000919123360160043

namespace A111746

/-- `∑[∑[a(n-2)+8]]` -/
def P6000919123360160043.Spec : Prop :=
  ∀ n, (P6000919123360160043.a n : ℤ) = A111746 n

end A111746

/-! ## A111746.P1640308506945797768

`∑[∑[∑[8-a(n-1)]]]` with `a(0)=0, a(1)=5, a(2)=2`
-/

namespace A111746.P1640308506945797768
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 2] fun n f3 =>
  8 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P1640308506945797768

namespace A111746

/-- `∑[∑[∑[8-a(n-1)]]]` -/
def P1640308506945797768.Spec : Prop :=
  ∀ n, P1640308506945797768.a n = A111746 n

end A111746

/-! ## A111746.P13707415257073854165

`a(n-2)+(2*n)²+1` with `a(0)=0, a(1)=5`
-/

namespace A111746.P13707415257073854165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 2) + (2 * n) ^ 2 + 1

end

end A111746.P13707415257073854165

namespace A111746

/-- `a(n-2)+(2*n)²+1` -/
def P13707415257073854165.Spec : Prop :=
  ∀ n, (P13707415257073854165.a n : ℤ) = A111746 n

end A111746

/-! ## A111746.P14670517329640893386

`∑[(n+2)*2*n-comp[or(2, n)]]`
-/

namespace A111746.P14670517329640893386
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (2 * n) : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P14670517329640893386

namespace A111746

/-- `∑[(n+2)*2*n-comp[or(2, n)]]` -/
def P14670517329640893386.Spec : Prop :=
  ∀ n, P14670517329640893386.a n = A111746 n

end A111746

/-! ## A111746.P16146871298476452498

`∑[(2*n+1)*(n+1)-or(1, n)]`
-/

namespace A111746.P16146871298476452498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (n + 1) : ℤ) - (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P16146871298476452498

namespace A111746

/-- `∑[(2*n+1)*(n+1)-or(1, n)]` -/
def P16146871298476452498.Spec : Prop :=
  ∀ n, P16146871298476452498.a n = A111746 n

end A111746

/-! ## A111746.P5608799161093769345

`∑[A139596(n)-n]`
-/

namespace A111746.P5608799161093769345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139596 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P5608799161093769345

namespace A111746

/-- `∑[A139596(n)-n]` -/
def P5608799161093769345.Spec : Prop :=
  ∀ n, P5608799161093769345.a n = A111746 n

end A111746

/-! ## A111746.P12723615143557610261

`∑[∑[A047451(n+1)]-n]`
-/

namespace A111746.P12723615143557610261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047451 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P12723615143557610261

namespace A111746

/-- `∑[∑[A047451(n+1)]-n]` -/
def P12723615143557610261.Spec : Prop :=
  ∀ n, P12723615143557610261.a n = A111746 n

end A111746

/-! ## A111746.P4886083936891872516

`∑[∑[A168273(n+1)]+n²]`
-/

namespace A111746.P4886083936891872516
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168273 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111746.P4886083936891872516

namespace A111746

/-- `∑[∑[A168273(n+1)]+n²]` -/
def P4886083936891872516.Spec : Prop :=
  ∀ n, P4886083936891872516.a n = A111746 n

end A111746

/-! ## A111746.P16181581564049615943

`A372751(n+1)%A191484(n)`
-/

namespace A111746.P16181581564049615943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372751 (n + 1)) (A191484 n)

end

end A111746.P16181581564049615943

namespace A111746

/-- `A372751(n+1)%A191484(n)` -/
def P16181581564049615943.Spec : Prop :=
  ∀ n, P16181581564049615943.a n = A111746 n

end A111746

/-! ## A111746.P10297790716065692329

`A011894(2*n+3)`
-/

namespace A111746.P10297790716065692329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 (2 * n + 3)

end

end A111746.P10297790716065692329

namespace A111746

/-- `A011894(2*n+3)` -/
def P10297790716065692329.Spec : Prop :=
  ∀ n, P10297790716065692329.a n = A111746 n

end A111746

/-!
# A111747: Prime powers that are divisible by the sum of their digits.

The programs for A111747, there is no canonical definition to state claims against.
-/

/-! ## A111747.P3475915756224523803

`filter[A005349(n+1), A069513(#)]`
-/

namespace A111747.P3475915756224523803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A111747.P3475915756224523803

/-! ## A111747.P11121430661855620670

`filter[A356349(n+1), A069513(#)]`
-/

namespace A111747.P11121430661855620670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A111747.P11121430661855620670

/-! ## A111747.P7737577005401915536

`∩[A005349(n+1), A059046(n+1)]`
-/

namespace A111747.P7737577005401915536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111747.P7737577005401915536

/-! ## A111747.P17599369471402364732

`∩[A005349(n+1), A246655(n+1)]`
-/

namespace A111747.P17599369471402364732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111747.P17599369471402364732

/-! ## A111747.P1350679740806942644

`∩[A059046(n+1), A356349(n+1)]`
-/

namespace A111747.P1350679740806942644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111747.P1350679740806942644

/-!
# A111748: a(n) = 1 if n-th composite number is squarefree, otherwise a(n) = 0.

The programs for A111748, the canonical program `A111748.P17474080704053836029` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111748 has offset 1).

The definition of A111748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111748.P17474080704053836029

`floor(1/∏{e}[A002808(n+1), #])`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A111748

/-- `floor(1/∏{e}[A002808(n+1), #])` -/
def P17474080704053836029.Spec : Prop :=
  ∀ n, P17474080704053836029.a n = A111748 (n + 1)

theorem P17474080704053836029.correct : P17474080704053836029.Spec := by
  intro n
  simp only [A111748, Nat.add_sub_cancel]

end A111748

/-! ## A111748.P6821806744030494606

`A008966(comp[p?[2*n+1]-3]+3)`
-/

namespace A111748.P6821806744030494606
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3)

end

end A111748.P6821806744030494606

namespace A111748

/-- `A008966(comp[p?[2*n+1]-3]+3)` -/
def P6821806744030494606.Spec : Prop :=
  ∀ n, P6821806744030494606.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P14379609885200047978

`abs(A008683(comp[p?[2*n+1]-3]+3))`
-/

namespace A111748.P14379609885200047978
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008683 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3)|

end

end A111748.P14379609885200047978

namespace A111748

/-- `abs(A008683(comp[p?[2*n+1]-3]+3))` -/
def P14379609885200047978.Spec : Prop :=
  ∀ n, P14379609885200047978.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P7836000780622048199

`A354819(A002808(n+1))`
-/

namespace A111748.P7836000780622048199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354819 (A002808 (n + 1)).toNat

end

end A111748.P7836000780622048199

namespace A111748

/-- `A354819(A002808(n+1))` -/
def P7836000780622048199.Spec : Prop :=
  ∀ n, P7836000780622048199.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P18178716680366178703

`A166281(n+2)%2`
-/

namespace A111748.P18178716680366178703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166281 (n + 2)) 2

end

end A111748.P18178716680366178703

namespace A111748

/-- `A166281(n+2)%2` -/
def P18178716680366178703.Spec : Prop :=
  ∀ n, P18178716680366178703.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P17229941645525794714

`(A083256(n+2)/2)%2`
-/

namespace A111748.P17229941645525794714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A083256 (n + 2) : ℚ) / 2)) 2

end

end A111748.P17229941645525794714

namespace A111748

/-- `(A083256(n+2)/2)%2` -/
def P17229941645525794714.Spec : Prop :=
  ∀ n, P17229941645525794714.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P262723774463385318

`A014707(A083256(n+2))`
-/

namespace A111748.P262723774463385318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (A083256 (n + 2)).toNat

end

end A111748.P262723774463385318

namespace A111748

/-- `A014707(A083256(n+2))` -/
def P262723774463385318.Spec : Prop :=
  ∀ n, P262723774463385318.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P12401047434278370706

`A069158(A018252(n+2))`
-/

namespace A111748.P12401047434278370706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069158 (A018252 (n + 2)).toNat

end

end A111748.P12401047434278370706

namespace A111748

/-- `A069158(A018252(n+2))` -/
def P12401047434278370706.Spec : Prop :=
  ∀ n, P12401047434278370706.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P14809518453355415403

`A277130(comp[p?[2*n+1]-3]+3)%2`
-/

namespace A111748.P14809518453355415403
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277130 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3)) 2

end

end A111748.P14809518453355415403

namespace A111748

/-- `A277130(comp[p?[2*n+1]-3]+3)%2` -/
def P14809518453355415403.Spec : Prop :=
  ∀ n, P14809518453355415403.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P1742609070658509459

`A000035(A166281(n+2))`
-/

namespace A111748.P1742609070658509459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A166281 (n + 2)).toNat

end

end A111748.P1742609070658509459

namespace A111748

/-- `A000035(A166281(n+2))` -/
def P1742609070658509459.Spec : Prop :=
  ∀ n, P1742609070658509459.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P10425651114382315840

`A056226(A129401(n+1))`
-/

namespace A111748.P10425651114382315840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056226 (A129401 (n + 1)).toNat

end

end A111748.P10425651114382315840

namespace A111748

/-- `A056226(A129401(n+1))` -/
def P10425651114382315840.Spec : Prop :=
  ∀ n, P10425651114382315840.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P719852800488515456

`A379306(A088982(n+1))`
-/

namespace A111748.P719852800488515456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379306 (A088982 (n + 1)).toNat

end

end A111748.P719852800488515456

namespace A111748

/-- `A379306(A088982(n+1))` -/
def P719852800488515456.Spec : Prop :=
  ∀ n, P719852800488515456.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P17006612010826734701

`abs(A181435(comp[p?[2*n+1]-3]+3))`
-/

namespace A111748.P17006612010826734701
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A181435 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3)|

end

end A111748.P17006612010826734701

namespace A111748

/-- `abs(A181435(comp[p?[2*n+1]-3]+3))` -/
def P17006612010826734701.Spec : Prop :=
  ∀ n, P17006612010826734701.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P16113498423725646262

`∏{e}[A141468(n+3)², C(2, #)]`
-/

namespace A111748.P16113498423725646262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose 2 (Nat.factorization (f1 n).natAbs p)

end

end A111748.P16113498423725646262

namespace A111748

/-- `∏{e}[A141468(n+3)², C(2, #)]` -/
def P16113498423725646262.Spec : Prop :=
  ∀ n, (P16113498423725646262.a n : ℤ) = A111748 (n + 1)

end A111748

/-! ## A111748.P10978571527865223231

`A212793((comp[p?[2*n+1]-3]+3)²)`
-/

namespace A111748.P10978571527865223231
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3) ^ 2)

end

end A111748.P10978571527865223231

namespace A111748

/-- `A212793((comp[p?[2*n+1]-3]+3)²)` -/
def P10978571527865223231.Spec : Prop :=
  ∀ n, P10978571527865223231.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P16934983244679078527

`A339661(A216153(n+2))`
-/

namespace A111748.P16934983244679078527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339661 (A216153 (n + 2)).toNat

end

end A111748.P16934983244679078527

namespace A111748

/-- `A339661(A216153(n+2))` -/
def P16934983244679078527.Spec : Prop :=
  ∀ n, P16934983244679078527.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P1519093467303520056

`A105586(A324600(n+2))`
-/

namespace A111748.P1519093467303520056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105586 (A324600 (n + 2)).toNat

end

end A111748.P1519093467303520056

namespace A111748

/-- `A105586(A324600(n+2))` -/
def P1519093467303520056.Spec : Prop :=
  ∀ n, P1519093467303520056.a n = A111748 (n + 1)

end A111748

/-! ## A111748.P14906551060812956118

`C(2, A111565(n+1)²)`
-/

namespace A111748.P14906551060812956118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A111565 (n + 1) ^ 2).toNat

end

end A111748.P14906551060812956118

namespace A111748

/-- `C(2, A111565(n+1)²)` -/
def P14906551060812956118.Spec : Prop :=
  ∀ n, (P14906551060812956118.a n : ℤ) = A111748 (n + 1)

end A111748

/-! ## A111748.P10935084527442007060

`A000007(A111565(n+1))`
-/

namespace A111748.P10935084527442007060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A111565 (n + 1)).toNat

end

end A111748.P10935084527442007060

namespace A111748

/-- `A000007(A111565(n+1))` -/
def P10935084527442007060.Spec : Prop :=
  ∀ n, P10935084527442007060.a n = A111748 (n + 1)

end A111748

/-!
# A111749: Number of (-1,0,1) periodic irreducible matrices (with Tij = -Tji for i < j) up to sign change, transposition and row and column permutations.

The programs for A111749, there is no canonical definition to state claims against.
-/

/-! ## A111749.P10398859668924265386

`∑[A020655(A045655(n))]`
-/

namespace A111749.P10398859668924265386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020655 (A045655 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A111749.P10398859668924265386

/-!
# A111751: Numbers n such that P(3*n + 1) has exactly two distinct prime factors, where P(m) is the partition number A000041.

The programs for A111751, there is no canonical definition to state claims against.
-/

/-! ## A111751.P12482828477794253431

`eq[2, A087175(3*n+1)]`
-/

namespace A111751.P12482828477794253431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087175 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111751.P12482828477794253431

/-! ## A111751.P13948113921609344555

`eq[2, A087175(A008585(n+1)+1)]+1`
-/

namespace A111751.P13948113921609344555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087175 (A008585 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A111751.P13948113921609344555

/-! ## A111751.P14127427039613890293

`eq[4, A001222(A085543(3*n+1)²)]`
-/

namespace A111751.P14127427039613890293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A085543 (3 * n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A111751.P14127427039613890293

/-!
# A111752: Number of partitions of {1,..,n} into lists with an even number of lists of size 1, where a list means an ordered subset (cf. A000262).

The programs for A111752, there is no canonical definition to state claims against.
-/

/-! ## A111752.P16556496103258334083

`A000262(n)-A111753(n)`
-/

namespace A111752.P16556496103258334083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000262 n - A111753 n

end

end A111752.P16556496103258334083

/-! ## A111752.P963643474260100887

`abs(A293125(n))-A111753(n)`
-/

namespace A111752.P963643474260100887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A293125 n| - A111753 n

end

end A111752.P963643474260100887

/-! ## A111752.P17642839190287237880

`A059110(∑[n])-A111753(n)`
-/

namespace A111752.P17642839190287237880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059110 (∑ j ∈ Finset.range (n + 1), f1 j) - A111753 n

end

end A111752.P17642839190287237880

/-! ## A111752.P3687310537037760550

`A129652(∑[n])-A111753(n)`
-/

namespace A111752.P3687310537037760550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129652 (∑ j ∈ Finset.range (n + 1), f1 j) - A111753 n

end

end A111752.P3687310537037760550

/-! ## A111752.P16407342060128147786

`A206703(∑[n])-A111753(n)`
-/

namespace A111752.P16407342060128147786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206703 (∑ j ∈ Finset.range (n + 1), f1 j) - A111753 n

end

end A111752.P16407342060128147786

/-! ## A111752.P14558060707395502628

`A293053(∑[n]+n)-A111753(n)`
-/

namespace A111752.P14558060707395502628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293053 (∑ j ∈ Finset.range (n + 1), f1 j + n) - A111753 n

end

end A111752.P14558060707395502628

/-! ## A111752.P9310997083318076135

`A056953(A004273(n))-A111753(n)`
-/

namespace A111752.P9310997083318076135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056953 (A004273 n).toNat - A111753 n

end

end A111752.P9310997083318076135

/-! ## A111752.P9782418105653536358

`A261764(A000096(n))-A111753(n)`
-/

namespace A111752.P9782418105653536358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261764 (A000096 n).toNat - A111753 n

end

end A111752.P9782418105653536358

/-! ## A111752.P16463837542436620925

`A293985(A027379(n))-A111753(n)`
-/

namespace A111752.P16463837542436620925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293985 (A027379 n).toNat - A111753 n

end

end A111752.P16463837542436620925

/-! ## A111752.P9313044169237620348

`A293985(A055998(n))-A111753(n)`
-/

namespace A111752.P9313044169237620348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293985 (A055998 n).toNat - A111753 n

end

end A111752.P9313044169237620348

/-!
# A111753: Number of partitions of {1,..,n} into lists with an odd number of lists of size 1, where a list means an ordered subset, cf. A000262.

The programs for A111753, there is no canonical definition to state claims against.
-/

/-! ## A111753.P14137365176482113698

`A000262(n)-A111752(n)`
-/

namespace A111753.P14137365176482113698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000262 n - A111752 n

end

end A111753.P14137365176482113698

/-! ## A111753.P17242439107803248705

`abs(A293125(n))-A111752(n)`
-/

namespace A111753.P17242439107803248705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A293125 n| - A111752 n

end

end A111753.P17242439107803248705

/-! ## A111753.P12346243828350157916

`A059110(∑[n])-A111752(n)`
-/

namespace A111753.P12346243828350157916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059110 (∑ j ∈ Finset.range (n + 1), f1 j) - A111752 n

end

end A111753.P12346243828350157916

/-! ## A111753.P16722332499343576453

`A129652(∑[n])-A111752(n)`
-/

namespace A111753.P16722332499343576453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129652 (∑ j ∈ Finset.range (n + 1), f1 j) - A111752 n

end

end A111753.P16722332499343576453

/-! ## A111753.P15723801530951130435

`A206703(∑[n])-A111752(n)`
-/

namespace A111753.P15723801530951130435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206703 (∑ j ∈ Finset.range (n + 1), f1 j) - A111752 n

end

end A111753.P15723801530951130435

/-! ## A111753.P9522679251386265449

`A216294(∑[n])-A111752(n)`
-/

namespace A111753.P9522679251386265449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216294 (∑ j ∈ Finset.range (n + 1), f1 j) - A111752 n

end

end A111753.P9522679251386265449

/-! ## A111753.P6608378826841480365

`A293053(∑[n]+n)-A111752(n)`
-/

namespace A111753.P6608378826841480365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293053 (∑ j ∈ Finset.range (n + 1), f1 j + n) - A111752 n

end

end A111753.P6608378826841480365

/-! ## A111753.P1295962008435129676

`A056953(A004273(n))-A111752(n)`
-/

namespace A111753.P1295962008435129676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056953 (A004273 n).toNat - A111752 n

end

end A111753.P1295962008435129676

/-! ## A111753.P6611996758533884925

`A293985(A055998(n))-A111752(n)`
-/

namespace A111753.P6611996758533884925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293985 (A055998 n).toNat - A111752 n

end

end A111753.P6611996758533884925

/-!
# A111755: Excess of n over a greedy sum of distinct squares.

The programs for A111755, there is no canonical definition to state claims against.
-/

/-! ## A111755.P1051096497503385955

`A242305(floor((n+4)/2)²+n+1)`
-/

namespace A111755.P1051096497503385955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242305 (⌊(n + 4 : ℚ) / 2⌋ ^ 2 + (n + 1 : ℤ)).toNat

end

end A111755.P1051096497503385955

/-! ## A111755.P5598895382036972617

`A241833(C(n+3, 2))%4`
-/

namespace A111755.P5598895382036972617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241833 (Nat.choose (n + 3) 2)) 4

end

end A111755.P5598895382036972617

/-! ## A111755.P16837594272613894810

`A241833(∑[n+2]+1)%4`
-/

namespace A111755.P16837594272613894810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A241833 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) 4

end

end A111755.P16837594272613894810

/-! ## A111755.P14244697450530059055

`A241833(∑[a(n-1)+1])` with `a(0)=5, a(1)=1, a(2)=4`
-/

namespace A111755.P14244697450530059055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 1, 4] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241833 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111755.P14244697450530059055

/-! ## A111755.P10097763826140502619

`and(3, A241833(A000217(n+2)))`
-/

namespace A111755.P10097763826140502619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A241833 (A000217 (n + 2)).toNat)

end

end A111755.P10097763826140502619

/-! ## A111755.P12470480900551923926

`and(A004767(n), A241833(∑[n+2]+1))`
-/

namespace A111755.P12470480900551923926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004767 n) (A241833 (∑ j ∈ Finset.range (n + 1), f1 j + 1))

end

end A111755.P12470480900551923926

/-!
# A111756: Greatest common divisors of consecutive terms of A091780.

The programs for A111756, there is no canonical definition to state claims against.
-/

/-! ## A111756.P13816576777435076991

`gcd(A091780(1+n), A091780(n+2))`
-/

namespace A111756.P13816576777435076991
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091780 (1 + n)) (A091780 (n + 2))

end

end A111756.P13816576777435076991

/-!
# A111757: Number of bipartite 2-connected outerplanar graphs on n unlabeled nodes.

The programs for A111757, there is no canonical definition to state claims against.
-/

/-! ## A111757.P17858280924944722798

`A000035(n)*A228944(A284995(n+1))`
-/

namespace A111757.P17858280924944722798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A228944 (A284995 (n + 1)).toNat

end

end A111757.P17858280924944722798

/-! ## A111757.P1177467018064197093

`lcm(A091337(n), A228944(A284995(n+1)))`
-/

namespace A111757.P1177467018064197093
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A091337 n) (A228944 (A284995 (n + 1)).toNat)

end

end A111757.P1177467018064197093

/-!
# A111759: Number of bipartite outerplanar graphs on n unlabeled nodes.

The programs for A111759, there is no canonical definition to state claims against.
-/

/-! ## A111759.P4386789366717220998

`A071112(A148172(n+1))`
-/

namespace A111759.P4386789366717220998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071112 (A148172 (n + 1)).toNat

end

end A111759.P4386789366717220998

/-! ## A111759.P11865877060763391202

`A047201(A111275(n+1)^A070914(n))`
-/

namespace A111759.P11865877060763391202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (SequenceMachineLib.roundAway ((A111275 (n + 1) : ℚ) ^ (A070914 n : ℤ))).toNat

end

end A111759.P11865877060763391202

/-!
# A111766: Numbers occurring in three Pythagorean triples of the form: odd: a, (a^2-1)/2, (a^2+1)/2 or even: a, a^2/4-1, a^2/4+1.

The programs for A111766, the canonical program `A111766.P9077835371574536354` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111766 has offset 1).

The definition of A111766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A111766.P12728570482537246916

`ogf((5x-x^2)/(1-5x-5x^2+x^3))`
-/

namespace A111766.P12728570482537246916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, -1] [1, -5, -5, 1] n

end

end A111766.P12728570482537246916

namespace A111766

/-- `ogf((5x-x^2)/(1-5x-5x^2+x^3))` -/
def P12728570482537246916.Spec : Prop :=
  ∀ n, P12728570482537246916.a n = A111766 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12728570482537246916.correct : P12728570482537246916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A111766, Nat.add_sub_cancel, A111766.P12728570482537246916.a, A111766.P9077835371574536354.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A111766

/-! ## A111766.P9077835371574536354

`5*a(n-1)+5*a(n-2)-a(n-3)` with `a(0)=0, a(1)=5, a(2)=24`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111766

/-- `5*a(n-1)+5*a(n-2)-a(n-3)` -/
def P9077835371574536354.Spec : Prop :=
  ∀ n, P9077835371574536354.a n = A111766 (n + 1)

theorem P9077835371574536354.correct : P9077835371574536354.Spec := by
  intro n
  simp only [A111766, Nat.add_sub_cancel]

end A111766

/-! ## A111766.P16026357573307286610

`A000129(n+1)²+(-1)^(n+1)`
-/

namespace A111766.P16026357573307286610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) ^ 2 + (-1) ^ (n + 1)

end

end A111766.P16026357573307286610

namespace A111766

/-- `A000129(n+1)²+(-1)^(n+1)` -/
def P16026357573307286610.Spec : Prop :=
  ∀ n, P16026357573307286610.a n = A111766 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16026357573307286610.correct : P16026357573307286610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111766] [A111766.P16026357573307286610.a, A111766.P9077835371574536354.a] [A000129, A000129.P3563729298025900801.a]

end A111766

/-! ## A111766.P755537483662656735

`A000129(n)*A000129(n+2)`
-/

namespace A111766.P755537483662656735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n * A000129 (n + 2)

end

end A111766.P755537483662656735

namespace A111766

/-- `A000129(n)*A000129(n+2)` -/
def P755537483662656735.Spec : Prop :=
  ∀ n, P755537483662656735.a n = A111766 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P755537483662656735.correct : P755537483662656735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111766] [A111766.P755537483662656735.a, A111766.P9077835371574536354.a] [A000129, A000129.P3563729298025900801.a]

end A111766

/-! ## A111766.P1133448714995239400

`A001333(n+1)²-A000129(n+1)²`
-/

namespace A111766.P1133448714995239400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) ^ 2 - A000129 (n + 1) ^ 2

end

end A111766.P1133448714995239400

namespace A111766

/-- `A001333(n+1)²-A000129(n+1)²` -/
def P1133448714995239400.Spec : Prop :=
  ∀ n, P1133448714995239400.a n = A111766 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1133448714995239400.correct : P1133448714995239400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A111766] [A111766.P1133448714995239400.a, A111766.P9077835371574536354.a] [A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a]

end A111766

/-! ## A111766.P17483265231956845283

`(6*(-1)^(n+1)+(3-2*sqrt(2))^(n+1)+(3+2*sqrt(2))^(n+1))/8`
-/

namespace A111766.P17483265231956845283
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((6 * (-1) ^ (n + 1) : ℝ) + (3 - 2 * Real.sqrt (2 : ℝ)) ^ (n + 1) + (3 + 2 * Real.sqrt (2 : ℝ)) ^ (n + 1)) / 8

end

end A111766.P17483265231956845283

namespace A111766

/-- `(6*(-1)^(n+1)+(3-2*sqrt(2))^(n+1)+(3+2*sqrt(2))^(n+1))/8` -/
def P17483265231956845283.Spec : Prop :=
  ∀ n, P17483265231956845283.a n = (A111766 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P17483265231956845283.correct : P17483265231956845283.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A111766, Nat.add_sub_cancel, A111766.P17483265231956845283.a, A111766.P9077835371574536354.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A111766, Nat.add_sub_cancel, A111766.P17483265231956845283.a, A111766.P9077835371574536354.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A111766

/-! ## A111766.P10676047054482853650

`xor(1, A077985(n)²)`
-/

namespace A111766.P10676047054482853650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A077985 n ^ 2)

end

end A111766.P10676047054482853650

namespace A111766

/-- `xor(1, A077985(n)²)` -/
def P10676047054482853650.Spec : Prop :=
  ∀ n, P10676047054482853650.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P5085034996738268001

`xor(1, ∑[A084159(n)])`
-/

namespace A111766.P5085034996738268001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084159 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111766.P5085034996738268001

namespace A111766

/-- `xor(1, ∑[A084159(n)])` -/
def P5085034996738268001.Spec : Prop :=
  ∀ n, P5085034996738268001.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P17902514049874749958

`xor(1, Δ[A084158(n)])`
-/

namespace A111766.P17902514049874749958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f1 (n + 1) - f1 n)

end

end A111766.P17902514049874749958

namespace A111766

/-- `xor(1, Δ[A084158(n)])` -/
def P17902514049874749958.Spec : Prop :=
  ∀ n, P17902514049874749958.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P1906507126658518845

`xor(1, A079291(n+1))`
-/

namespace A111766.P1906507126658518845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A079291 (n + 1))

end

end A111766.P1906507126658518845

namespace A111766

/-- `xor(1, A079291(n+1))` -/
def P1906507126658518845.Spec : Prop :=
  ∀ n, P1906507126658518845.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P9858758913394386009

`xor(1, A089928(2*n))`
-/

namespace A111766.P9858758913394386009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A089928 (2 * n))

end

end A111766.P9858758913394386009

namespace A111766

/-- `xor(1, A089928(2*n))` -/
def P9858758913394386009.Spec : Prop :=
  ∀ n, P9858758913394386009.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P14302881407706748807

`xor(1, ∑[A001333(n)]²)`
-/

namespace A111766.P14302881407706748807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A111766.P14302881407706748807

namespace A111766

/-- `xor(1, ∑[A001333(n)]²)` -/
def P14302881407706748807.Spec : Prop :=
  ∀ n, P14302881407706748807.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P13742381458307239364

`xor(1, Δ[A024537(n)]²)`
-/

namespace A111766.P13742381458307239364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f1 (n + 1) - f1 n) ^ 2)

end

end A111766.P13742381458307239364

namespace A111766

/-- `xor(1, Δ[A024537(n)]²)` -/
def P13742381458307239364.Spec : Prop :=
  ∀ n, P13742381458307239364.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P7098772361950091760

`xor(1, A000129(n+1)²)`
-/

namespace A111766.P7098772361950091760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A000129 (n + 1) ^ 2)

end

end A111766.P7098772361950091760

namespace A111766

/-- `xor(1, A000129(n+1)²)` -/
def P7098772361950091760.Spec : Prop :=
  ∀ n, P7098772361950091760.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P8709858795786008949

`xor(1, A215928(n+1)²)`
-/

namespace A111766.P8709858795786008949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A215928 (n + 1) ^ 2)

end

end A111766.P8709858795786008949

namespace A111766

/-- `xor(1, A215928(n+1)²)` -/
def P8709858795786008949.Spec : Prop :=
  ∀ n, P8709858795786008949.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P5269320747342065634

`xor(1, (1-A052937(n))²)`
-/

namespace A111766.P5269320747342065634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - A052937 n) ^ 2)

end

end A111766.P5269320747342065634

namespace A111766

/-- `xor(1, (1-A052937(n))²)` -/
def P5269320747342065634.Spec : Prop :=
  ∀ n, P5269320747342065634.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P16939435589779467011

`xor(1, A176981(n+2)²)`
-/

namespace A111766.P16939435589779467011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A176981 (n + 2) ^ 2)

end

end A111766.P16939435589779467011

namespace A111766

/-- `xor(1, A176981(n+2)²)` -/
def P16939435589779467011.Spec : Prop :=
  ∀ n, P16939435589779467011.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P15853508859848744061

`xor(1, Δ[A171842(n+1)]²)`
-/

namespace A111766.P15853508859848744061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f1 (n + 1) - f1 n) ^ 2)

end

end A111766.P15853508859848744061

namespace A111766

/-- `xor(1, Δ[A171842(n+1)]²)` -/
def P15853508859848744061.Spec : Prop :=
  ∀ n, P15853508859848744061.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P12284636526813989750

`xor(1, ∑[A002203(n)/2]²)`
-/

namespace A111766.P12284636526813989750
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2))

end

end A111766.P12284636526813989750

namespace A111766

/-- `xor(1, ∑[A002203(n)/2]²)` -/
def P12284636526813989750.Spec : Prop :=
  ∀ n, P12284636526813989750.a n = A111766 (n + 1)

end A111766

/-! ## A111766.P13380505815250596449

`xor(1, A002965(2*(n+1))²)`
-/

namespace A111766.P13380505815250596449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A002965 (2 * (n + 1)) ^ 2)

end

end A111766.P13380505815250596449

namespace A111766

/-- `xor(1, A002965(2*(n+1))²)` -/
def P13380505815250596449.Spec : Prop :=
  ∀ n, P13380505815250596449.a n = A111766 (n + 1)

end A111766

/-!
# A111772: Number of non-isomorphic Average systems with n elements. An Average system has one binary operation "avg" and satisfies the three axioms avg(A,A)=A, avg(A,B)=avg(B,A), avg(avg(A,B),avg(C,D)) = avg(avg(A,C),avg(B,D)).

The programs for A111772, there is no canonical definition to state claims against.
-/

/-! ## A111772.P6438374503660941594

`floor(∏[n/2+1])-val(n!, 5)`
-/

namespace A111772.P6438374503660941594
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋ - (SequenceMachineLib.valuation (Nat.factorial n) 5 : ℤ)

end

end A111772.P6438374503660941594

/-! ## A111772.P9904420305973068558

`round(atan(8)*A022493(n))`
-/

namespace A111772.P9904420305973068558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (8 : ℝ) * (A022493 n : ℝ))

end

end A111772.P9904420305973068558

/-! ## A111772.P4627989515563088454

`ceil(A056334(n+1)/atan(8))`
-/

namespace A111772.P4627989515563088454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A056334 (n + 1) : ℝ) / Real.arctan (8 : ℝ)⌉

end

end A111772.P4627989515563088454

/-!
# A111773: Number of n-element binary operation tables, out of a total n^n^2 tables, that satisfy the axioms for an Average system. Not culled for isomorphism. The Average system axioms are avg(A,A)=A, avg(A,B)=avg(B,A), avg(avg(A,B),avg(C,D)) = avg(avg(A,C),avg(B,D)).

The programs for A111773, there is no canonical definition to state claims against.
-/

/-! ## A111773.P16489930823923838096

`A199799(∑[n!²])`
-/

namespace A111773.P16489930823923838096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199799 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A111773.P16489930823923838096

/-!
# A111774: Numbers that can be written as a sum of at least three consecutive positive integers.

The programs for A111774, the canonical program `A111774.P7452926030815695820` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111774 has offset 1).

The definition of A111774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111774.P6481319931913653785

`lt[ϕ, ∑{e}[2*n, atan(#)]]`
-/

namespace A111774.P6481319931913653785
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Real.arctan (Nat.factorization (f3 n) p : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A111774.P6481319931913653785

namespace A111774

/-- `lt[ϕ, ∑{e}[2*n, atan(#)]]` -/
def P6481319931913653785.Spec : Prop :=
  ∀ n, (P6481319931913653785.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P17347903594375647696

`lt[ϕ, ∑{e}[2*n, tanh(#)]]`
-/

namespace A111774.P17347903594375647696
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Real.tanh (Nat.factorization (f3 n) p : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A111774.P17347903594375647696

namespace A111774

/-- `lt[ϕ, ∑{e}[2*n, tanh(#)]]` -/
def P17347903594375647696.Spec : Prop :=
  ∀ n, (P17347903594375647696.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P7452926030815695820

`lt[n, ∑{p}[2*n, n-#]]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A111774

/-- `lt[n, ∑{p}[2*n, n-#]]` -/
def P7452926030815695820.Spec : Prop :=
  ∀ n, (P7452926030815695820.a n : ℤ) = A111774 (n + 1)

theorem P7452926030815695820.correct : P7452926030815695820.Spec := by
  intro n
  simp only [A111774, Nat.add_sub_cancel]

end A111774

/-! ## A111774.P17766437802252864865

`lt[n+1, ∏{p}[2*n, n-#]]`
-/

namespace A111774.P17766437802252864865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), ((n : ℤ) - (p : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111774.P17766437802252864865

namespace A111774

/-- `lt[n+1, ∏{p}[2*n, n-#]]` -/
def P17766437802252864865.Spec : Prop :=
  ∀ n, (P17766437802252864865.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P4535762514157372828

`lt[(n+1)², ∏{e}[2*n, #+n]]`
-/

namespace A111774.P4535762514157372828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A111774.P4535762514157372828

namespace A111774

/-- `lt[(n+1)², ∏{e}[2*n, #+n]]` -/
def P4535762514157372828.Spec : Prop :=
  ∀ n, (P4535762514157372828.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P9192269142038712306

`lt[2*n, ∑{e}[2*n, n-1+#]]`
-/

namespace A111774.P9192269142038712306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), ((n : ℤ) - 1 + (Nat.factorization (f3 n) p : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111774.P9192269142038712306

namespace A111774

/-- `lt[2*n, ∑{e}[2*n, n-1+#]]` -/
def P9192269142038712306.Spec : Prop :=
  ∀ n, (P9192269142038712306.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P13855914518987098236

`lt[2, A171565(n)]`
-/

namespace A111774.P13855914518987098236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111774.P13855914518987098236

namespace A111774

/-- `lt[2, A171565(n)]` -/
def P13855914518987098236.Spec : Prop :=
  ∀ n, (P13855914518987098236.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P469514684205700913

`lt[2, A066882(2*n)]`
-/

namespace A111774.P469514684205700913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A111774.P469514684205700913

namespace A111774

/-- `lt[2, A066882(2*n)]` -/
def P469514684205700913.Spec : Prop :=
  ∀ n, (P469514684205700913.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P16823035847954544447

`eq[1, A202238(n+1)]+1`
-/

namespace A111774.P16823035847954544447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202238 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A111774.P16823035847954544447

namespace A111774

/-- `eq[1, A202238(n+1)]+1` -/
def P16823035847954544447.Spec : Prop :=
  ∀ n, (P16823035847954544447.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P16606536504972789257

`lt[1, A091570(n+1)]+1`
-/

namespace A111774.P16606536504972789257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091570 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P16606536504972789257

namespace A111774

/-- `lt[1, A091570(n+1)]+1` -/
def P16606536504972789257.Spec : Prop :=
  ∀ n, (P16606536504972789257.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P17032336569387701844

`lt[1, A091954(n+1)]+1`
-/

namespace A111774.P17032336569387701844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P17032336569387701844

namespace A111774

/-- `lt[1, A091954(n+1)]+1` -/
def P17032336569387701844.Spec : Prop :=
  ∀ n, (P17032336569387701844.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P7664959509642088623

`lt[1, A093803(n+1)]+1`
-/

namespace A111774.P7664959509642088623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093803 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P7664959509642088623

namespace A111774

/-- `lt[1, A093803(n+1)]+1` -/
def P7664959509642088623.Spec : Prop :=
  ∀ n, (P7664959509642088623.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P2725945583412003514

`lt[1, A124794(n+1)]+1`
-/

namespace A111774.P2725945583412003514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124794 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P2725945583412003514

namespace A111774

/-- `lt[1, A124794(n+1)]+1` -/
def P2725945583412003514.Spec : Prop :=
  ∀ n, (P2725945583412003514.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P16400635125910161538

`lt[1, A153452(n+1)]+1`
-/

namespace A111774.P16400635125910161538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P16400635125910161538

namespace A111774

/-- `lt[1, A153452(n+1)]+1` -/
def P16400635125910161538.Spec : Prop :=
  ∀ n, (P16400635125910161538.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P104998711117822073

`lt[1, A176095(n+1)]+1`
-/

namespace A111774.P104998711117822073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176095 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P104998711117822073

namespace A111774

/-- `lt[1, A176095(n+1)]+1` -/
def P104998711117822073.Spec : Prop :=
  ∀ n, (P104998711117822073.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P7947067116322900891

`lt[1, A317840(n+1)]+1`
-/

namespace A111774.P7947067116322900891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317840 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P7947067116322900891

namespace A111774

/-- `lt[1, A317840(n+1)]+1` -/
def P7947067116322900891.Spec : Prop :=
  ∀ n, (P7947067116322900891.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P16680826558052802913

`lt[1, A325225(n+1)]+1`
-/

namespace A111774.P16680826558052802913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325225 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P16680826558052802913

namespace A111774

/-- `lt[1, A325225(n+1)]+1` -/
def P16680826558052802913.Spec : Prop :=
  ∀ n, (P16680826558052802913.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P62982053675570836

`lt[1, A329322(n+1)]+1`
-/

namespace A111774.P62982053675570836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P62982053675570836

namespace A111774

/-- `lt[1, A329322(n+1)]+1` -/
def P62982053675570836.Spec : Prop :=
  ∀ n, (P62982053675570836.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P14497111537085767685

`lt[1, A351647(n+1)]+1`
-/

namespace A111774.P14497111537085767685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351647 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A111774.P14497111537085767685

namespace A111774

/-- `lt[1, A351647(n+1)]+1` -/
def P14497111537085767685.Spec : Prop :=
  ∀ n, (P14497111537085767685.a n : ℤ) = A111774 (n + 1)

end A111774

/-! ## A111774.P175326091647491383

`filter[A019303(n), A202238(#)]`
-/

namespace A111774.P175326091647491383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A111774.P175326091647491383

namespace A111774

/-- `filter[A019303(n), A202238(#)]` -/
def P175326091647491383.Spec : Prop :=
  ∀ n, P175326091647491383.a n = A111774 (n + 1)

end A111774

/-!
# A111775: Number of ways n can be written as a sum of at least three consecutive integers.

The programs for A111775, the canonical program `A111775.P14958011218348248884` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A111775 has offset 1).

The definition of A111775 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A111775.P1028373014341947718

`row(C(∑{d}[n+1, (#%(n+1))%2], 2))`
-/

namespace A111775.P1028373014341947718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (∑ d ∈ Nat.divisors (f1 n), d % (n + 1) % 2) 2)

end

end A111775.P1028373014341947718

namespace A111775

/-- `row(C(∑{d}[n+1, (#%(n+1))%2], 2))` -/
def P1028373014341947718.Spec : Prop :=
  ∀ n, (P1028373014341947718.a n : ℤ) = A111775 (n + 1)

end A111775

/-! ## A111775.P8888337135015373678

`row(C(A091954(1+n), 2))`
-/

namespace A111775.P8888337135015373678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A091954 (1 + n)).toNat 2)

end

end A111775.P8888337135015373678

namespace A111775

/-- `row(C(A091954(1+n), 2))` -/
def P8888337135015373678.Spec : Prop :=
  ∀ n, (P8888337135015373678.a n : ℤ) = A111775 (n + 1)

end A111775

/-! ## A111775.P7170289583423527937

`(A091954(n+1)+n)%(n+1)`
-/

namespace A111775.P7170289583423527937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091954 (n + 1) + (n : ℤ)) (n + 1 : ℤ)

end

end A111775.P7170289583423527937

namespace A111775

/-- `(A091954(n+1)+n)%(n+1)` -/
def P7170289583423527937.Spec : Prop :=
  ∀ n, P7170289583423527937.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P4848014127662259478

`∑{d}[n+1, #%2]-A040001(n)`
-/

namespace A111775.P4848014127662259478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d % 2 : ℕ) : ℤ) - A040001 n

end

end A111775.P4848014127662259478

namespace A111775

/-- `∑{d}[n+1, #%2]-A040001(n)` -/
def P4848014127662259478.Spec : Prop :=
  ∀ n, P4848014127662259478.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P11560067323956721064

`A001227(n+1)-gcd(2, ∏{p}[n, #])`
-/

namespace A111775.P11560067323956721064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - (Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℤ)

end

end A111775.P11560067323956721064

namespace A111775

/-- `A001227(n+1)-gcd(2, ∏{p}[n, #])` -/
def P11560067323956721064.Spec : Prop :=
  ∀ n, P11560067323956721064.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P14735534175272317613

`(A320003(3*(n+1))+n)%(n+1)`
-/

namespace A111775.P14735534175272317613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320003 (3 * (n + 1)) + (n : ℤ)) (n + 1 : ℤ)

end

end A111775.P14735534175272317613

namespace A111775

/-- `(A320003(3*(n+1))+n)%(n+1)` -/
def P14735534175272317613.Spec : Prop :=
  ∀ n, P14735534175272317613.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P14958011218348248884

`floor(A070824(n+1)/(val(n+1, 2)+1))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A111775

/-- `floor(A070824(n+1)/(val(n+1, 2)+1))` -/
def P14958011218348248884.Spec : Prop :=
  ∀ n, P14958011218348248884.a n = A111775 (n + 1)

theorem P14958011218348248884.correct : P14958011218348248884.Spec := by
  intro n
  simp only [A111775, Nat.add_sub_cancel]

end A111775

/-! ## A111775.P13184875831447411319

`A091954(n+1)+A057428(n)`
-/

namespace A111775.P13184875831447411319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (n + 1) + A057428 n

end

end A111775.P13184875831447411319

namespace A111775

/-- `A091954(n+1)+A057428(n)` -/
def P13184875831447411319.Spec : Prop :=
  ∀ n, P13184875831447411319.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P14060554515479924049

`A001227(n+1)-A040001(n)`
-/

namespace A111775.P14060554515479924049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) - A040001 n

end

end A111775.P14060554515479924049

namespace A111775

/-- `A001227(n+1)-A040001(n)` -/
def P14060554515479924049.Spec : Prop :=
  ∀ n, P14060554515479924049.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P17889865733270723667

`A091954(n+1)-A057427(n)`
-/

namespace A111775.P17889865733270723667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (n + 1) - A057427 n

end

end A111775.P17889865733270723667

namespace A111775

/-- `A091954(n+1)-A057427(n)` -/
def P17889865733270723667.Spec : Prop :=
  ∀ n, P17889865733270723667.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P2016855189698721827

`A066272(n+1)-A242029(n+1)`
-/

namespace A111775.P2016855189698721827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066272 (n + 1) - A242029 (n + 1)

end

end A111775.P2016855189698721827

namespace A111775

/-- `A066272(n+1)-A242029(n+1)` -/
def P2016855189698721827.Spec : Prop :=
  ∀ n, P2016855189698721827.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P16164147166936209128

`A337566(n+1)-A023645(n+1)`
-/

namespace A111775.P16164147166936209128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337566 (n + 1) - A023645 (n + 1)

end

end A111775.P16164147166936209128

namespace A111775

/-- `A337566(n+1)-A023645(n+1)` -/
def P16164147166936209128.Spec : Prop :=
  ∀ n, P16164147166936209128.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P7571677580303458378

`A334239(n+1)-A055212(n+1)`
-/

namespace A111775.P7571677580303458378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334239 (n + 1) - A055212 (n + 1)

end

end A111775.P7571677580303458378

namespace A111775

/-- `A334239(n+1)-A055212(n+1)` -/
def P7571677580303458378.Spec : Prop :=
  ∀ n, P7571677580303458378.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P8656999410322377603

`A032741(n+1)-A368684(n+1)`
-/

namespace A111775.P8656999410322377603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (n + 1) - A368684 (n + 1)

end

end A111775.P8656999410322377603

namespace A111775

/-- `A032741(n+1)-A368684(n+1)` -/
def P8656999410322377603.Spec : Prop :=
  ∀ n, P8656999410322377603.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P6968925754908438765

`A140106(n+1)-A401008(n+1)`
-/

namespace A111775.P6968925754908438765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (n + 1) - A401008 (n + 1)

end

end A111775.P6968925754908438765

namespace A111775

/-- `A140106(n+1)-A401008(n+1)` -/
def P6968925754908438765.Spec : Prop :=
  ∀ n, P6968925754908438765.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P13920195449607124356

`A069930(n+1)%A076984(n+1)`
-/

namespace A111775.P13920195449607124356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069930 (n + 1)) (A076984 (n + 1))

end

end A111775.P13920195449607124356

namespace A111775

/-- `A069930(n+1)%A076984(n+1)` -/
def P13920195449607124356.Spec : Prop :=
  ∀ n, P13920195449607124356.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P6140652382061524021

`min(A069283(n+1), A070824(n+1))`
-/

namespace A111775.P6140652382061524021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A069283 (n + 1)) (A070824 (n + 1))

end

end A111775.P6140652382061524021

namespace A111775

/-- `min(A069283(n+1), A070824(n+1))` -/
def P6140652382061524021.Spec : Prop :=
  ∀ n, P6140652382061524021.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P18232179408023751382

`A294882(2*(n+1))-A294884(n+1)`
-/

namespace A111775.P18232179408023751382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294882 (2 * (n + 1)) - A294884 (n + 1)

end

end A111775.P18232179408023751382

namespace A111775

/-- `A294882(2*(n+1))-A294884(n+1)` -/
def P18232179408023751382.Spec : Prop :=
  ∀ n, P18232179408023751382.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P17180358833380736043

`A294892(2*(n+1))-A294894(n+1)`
-/

namespace A111775.P17180358833380736043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294892 (2 * (n + 1)) - A294894 (n + 1)

end

end A111775.P17180358833380736043

namespace A111775

/-- `A294892(2*(n+1))-A294894(n+1)` -/
def P17180358833380736043.Spec : Prop :=
  ∀ n, P17180358833380736043.a n = A111775 (n + 1)

end A111775

/-! ## A111775.P16040784618454012258

`A294902(2*(n+1))-A294904(n+1)`
-/

namespace A111775.P16040784618454012258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294902 (2 * (n + 1)) - A294904 (n + 1)

end

end A111775.P16040784618454012258

namespace A111775

/-- `A294902(2*(n+1))-A294904(n+1)` -/
def P16040784618454012258.Spec : Prop :=
  ∀ n, P16040784618454012258.a n = A111775 (n + 1)

end A111775

/-!
# A111776: Triangle read by rows: number of idempotent order-preserving partial transformations (of an n-element chain) of waist k (waist(alpha) = max(Im(alpha))).

The programs for A111776, there is no canonical definition to state claims against.
-/

/-! ## A111776.P13785550537942200886

`A287272(A225816(n)²)+A059481(n)`
-/

namespace A111776.P13785550537942200886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287272 (A225816 n ^ 2).toNat + A059481 n

end

end A111776.P13785550537942200886

/-! ## A111776.P18128706024316349462

`A287272(A225816(n)²)+A213743(n)`
-/

namespace A111776.P18128706024316349462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287272 (A225816 n ^ 2).toNat + A213743 n

end

end A111776.P18128706024316349462

/-!
# A111777: Fourth column (m=3) of unsigned triangle A111595.

The programs for A111777, there is no canonical definition to state claims against.
-/

/-! ## A111777.P9271546224067746740

`abs(A111595(A167614(n+2)))`
-/

namespace A111777.P9271546224067746740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A111595 (A167614 (n + 2)).toNat|

end

end A111777.P9271546224067746740

/-! ## A111777.P9841329967486427809

`A111595(A167614(2+n))/A057079(3*n)`
-/

namespace A111777.P9841329967486427809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111595 (A167614 (2 + n)).toNat : ℚ) / (A057079 (3 * n) : ℚ)

end

end A111777.P9841329967486427809

/-! ## A111777.P14093158809193433470

`lcm(A001511(n+1), A111595(A167614(n+2)))`
-/

namespace A111777.P14093158809193433470
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001511 (n + 1)) (A111595 (A167614 (n + 2)).toNat)

end

end A111777.P14093158809193433470

/-!
# A111785: T(n,k) are coefficients used for power series inversion (sometimes called reversion), n >= 0, k = 1..A000041(n), read by rows.

The programs for A111785, there is no canonical definition to state claims against.
-/

/-! ## A111785.P3623791137135609356

`A304462(lt[A111899(n+1), A277013(n+1)+1])`
-/

namespace A111785.P3623791137135609356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277013 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304462 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A111785.P3623791137135609356

/-!
# A111786: Array used to obtain the complete symmetric function in n variables in terms of the elementary symmetric functions; irregular triangle T(n,k), read by rows, with n >= 1 and 1 <= k <= A000041(n).

The programs for A111786, there is no canonical definition to state claims against.
-/

/-! ## A111786.P7153146105471461858

`A107106(n+1)*A179233(n+1)/A324254(n+1)`
-/

namespace A111786.P7153146105471461858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107106 (n + 1) * A179233 (n + 1) : ℚ) / (A324254 (n + 1) : ℚ)

end

end A111786.P7153146105471461858

/-! ## A111786.P2844376040876861490

`A321747(A185974(n+1))`
-/

namespace A111786.P2844376040876861490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321747 (A185974 (n + 1)).toNat

end

end A111786.P2844376040876861490

/-!
# A111787: a(n) is the least k >= 3 such that n can be written as sum of k consecutive integers. a(n)=0 if such a k does not exist.

The programs for A111787, there is no canonical definition to state claims against.
-/

/-! ## A111787.P16344787369659876392

`A163169(A326579(n+1))%A002033(n)²`
-/

namespace A111787.P16344787369659876392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A163169 (A326579 (n + 1)).toNat) (A002033 n ^ 2)

end

end A111787.P16344787369659876392

/-! ## A111787.P8937763979721843323

`A001221(A001055(n+1))*A163169(A326579(n+1))`
-/

namespace A111787.P8937763979721843323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A001055 (n + 1)).toNat * A163169 (A326579 (n + 1)).toNat

end

end A111787.P8937763979721843323

/-! ## A111787.P1900936895953321958

`A163169(lcm(2, (∏{d}[n+1, #]/(n+1))%(∏{d}[n+1, #]-n)))`
-/

namespace A111787.P1900936895953321958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163169 (Int.lcm 2 (Int.tmod (SequenceMachineLib.roundAway (((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (n + 1 : ℚ))) (((∏ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - (n : ℤ))))

end

end A111787.P1900936895953321958

/-! ## A111787.P14335286344021445626

`A200514(A014105(n))%A093653(n+1)`
-/

namespace A111787.P14335286344021445626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200514 (A014105 n).toNat) (A093653 (n + 1))

end

end A111787.P14335286344021445626

/-! ## A111787.P8373339998401718047

`A326032(A351647(n+1))`
-/

namespace A111787.P8373339998401718047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326032 (A351647 (n + 1)).toNat

end

end A111787.P8373339998401718047

/-!
# A111792: Positive integers sorted by rote weight (A062537) and rote height (A109301).

The programs for A111792, there is no canonical definition to state claims against.
-/

/-! ## A111792.P12256387219251590679

`A000720(p?[A112480(n+1)])`
-/

namespace A111792.P12256387219251590679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111792.P12256387219251590679

/-! ## A111792.P5947510936391506765

`A003963(p?[A112480(n+1)])`
-/

namespace A111792.P5947510936391506765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111792.P5947510936391506765

/-! ## A111792.P16953937103684584330

`A026238(p?[A112480(n+1)])`
-/

namespace A111792.P16953937103684584330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111792.P16953937103684584330

/-! ## A111792.P578148662376915145

`A049084(p?[A112480(n+1)])`
-/

namespace A111792.P578148662376915145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111792.P578148662376915145

/-! ## A111792.P5222839424019226943

`A055396(p?[A112480(n+1)])`
-/

namespace A111792.P5222839424019226943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A111792.P5222839424019226943

/-!
# A111794: Integers whose rote weight and rote height are equal, sorted by the equated value.

The programs for A111794, there is no canonical definition to state claims against.
-/

/-! ## A111794.P293626914583301090

`A111792(A286865(n)+n)`
-/

namespace A111794.P293626914583301090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111792 (A286865 n + (n : ℤ)).toNat

end

end A111794.P293626914583301090

/-! ## A111794.P16118597479524102110

`A112095(A286865(n)+n)`
-/

namespace A111794.P16118597479524102110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112095 (A286865 n + (n : ℤ)).toNat

end

end A111794.P16118597479524102110

/-!
# A111795: Positive integers whose rote weight and rote height are equal.

The programs for A111795, there is no canonical definition to state claims against.
-/

/-! ## A111795.P12846959723384896115

`∩[A306203(A317710(n+1)), A318690(n+1)]`
-/

namespace A111795.P12846959723384896115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306203 (A317710 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A111795.P12846959723384896115

/-! ## A111795.P14877111882171917856

`record[A323129(n+1)/A206496(n+1)]`
-/

namespace A111795.P14877111882171917856
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323129 (n + 1) : ℚ) / (A206496 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A111795.P14877111882171917856

/-! ## A111795.P5483267282634743351

`eq[A062537(n+1), A109301(n+1)]+1`
-/

namespace A111795.P5483267282634743351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109301 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A111795.P5483267282634743351

/-! ## A111795.P2015080648904471654

`eq[A206496(n+1), A244250(n+1)]+1`
-/

namespace A111795.P2015080648904471654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244250 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A111795.P2015080648904471654

/-! ## A111795.P3197680124466381983

`A306203(lt[A000009(n), A000203(n+1)])`
-/

namespace A111795.P3197680124466381983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306203 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A111795.P3197680124466381983

/-!
# A111798: Positive integers sorted by rote height (A109301) and omega (A001221).

The programs for A111798, there is no canonical definition to state claims against.
-/

/-! ## A111798.P16196540956966297267

`A018256(A089850(n)+1)`
-/

namespace A111798.P16196540956966297267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018256 (A089850 n + 1).toNat

end

end A111798.P16196540956966297267

/-! ## A111798.P9454466365351689868

`A111791(A104182(n+1))`
-/

namespace A111798.P9454466365351689868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111791 (A104182 (n + 1)).toNat

end

end A111798.P9454466365351689868

/-! ## A111798.P10876294977451104062

`char[4]+A000005(A047990(n))`
-/

namespace A111798.P10876294977451104062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A000005 (A047990 n).toNat

end

end A111798.P10876294977451104062

