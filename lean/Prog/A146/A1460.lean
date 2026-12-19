import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C036
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A146000: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 3X3 plus 2,1 2,2 2,3 1,2 3,2.

The programs for A146000, there is no canonical definition to state claims against.
-/

/-! ## A146000.P15208599471991904525

`A146002(2*(n+2))`
-/

namespace A146000.P15208599471991904525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146002 (2 * (n + 2))

end

end A146000.P15208599471991904525

/-! ## A146000.P9150912776453637478

`A026834(A181999(n))`
-/

namespace A146000.P9150912776453637478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A181999 n).toNat

end

end A146000.P9150912776453637478

/-! ## A146000.P3586050503700635843

`A216266(A279555(n+1)+n)`
-/

namespace A146000.P3586050503700635843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216266 (A279555 (n + 1) + (n : ℤ)).toNat

end

end A146000.P3586050503700635843

/-! ## A146000.P16471993314072512961

`row(A270890(record[A101987(n+1)]))`
-/

namespace A146000.P16471993314072512961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101987 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A270890 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A146000.P16471993314072512961

/-!
# A146001: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 3 X 3 plus 2,1 2,2 2,3 1,2 3,2.

The programs for A146001, there is no canonical definition to state claims against.
-/

/-! ## A146001.P13909082950735422039

`A060689(A162963(n+1))+A010054(A060689(n+1))`
-/

namespace A146001.P13909082950735422039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060689 (A162963 (n + 1)).toNat + A010054 (A060689 (n + 1)).toNat

end

end A146001.P13909082950735422039

/-!
# A146005: a(n) = n*Lucas(n).

The programs for A146005, the canonical program `A146005.P6209391916366834839` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146005 has offset 0).

The definition of A146005 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*A000032(n)` (program `A146005.P6209391916366834839`, by `A146005.P6209391916366834839.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146005.P10348512846294258079

`ogf((x+4x^2-x^3)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A146005.P10348512846294258079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, -1] [1, -2, -1, 2, 1] n

end

end A146005.P10348512846294258079

namespace A146005

/-- `ogf((x+4x^2-x^3)/(1-2x-x^2+2x^3+x^4))` -/
def P10348512846294258079.Spec : Prop :=
  ∀ n, P10348512846294258079.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10348512846294258079.correct : P10348512846294258079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P10348512846294258079.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a]

end A146005

/-! ## A146005.P6209391916366834839

`n*A000032(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146005

/-- `n*A000032(n)` -/
def P6209391916366834839.Spec : Prop :=
  ∀ n, P6209391916366834839.a n = A146005 n

theorem P6209391916366834839.correct : P6209391916366834839.Spec := by
  intro n
  simp only [A146005]

end A146005

/-! ## A146005.P12902833783882561336

`A000045(n)-5*A000045(n+1)+5*A010049(n+1)`
-/

namespace A146005.P12902833783882561336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - 5 * A000045 (n + 1) + 5 * A010049 (n + 1)

end

end A146005.P12902833783882561336

namespace A146005

/-- `A000045(n)-5*A000045(n+1)+5*A010049(n+1)` -/
def P12902833783882561336.Spec : Prop :=
  ∀ n, P12902833783882561336.a n = A146005 n

end A146005

/-! ## A146005.P8203835310249962159

`2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=12`
-/

namespace A146005.P8203835310249962159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 12] fun n a =>
  2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) - a (n - 4)

end

end A146005.P8203835310249962159

namespace A146005

/-- `2*a(n-1)+a(n-2)-2*a(n-3)-a(n-4)` -/
def P8203835310249962159.Spec : Prop :=
  ∀ n, P8203835310249962159.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8203835310249962159.correct : P8203835310249962159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P8203835310249962159.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a]

end A146005

/-! ## A146005.P2048119321359195833

`n*Δ[round(ϕ^(n+1))]`
-/

namespace A146005.P2048119321359195833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n)

end

end A146005.P2048119321359195833

namespace A146005

/-- `n*Δ[round(ϕ^(n+1))]` -/
def P2048119321359195833.Spec : Prop :=
  ∀ n, P2048119321359195833.a n = A146005 n

end A146005

/-! ## A146005.P8001014914150101372

`n*Δ[a(n-2)+a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A146005.P8001014914150101372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A146005.P8001014914150101372

namespace A146005

/-- `n*Δ[a(n-2)+a(n-1)]` -/
def P8001014914150101372.Spec : Prop :=
  ∀ n, P8001014914150101372.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8001014914150101372.correct : P8001014914150101372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P8001014914150101372.f1, A146005.P8001014914150101372.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a]

end A146005

/-! ## A146005.P8417237544470721545

`n*∑[a(n-2)+a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A146005.P8417237544470721545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146005.P8417237544470721545

namespace A146005

/-- `n*∑[a(n-2)+a(n-1)]` -/
def P8417237544470721545.Spec : Prop :=
  ∀ n, (P8417237544470721545.a n : ℤ) = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8417237544470721545.correct : P8417237544470721545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P8417237544470721545.f1, A146005.P8417237544470721545.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a]

end A146005

/-! ## A146005.P14859536350160276312

`n*A001612(n)-n`
-/

namespace A146005.P14859536350160276312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001612 n - (n : ℤ)

end

end A146005.P14859536350160276312

namespace A146005

/-- `n*A001612(n)-n` -/
def P14859536350160276312.Spec : Prop :=
  ∀ n, P14859536350160276312.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14859536350160276312.correct : P14859536350160276312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P14859536350160276312.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A001612, A001612.P7920110830441227794.a]

end A146005

/-! ## A146005.P18290857206291440322

`abs(n*A061084(n+1))`
-/

namespace A146005.P18290857206291440322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * A061084 (n + 1)|

end

end A146005.P18290857206291440322

namespace A146005

/-- `abs(n*A061084(n+1))` -/
def P18290857206291440322.Spec : Prop :=
  ∀ n, P18290857206291440322.a n = A146005 n

end A146005

/-! ## A146005.P16381429223438802191

`A178521(n)+A094588(n)`
-/

namespace A146005.P16381429223438802191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178521 n + A094588 n

end

end A146005.P16381429223438802191

namespace A146005

/-- `A178521(n)+A094588(n)` -/
def P16381429223438802191.Spec : Prop :=
  ∀ n, P16381429223438802191.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16381429223438802191.correct : P16381429223438802191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P16381429223438802191.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A094588, A094588.P7499974636102139960.a, A178521, A178521.P16444799911443760293.a]

end A146005

/-! ## A146005.P16293278382158924685

`A354044(n)+A264147(n)`
-/

namespace A146005.P16293278382158924685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354044 n + A264147 n

end

end A146005.P16293278382158924685

namespace A146005

/-- `A354044(n)+A264147(n)` -/
def P16293278382158924685.Spec : Prop :=
  ∀ n, P16293278382158924685.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16293278382158924685.correct : P16293278382158924685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P16293278382158924685.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A264147, A264147.P9936490276008260745.a, A354044, A354044.P4446602008659164790.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-! ## A146005.P12496892742779933107

`A258321(n)-A000045(n)`
-/

namespace A146005.P12496892742779933107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258321 n - A000045 n

end

end A146005.P12496892742779933107

namespace A146005

/-- `A258321(n)-A000045(n)` -/
def P12496892742779933107.Spec : Prop :=
  ∀ n, P12496892742779933107.a n = A146005 n

/-- Found by the tactic `unfold_references`. -/
theorem P12496892742779933107.correct : P12496892742779933107.Spec := by
  intro n
  simp only [A146005, Nat.add_sub_cancel, A146005.P12496892742779933107.a, A146005.P6209391916366834839.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A258321, A258321.P821464100748566626.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A146005

/-! ## A146005.P2868059714063033157

`A000045(n)+A264147(n)+A023607(n)`
-/

namespace A146005.P2868059714063033157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A264147 n + A023607 n)

end

end A146005.P2868059714063033157

namespace A146005

/-- `A000045(n)+A264147(n)+A023607(n)` -/
def P2868059714063033157.Spec : Prop :=
  ∀ n, P2868059714063033157.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2868059714063033157.correct : P2868059714063033157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P2868059714063033157.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A023607, A023607.P1034350130520621684.a, A264147, A264147.P9936490276008260745.a]

end A146005

/-! ## A146005.P15371069370657134843

`A045925(n)+A264147(n)+A094588(n)`
-/

namespace A146005.P15371069370657134843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045925 n + (A264147 n + A094588 n)

end

end A146005.P15371069370657134843

namespace A146005

/-- `A045925(n)+A264147(n)+A094588(n)` -/
def P15371069370657134843.Spec : Prop :=
  ∀ n, P15371069370657134843.a n = A146005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15371069370657134843.correct : P15371069370657134843.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146005] [A146005.P15371069370657134843.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A045925, A045925.P2609971174242523106.a, A094588, A094588.P7499974636102139960.a, A264147, A264147.P9936490276008260745.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-! ## A146005.P14644792838509520762

`A023607(n)+A023607(n)-A045925(n)`
-/

namespace A146005.P14644792838509520762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + (A023607 n - A045925 n)

end

end A146005.P14644792838509520762

namespace A146005

/-- `A023607(n)+A023607(n)-A045925(n)` -/
def P14644792838509520762.Spec : Prop :=
  ∀ n, P14644792838509520762.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14644792838509520762.correct : P14644792838509520762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P14644792838509520762.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A023607, A023607.P1034350130520621684.a, A045925, A045925.P2609971174242523106.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-! ## A146005.P10721618247458625541

`A023607(n)+A094588(n)-A000045(n)`
-/

namespace A146005.P10721618247458625541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + (A094588 n - A000045 n)

end

end A146005.P10721618247458625541

namespace A146005

/-- `A023607(n)+A094588(n)-A000045(n)` -/
def P10721618247458625541.Spec : Prop :=
  ∀ n, P10721618247458625541.a n = A146005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10721618247458625541.correct : P10721618247458625541.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146005] [A146005.P10721618247458625541.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A023607, A023607.P1034350130520621684.a, A094588, A094588.P7499974636102139960.a]

end A146005

/-! ## A146005.P11867864132424998534

`A023607(n)+A354044(n)-A099920(n)`
-/

namespace A146005.P11867864132424998534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n + (A354044 n - A099920 n)

end

end A146005.P11867864132424998534

namespace A146005

/-- `A023607(n)+A354044(n)-A099920(n)` -/
def P11867864132424998534.Spec : Prop :=
  ∀ n, P11867864132424998534.a n = A146005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11867864132424998534.correct : P11867864132424998534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146005] [A146005.P11867864132424998534.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A023607, A023607.P1034350130520621684.a, A099920, A099920.P14828643535484264746.a, A354044, A354044.P4446602008659164790.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-! ## A146005.P5399776520239234507

`A088209(n)+A178521(n)-A007502(n+1)`
-/

namespace A146005.P5399776520239234507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088209 n + (A178521 n - A007502 (n + 1))

end

end A146005.P5399776520239234507

namespace A146005

/-- `A088209(n)+A178521(n)-A007502(n+1)` -/
def P5399776520239234507.Spec : Prop :=
  ∀ n, P5399776520239234507.a n = A146005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5399776520239234507.correct : P5399776520239234507.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146005] [A146005.P5399776520239234507.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A007502, A007502.P10849111920373228728.a, A088209, A088209.P9219523387694266378.a, A178521, A178521.P16444799911443760293.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-! ## A146005.P18335322270876859893

`A088209(n)+A264147(n)-A000045(n+1)`
-/

namespace A146005.P18335322270876859893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088209 n + (A264147 n - A000045 (n + 1))

end

end A146005.P18335322270876859893

namespace A146005

/-- `A088209(n)+A264147(n)-A000045(n+1)` -/
def P18335322270876859893.Spec : Prop :=
  ∀ n, P18335322270876859893.a n = A146005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18335322270876859893.correct : P18335322270876859893.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146005] [A146005.P18335322270876859893.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A088209, A088209.P9219523387694266378.a, A264147, A264147.P9936490276008260745.a]

end A146005

/-! ## A146005.P8870122421170441828

`A088209(n)+A354044(n)-A136391(n+2)`
-/

namespace A146005.P8870122421170441828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088209 n + (A354044 n - A136391 (n + 2))

end

end A146005.P8870122421170441828

namespace A146005

/-- `A088209(n)+A354044(n)-A136391(n+2)` -/
def P8870122421170441828.Spec : Prop :=
  ∀ n, P8870122421170441828.a n = A146005 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8870122421170441828.correct : P8870122421170441828.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146005] [A146005.P8870122421170441828.a, A146005.P6209391916366834839.a] [A000032, A000032.P8352177345629330861.a, A088209, A088209.P9219523387694266378.a, A136391, A136391.P6289951131853305301.a, A354044, A354044.P4446602008659164790.a, A000045, A000045.P11838749114346432762.a]

end A146005

/-!
# A146006: Number of n X n binary arrays with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146006, there is no canonical definition to state claims against.
-/

/-! ## A146006.P10095788269212489158

`A146008(2*(n+2))`
-/

namespace A146006.P10095788269212489158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146008 (2 * (n + 2))

end

end A146006.P10095788269212489158

/-! ## A146006.P815573803303854332

`A326788(A099152(n))+A318664(n+1)`
-/

namespace A146006.P815573803303854332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326788 (A099152 n).toNat + A318664 (n + 1)

end

end A146006.P815573803303854332

/-!
# A146007: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 3 X 3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146007, there is no canonical definition to state claims against.
-/

/-! ## A146007.P8872486665895415623

`A050521(A149295(n))`
-/

namespace A146007.P8872486665895415623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050521 (A149295 n).toNat

end

end A146007.P8872486665895415623

/-! ## A146007.P3724976666224467303

`A058871(A141539(n!))`
-/

namespace A146007.P3724976666224467303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058871 (A141539 (Nat.factorial n)).toNat

end

end A146007.P3724976666224467303

/-! ## A146007.P201682613822546975

`A108438(A232964(n+1))`
-/

namespace A146007.P201682613822546975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108438 (A232964 (n + 1)).toNat

end

end A146007.P201682613822546975

/-!
# A146008: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146008, there is no canonical definition to state claims against.
-/

/-! ## A146008.P6722852880493286074

`A128227(floor(sqrt(A003514(n))))`
-/

namespace A146008.P6722852880493286074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 (Int.sqrt (A003514 n)).toNat

end

end A146008.P6722852880493286074

/-! ## A146008.P6007659218325057394

`A002260(ceil(sqrt(A003514(n))))`
-/

namespace A146008.P6007659218325057394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 ⌈Real.sqrt (A003514 n : ℝ)⌉.toNat

end

end A146008.P6007659218325057394

/-! ## A146008.P9367652262701214799

`∏{p}[A279861(A245619(n)), #]`
-/

namespace A146008.P9367652262701214799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279861 (A245619 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A146008.P9367652262701214799

/-! ## A146008.P349189784726568099

`A261424(∑[A006248(n+1)])+1`
-/

namespace A146008.P349189784726568099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261424 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A146008.P349189784726568099

/-! ## A146008.P73159177426972851

`A002635(A148416(n)-A142151(n))`
-/

namespace A146008.P73159177426972851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002635 (A148416 n - A142151 n).toNat

end

end A146008.P73159177426972851

/-!
# A146009: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146009, there is no canonical definition to state claims against.
-/

/-! ## A146009.P8372915344306541446

`A146011(2*(n+2))`
-/

namespace A146009.P8372915344306541446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146011 (2 * (n + 2))

end

end A146009.P8372915344306541446

/-!
# A146010: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146010, there is no canonical definition to state claims against.
-/

/-! ## A146010.P14687711180897195518

`A166158(A146156(n+1))`
-/

namespace A146010.P14687711180897195518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166158 (A146156 (n + 1)).toNat

end

end A146010.P14687711180897195518

/-! ## A146010.P1822197670882144247

`A241898(A363431(n))`
-/

namespace A146010.P1822197670882144247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241898 (A363431 n).toNat

end

end A146010.P1822197670882144247

/-! ## A146010.P13944809502259764987

`A113221(A146220(n+1))`
-/

namespace A146010.P13944809502259764987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113221 (A146220 (n + 1)).toNat

end

end A146010.P13944809502259764987

/-! ## A146010.P12415390610233540862

`A347623(A357288(n+1))`
-/

namespace A146010.P12415390610233540862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347623 (A357288 (n + 1)).toNat

end

end A146010.P12415390610233540862

/-! ## A146010.P17020725295277669025

`A003983(A373909(n)+A156258(2*(n+2)))`
-/

namespace A146010.P17020725295277669025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (A373909 n + A156258 (2 * (n + 2))).toNat

end

end A146010.P17020725295277669025

/-!
# A146011: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146011, there is no canonical definition to state claims against.
-/

/-! ## A146011.P9910066023115086624

`A146418(A382083(n+1))`
-/

namespace A146011.P9910066023115086624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146418 (A382083 (n + 1)).toNat

end

end A146011.P9910066023115086624

/-!
# A146012: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146012, there is no canonical definition to state claims against.
-/

/-! ## A146012.P12008381951146646730

`∏{e}[18*a(n-1), #]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=3`
-/

namespace A146012.P12008381951146646730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 3, 3] fun n f1 =>
  18 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A146012.P12008381951146646730

/-! ## A146012.P7697564074200619598

`A177040(floor((n²-n)/7)²)`
-/

namespace A146012.P7697564074200619598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177040 (⌊((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 7⌋ ^ 2).toNat

end

end A146012.P7697564074200619598

/-! ## A146012.P9858388557191041756

`A164529(A178852(n))`
-/

namespace A146012.P9858388557191041756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164529 (A178852 n).toNat

end

end A146012.P9858388557191041756

/-! ## A146012.P17668631008851196439

`A095225(A375284(n))`
-/

namespace A146012.P17668631008851196439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095225 (A375284 n).toNat

end

end A146012.P17668631008851196439

/-! ## A146012.P8868930052788944796

`A118788(A392399(n))`
-/

namespace A146012.P8868930052788944796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118788 (A392399 n).toNat

end

end A146012.P8868930052788944796

/-!
# A146013: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 3X3 tee 1,1 1,2 1,3 2,2 3,2 in any orientation.

The programs for A146013, there is no canonical definition to state claims against.
-/

/-! ## A146013.P5149204641681386380

`A204892(A000984(n))-A318588(n+1)`
-/

namespace A146013.P5149204641681386380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A000984 n).toNat - A318588 (n + 1)

end

end A146013.P5149204641681386380

/-! ## A146013.P11308688134739067554

`or(A065333(n+1), A132270(A149055(n)))`
-/

namespace A146013.P11308688134739067554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A065333 (n + 1)) (A132270 (A149055 n).toNat)

end

end A146013.P11308688134739067554

/-! ## A146013.P144978680284225135

`or(A132270(A149055(n)), A191322(n+4))`
-/

namespace A146013.P144978680284225135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A132270 (A149055 n).toNat) (A191322 (n + 4))

end

end A146013.P144978680284225135

/-!
# A146015: Number of n X n binary arrays with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146015, there is no canonical definition to state claims against.
-/

/-! ## A146015.P18188073152907390623

`A146017(2*(2+n))`
-/

namespace A146015.P18188073152907390623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146017 (2 * (2 + n))

end

end A146015.P18188073152907390623

/-! ## A146015.P7718225990213814717

`∏{d}[A144396(n+1), A146017(#)]`
-/

namespace A146015.P7718225990213814717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A146017 d

end

end A146015.P7718225990213814717

/-!
# A146017: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146017, there is no canonical definition to state claims against.
-/

/-! ## A146017.P4698635833671879511

`A013597(A003106(n)^A003106(n))`
-/

namespace A146017.P4698635833671879511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013597 (SequenceMachineLib.roundAway ((A003106 n : ℚ) ^ (A003106 n : ℤ))).toNat

end

end A146017.P4698635833671879511

/-! ## A146017.P7161991145517097729

`A008284(A171979(A171979(A240303(A362612(n)))))`
-/

namespace A146017.P7161991145517097729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008284 (A171979 (A171979 (A240303 (A362612 n).toNat).toNat).toNat).toNat

end

end A146017.P7161991145517097729

/-!
# A146018: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146018, there is no canonical definition to state claims against.
-/

/-! ## A146018.P16459630939468237017

`A146020(2*n+3)`
-/

namespace A146018.P16459630939468237017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146020 (2 * n + 3)

end

end A146018.P16459630939468237017

/-! ## A146018.P10195105430316535131

`∏{d}[A144396(n+1), A146020(#)]`
-/

namespace A146018.P10195105430316535131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A146020 d

end

end A146018.P10195105430316535131

/-!
# A146019: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146019, there is no canonical definition to state claims against.
-/

/-! ## A146019.P13853717735138881429

`ceil(A325388(ceil(ceil(2^(n-2)/2)/2))/2)`
-/

namespace A146019.P13853717735138881429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A325388 ⌈(⌈(2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) / 2⌉ : ℚ) / 2⌉.toNat : ℚ) / 2⌉

end

end A146019.P13853717735138881429

/-! ## A146019.P12428861978495610366

`A358992(A036761(n))`
-/

namespace A146019.P12428861978495610366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358992 (A036761 n).toNat

end

end A146019.P12428861978495610366

/-! ## A146019.P6190597889280445385

`A347624(A280152(∑[n]))`
-/

namespace A146019.P6190597889280445385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347624 (A280152 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A146019.P6190597889280445385

/-! ## A146019.P9109070482302945017

`A342194(A075126(n+2))`
-/

namespace A146019.P9109070482302945017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342194 (A075126 (n + 2)).toNat

end

end A146019.P9109070482302945017

/-! ## A146019.P14845117478169934343

`A137735(C(A124973(n), 2))`
-/

namespace A146019.P14845117478169934343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (Nat.choose (A124973 n).toNat 2)

end

end A146019.P14845117478169934343

/-!
# A146020: Number of n X n binary arrays symmetric about the diagonal and under 90-degree rotation with all ones connected only in a 2 X 4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146020, there is no canonical definition to state claims against.
-/

/-! ## A146020.P14724533354497164828

`A106317(A146450(n+1))`
-/

namespace A146020.P14724533354497164828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106317 (A146450 (n + 1)).toNat

end

end A146020.P14724533354497164828

/-! ## A146020.P3983689668320572305

`A175857(A146458(n+1))`
-/

namespace A146020.P3983689668320572305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175857 (A146458 (n + 1)).toNat

end

end A146020.P3983689668320572305

/-! ## A146020.P15112192564298678

`A216956(A147144(n+1))`
-/

namespace A146020.P15112192564298678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216956 (A147144 (n + 1)).toNat

end

end A146020.P15112192564298678

/-! ## A146020.P13048793820244705860

`A238256(A146474(n+1))`
-/

namespace A146020.P13048793820244705860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238256 (A146474 (n + 1)).toNat

end

end A146020.P13048793820244705860

/-! ## A146020.P5443913214790780273

`A239931(A146132(n+1))`
-/

namespace A146020.P5443913214790780273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239931 (A146132 (n + 1)).toNat

end

end A146020.P5443913214790780273

/-!
# A146021: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146021, there is no canonical definition to state claims against.
-/

/-! ## A146021.P13031857438173368463

`A368275(A047166(n+1))`
-/

namespace A146021.P13031857438173368463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368275 (A047166 (n + 1)).toNat

end

end A146021.P13031857438173368463

/-! ## A146021.P15859387385993185480

`xor(4, or(1, A265568(A351343(n))))-4`
-/

namespace A146021.P15859387385993185480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (Int.lor 1 (A265568 (A351343 n).toNat)) - 4

end

end A146021.P15859387385993185480

/-! ## A146021.P9737244156176502746

`and(A088357(n), A324761(A004149(n)))`
-/

namespace A146021.P9737244156176502746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088357 n) (A324761 (A004149 n).toNat)

end

end A146021.P9737244156176502746

/-! ## A146021.P8509674667508304624

`and(A033851(n+1), A324761(A004149(n)))`
-/

namespace A146021.P8509674667508304624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A033851 (n + 1)) (A324761 (A004149 n).toNat)

end

end A146021.P8509674667508304624

/-! ## A146021.P14798929464144809662

`and(A088357(n), A324761(A177794(n+1)))`
-/

namespace A146021.P14798929464144809662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088357 n) (A324761 (A177794 (n + 1)).toNat)

end

end A146021.P14798929464144809662

/-!
# A146022: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 2X4 el 1,1 1,2 1,3 1,4 2,4 with any orientation.

The programs for A146022, there is no canonical definition to state claims against.
-/

/-! ## A146022.P17648523380124793451

`A171435(A005496(n²))`
-/

namespace A146022.P17648523380124793451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A005496 (n ^ 2)).toNat

end

end A146022.P17648523380124793451

/-! ## A146022.P2349568140979231935

`A274613(∑[A274959(n+4)])`
-/

namespace A146022.P2349568140979231935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274959 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274613 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146022.P2349568140979231935

/-! ## A146022.P2898119239971595253

`A005496(n²%A002135(n))`
-/

namespace A146022.P2898119239971595253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (Int.tmod (n ^ 2 : ℤ) (A002135 n)).toNat

end

end A146022.P2898119239971595253

/-!
# A146023: Triangle read by rows, square of A027293.

The programs for A146023, there is no canonical definition to state claims against.
-/

/-! ## A146023.P5467543523252317762

`A000712(row(n)-col(n))`
-/

namespace A146023.P5467543523252317762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A146023.P5467543523252317762

/-! ## A146023.P1249347199327658963

`A103923(A292565(n+1))`
-/

namespace A146023.P1249347199327658963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103923 (A292565 (n + 1)).toNat

end

end A146023.P1249347199327658963

/-! ## A146023.P5364783722444213612

`A239830(4*C(row(n)-col(n)+3, 2)+2)`
-/

namespace A146023.P5364783722444213612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239830 (4 * Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 3).toNat 2 + 2)

end

end A146023.P5364783722444213612

/-! ## A146023.P3861619925622612846

`A301830(A130321(n))`
-/

namespace A146023.P3861619925622612846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301830 (A130321 n).toNat

end

end A146023.P3861619925622612846

/-! ## A146023.P13133041912242143503

`A038540(A140303(n))`
-/

namespace A146023.P13133041912242143503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038540 (A140303 n).toNat

end

end A146023.P13133041912242143503

/-!
# A146024: Triangle read by rows, A146023 convolved with A010815.

The programs for A146024, there is no canonical definition to state claims against.
-/

/-! ## A146024.P11125624194543855465

`A145975(n+1)*A146023(n)/A027293(n+1)`
-/

namespace A146024.P11125624194543855465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145975 (n + 1) * A146023 n : ℚ) / (A027293 (n + 1) : ℚ)

end

end A146024.P11125624194543855465

/-!
# A146026: Numbers that can be written from base 2 to base 9 using only the digits 0 to 3.

The programs for A146026, there is no canonical definition to state claims against.
-/

/-! ## A146026.P8919526771907566538

`∑[A241734(3*A239261(3*n))]`
-/

namespace A146026.P8919526771907566538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241734 (3 * A239261 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146026.P8919526771907566538

/-! ## A146026.P13054334870481488835

`∑[∑{e}[A022183(n), A000110(2*n)-#]]+n`
-/

namespace A146026.P13054334870481488835
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022183 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, (A000110 (2 * n) - (Nat.factorization (f2 n).natAbs p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A146026.P13054334870481488835

/-!
# A146030: Number of n X n binary arrays with all 1's connected only in a 3 X 3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146030, there is no canonical definition to state claims against.
-/

/-! ## A146030.P10060158259960056595

`A146032(2*(n+2))`
-/

namespace A146030.P10060158259960056595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146032 (2 * (n + 2))

end

end A146030.P10060158259960056595

/-!
# A146032: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146032, there is no canonical definition to state claims against.
-/

/-! ## A146032.P17579709697002195150

`A146030(floor(n/2)^floor(atan(n)))`
-/

namespace A146032.P17579709697002195150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146030 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 2⌋ : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

end

end A146032.P17579709697002195150

/-! ## A146032.P941858468561707067

`A294849(A325859(n))`
-/

namespace A146032.P941858468561707067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294849 (A325859 n).toNat

end

end A146032.P941858468561707067

/-! ## A146032.P3120489224187858487

`A316521(A146242(n+1))`
-/

namespace A146032.P3120489224187858487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316521 (A146242 (n + 1)).toNat

end

end A146032.P3120489224187858487

/-! ## A146032.P12989392161981420096

`A358139(A146065(n+1))`
-/

namespace A146032.P12989392161981420096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358139 (A146065 (n + 1)).toNat

end

end A146032.P12989392161981420096

/-!
# A146033: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146033, there is no canonical definition to state claims against.
-/

/-! ## A146033.P11036420156810497364

`A146035(2*(n+2))`
-/

namespace A146033.P11036420156810497364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146035 (2 * (n + 2))

end

end A146033.P11036420156810497364

/-!
# A146034: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146034, there is no canonical definition to state claims against.
-/

/-! ## A146034.P15799532520902587661

`or(1, A003987(A147681(n)))`
-/

namespace A146034.P15799532520902587661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A003987 (A147681 n).toNat)

end

end A146034.P15799532520902587661

/-! ## A146034.P855042863251521773

`or(1, A143999(A027376(n)))`
-/

namespace A146034.P855042863251521773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A143999 (A027376 n).toNat)

end

end A146034.P855042863251521773

/-! ## A146034.P10431373768852981226

`A003987(or(A020077(n), A034386(n)))`
-/

namespace A146034.P10431373768852981226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003987 (Int.lor (A020077 n) (A034386 n)).toNat

end

end A146034.P10431373768852981226

/-! ## A146034.P3510057101463860870

`or(A000196(A104429(n)), A154921(n))`
-/

namespace A146034.P3510057101463860870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000196 (A104429 n).toNat) (A154921 n)

end

end A146034.P3510057101463860870

/-!
# A146035: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146035, there is no canonical definition to state claims against.
-/

/-! ## A146035.P11241831755116131060

`A146033(floor(n/2)^round(atan(n)/2))`
-/

namespace A146035.P11241831755116131060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146033 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 2⌋ : ℚ) ^ (SequenceMachineLib.roundAway (Real.arctan (n : ℝ) / 2) : ℤ))).toNat

end

end A146035.P11241831755116131060

/-! ## A146035.P13079373821249557532

`A302245(A146277(n+1))`
-/

namespace A146035.P13079373821249557532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302245 (A146277 (n + 1)).toNat

end

end A146035.P13079373821249557532

/-! ## A146035.P4159114296482432582

`A325119(A146253(n+1))`
-/

namespace A146035.P4159114296482432582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325119 (A146253 (n + 1)).toNat

end

end A146035.P4159114296482432582

/-!
# A146036: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146036, there is no canonical definition to state claims against.
-/

/-! ## A146036.P5188817565546516831

`or(A055396(A113392(n)), A147245(n+1))`
-/

namespace A146036.P5188817565546516831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055396 (A113392 n).toNat) (A147245 (n + 1))

end

end A146036.P5188817565546516831

/-! ## A146036.P15796984773822945215

`or(A113406(A113387(n)), A147245(n+1))`
-/

namespace A146036.P15796984773822945215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A113406 (A113387 n).toNat) (A147245 (n + 1))

end

end A146036.P15796984773822945215

/-! ## A146036.P14146922247195043834

`or(A147245(n+1), A342789(A036653(n)))`
-/

namespace A146036.P14146922247195043834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A147245 (n + 1)) (A342789 (A036653 n).toNat)

end

end A146036.P14146922247195043834

/-! ## A146036.P2291130933833627735

`A280443(A002098(n))`
-/

namespace A146036.P2291130933833627735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280443 (A002098 n).toNat

end

end A146036.P2291130933833627735

/-! ## A146036.P13723876072270238551

`A347518(A010750(n))`
-/

namespace A146036.P13723876072270238551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347518 (A010750 n).toNat

end

end A146036.P13723876072270238551

/-!
# A146037: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 3X3 el 1,1 1,2 1,3 2,3 3,3 in any orientation.

The programs for A146037, there is no canonical definition to state claims against.
-/

/-! ## A146037.P1573993215590009827

`or(A266742(A336103(n)), A349401(n))`
-/

namespace A146037.P1573993215590009827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266742 (A336103 n).toNat) (A349401 n)

end

end A146037.P1573993215590009827

/-! ## A146037.P9332091297358366765

`A105519(A006318(n))+A036039(n+1)`
-/

namespace A146037.P9332091297358366765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105519 (A006318 n).toNat + A036039 (n + 1)

end

end A146037.P9332091297358366765

/-!
# A146038: Number of n X n binary arrays with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146038, there is no canonical definition to state claims against.
-/

/-! ## A146038.P14021361142165899435

`A146040(2*(n+2))`
-/

namespace A146038.P14021361142165899435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146040 (2 * (n + 2))

end

end A146038.P14021361142165899435

/-!
# A146039: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146039, there is no canonical definition to state claims against.
-/

/-! ## A146039.P8820621895819984997

`A146128(gcd((n+1)²/∏{p}[n+1, #], ∑[6*n]))`
-/

namespace A146039.P8820621895819984997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146128 (Int.gcd (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ))

end

end A146039.P8820621895819984997

/-! ## A146039.P5796534904495029729

`A131152(A146128(n+1))`
-/

namespace A146039.P5796534904495029729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131152 (A146128 (n + 1)).toNat

end

end A146039.P5796534904495029729

/-!
# A146040: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all 1's connected only in a 2 X 4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146040, there is no canonical definition to state claims against.
-/

/-! ## A146040.P5778417640447331042

`A146038(ceil(A024867(n+2)/A001840(2*(n+2))))`
-/

namespace A146040.P5778417640447331042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146038 ⌈(A024867 (n + 2) : ℚ) / (A001840 (2 * (n + 2)) : ℚ)⌉.toNat

end

end A146040.P5778417640447331042

/-! ## A146040.P15025333397483095603

`A293262(A146471(n+1))`
-/

namespace A146040.P15025333397483095603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293262 (A146471 (n + 1)).toNat

end

end A146040.P15025333397483095603

/-!
# A146041: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146041, there is no canonical definition to state claims against.
-/

/-! ## A146041.P8555980162648443982

`A146043(2*n+3)`
-/

namespace A146041.P8555980162648443982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146043 (2 * n + 3)

end

end A146041.P8555980162648443982

/-! ## A146041.P12076313817663383106

`A233970(A317881(n+1))`
-/

namespace A146041.P12076313817663383106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233970 (A317881 (n + 1)).toNat

end

end A146041.P12076313817663383106

/-!
# A146042: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146042, there is no canonical definition to state claims against.
-/

/-! ## A146042.P11915612908837517710

`or(1, A245879(n+1)-n)`
-/

namespace A146042.P11915612908837517710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A245879 (n + 1) - (n : ℤ))

end

end A146042.P11915612908837517710

/-! ## A146042.P14541805202031940908

`or(1, A106445(floor((sqrt(2)^n/3)²)))`
-/

namespace A146042.P14541805202031940908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A106445 ⌊(Real.sqrt (2 : ℝ) ^ n / 3) ^ 2⌋.toNat)

end

end A146042.P14541805202031940908

/-! ## A146042.P15704124129848649743

`or(1, A106447(floor((sqrt(2)^n/3)²)))`
-/

namespace A146042.P15704124129848649743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A106447 ⌊(Real.sqrt (2 : ℝ) ^ n / 3) ^ 2⌋.toNat)

end

end A146042.P15704124129848649743

/-! ## A146042.P13998859583743096910

`floor(2^(n+1)/(n+1))-A291166(floor(2^n/(n+1)))`
-/

namespace A146042.P13998859583743096910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ (n + 1) : ℚ) / (n + 1 : ℚ)⌋ - A291166 ⌊(2 ^ n : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A146042.P13998859583743096910

/-! ## A146042.P9190563601868958418

`A012265(A152046(n))`
-/

namespace A146042.P9190563601868958418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (A152046 n).toNat

end

end A146042.P9190563601868958418

/-!
# A146043: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146043, there is no canonical definition to state claims against.
-/

/-! ## A146043.P13534580138138870627

`A146041(A322630(ceil(or(1, 1-n)²/8)))`
-/

namespace A146043.P13534580138138870627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146041 (A322630 ⌈(Int.lor 1 (1 - (n : ℤ)) ^ 2 : ℚ) / 8⌉.toNat).toNat

end

end A146043.P13534580138138870627

/-! ## A146043.P14345988334644777104

`A091208(A146185(n+1))`
-/

namespace A146043.P14345988334644777104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091208 (A146185 (n + 1)).toNat

end

end A146043.P14345988334644777104

/-! ## A146043.P4511330633352846119

`A356065(A146474(n+1))`
-/

namespace A146043.P4511330633352846119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356065 (A146474 (n + 1)).toNat

end

end A146043.P4511330633352846119

/-! ## A146043.P1877781444733236975

`A286558(A146367(n+1)+1)`
-/

namespace A146043.P1877781444733236975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286558 (A146367 (n + 1) + 1).toNat

end

end A146043.P1877781444733236975

/-!
# A146044: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146044, there is no canonical definition to state claims against.
-/

/-! ## A146044.P3289768751910021356

`A146837((val(n+1, 10)+1)*(n+2))`
-/

namespace A146044.P3289768751910021356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146837 ((SequenceMachineLib.valuation (n + 1) 10 + 1) * (n + 2))

end

end A146044.P3289768751910021356

/-!
# A146045: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 2X4 tee 1,1 1,2 1,3 2,3 1,4 in any orientation.

The programs for A146045, there is no canonical definition to state claims against.
-/

/-! ## A146045.P3123890894889321103

`or(1, A002635(A073992(n+1)))`
-/

namespace A146045.P3123890894889321103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002635 (A073992 (n + 1)).toNat)

end

end A146045.P3123890894889321103

/-! ## A146045.P2807823877806184128

`A028900(A076316(n+1)-A145389(n))`
-/

namespace A146045.P2807823877806184128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028900 (A076316 (n + 1) - A145389 n).toNat

end

end A146045.P2807823877806184128

/-!
# A146046: Number of n X n binary arrays with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146046, there is no canonical definition to state claims against.
-/

/-! ## A146046.P9997643961311586672

`A146048(2*n+3)`
-/

namespace A146046.P9997643961311586672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146048 (2 * n + 3)

end

end A146046.P9997643961311586672

/-!
# A146047: Number of n X n binary arrays symmetric under horizontal reflection with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146047, there is no canonical definition to state claims against.
-/

/-! ## A146047.P10299811508839805876

`A187369(A221365(n)+A009635(n))`
-/

namespace A146047.P10299811508839805876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187369 (A221365 n + A009635 n).toNat

end

end A146047.P10299811508839805876

/-! ## A146047.P6752278163185520054

`A136206(A331331(n)+A278534(n))`
-/

namespace A146047.P6752278163185520054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136206 (A331331 n + A278534 n).toNat

end

end A146047.P6752278163185520054

/-! ## A146047.P3014097642639738914

`A099608(xor(A303742(n), A328358(n)))`
-/

namespace A146047.P3014097642639738914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099608 (Int.xor (A303742 n) (A328358 n)).toNat

end

end A146047.P3014097642639738914

/-!
# A146048: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146048, there is no canonical definition to state claims against.
-/

/-! ## A146048.P7284420664140790126

`A146046(floor(n/2)^floor(atan(n)))`
-/

namespace A146048.P7284420664140790126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146046 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 2⌋ : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat

end

end A146048.P7284420664140790126

/-! ## A146048.P10190889685651225597

`57%A005496(∏[gcd(2, n)]-1)`
-/

namespace A146048.P10190889685651225597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 57 (A005496 (∏ j ∈ Finset.range (n + 1), f1 j - 1))

end

end A146048.P10190889685651225597

/-! ## A146048.P6764907754766960396

`A091251(A325859(n))`
-/

namespace A146048.P6764907754766960396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091251 (A325859 n).toNat

end

end A146048.P6764907754766960396

/-! ## A146048.P17296235698277947117

`A110263(A146138(n+1))`
-/

namespace A146048.P17296235698277947117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110263 (A146138 (n + 1)).toNat

end

end A146048.P17296235698277947117

/-! ## A146048.P9599675454789781461

`filter[A146149(n+1), A039985(#)]`
-/

namespace A146048.P9599675454789781461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146149 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039985 (f1 j).toNat = 1) n)

end

end A146048.P9599675454789781461

/-!
# A146049: Number of n X n binary arrays symmetric about main diagonal with all 1's connected only in a 2 X 2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146049, there is no canonical definition to state claims against.
-/

/-! ## A146049.P9001669644904111409

`A146051(2*(n+2))`
-/

namespace A146049.P9001669644904111409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146051 (2 * (n + 2))

end

end A146049.P9001669644904111409

/-! ## A146049.P5003504127499789687

`A325461(A009211(n))`
-/

namespace A146049.P5003504127499789687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325461 (A009211 n).toNat

end

end A146049.P5003504127499789687

/-!
# A146050: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146050, there is no canonical definition to state claims against.
-/

/-! ## A146050.P4842373264889662174

`A290966(A146606(n+4))-A238535(A146606(n+1))`
-/

namespace A146050.P4842373264889662174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290966 (A146606 (n + 4)).toNat - A238535 (A146606 (n + 1)).toNat

end

end A146050.P4842373264889662174

/-! ## A146050.P9235403482043025583

`A147500((n+1)^(val(n+1, 10)+1))`
-/

namespace A146050.P9235403482043025583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147500 ((n + 1) ^ (SequenceMachineLib.valuation (n + 1) 10 + 1))

end

end A146050.P9235403482043025583

/-! ## A146050.P3615292084982437360

`A156724(A132780(n))`
-/

namespace A146050.P3615292084982437360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156724 (A132780 n).toNat

end

end A146050.P3615292084982437360

/-! ## A146050.P17435686091211004357

`A147502(A310973(n))`
-/

namespace A146050.P17435686091211004357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147502 (A310973 n).toNat

end

end A146050.P17435686091211004357

/-! ## A146050.P32024735678790716

`A243714(A222589(n))`
-/

namespace A146050.P32024735678790716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243714 (A222589 n).toNat

end

end A146050.P32024735678790716

/-!
# A146051: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146051, there is no canonical definition to state claims against.
-/

/-! ## A146051.P143294138434389640

`A103841(A146911(n+1))`
-/

namespace A146051.P143294138434389640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103841 (A146911 (n + 1)).toNat

end

end A146051.P143294138434389640

/-! ## A146051.P10721230860386994620

`A131319(A145957(n+1))`
-/

namespace A146051.P10721230860386994620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131319 (A145957 (n + 1)).toNat

end

end A146051.P10721230860386994620

/-! ## A146051.P6077946459056340393

`A196186(A147045(n+1))`
-/

namespace A146051.P6077946459056340393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196186 (A147045 (n + 1)).toNat

end

end A146051.P6077946459056340393

/-! ## A146051.P12701927211918691972

`A347707(A147195(n+1))`
-/

namespace A146051.P12701927211918691972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347707 (A147195 (n + 1)).toNat

end

end A146051.P12701927211918691972

/-! ## A146051.P4099789359990002019

`A352241(A147399(n+1))`
-/

namespace A146051.P4099789359990002019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352241 (A147399 (n + 1)).toNat

end

end A146051.P4099789359990002019

/-!
# A146053: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 2X2 block with tail 1,1 1,2 1,3 2,2 2,3 in any orientation.

The programs for A146053, there is no canonical definition to state claims against.
-/

/-! ## A146053.P10980189271414774229

`A161154(A161131(char[1]+n))`
-/

namespace A146053.P10980189271414774229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161154 (A161131 ((if ∃ j, f1 j = n then 1 else 0) + n)).toNat

end

end A146053.P10980189271414774229

/-! ## A146053.P10193805148806957280

`A116649(A101499(n))`
-/

namespace A146053.P10193805148806957280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116649 (A101499 n).toNat

end

end A146053.P10193805148806957280

/-!
# A146054: Number of n X n binary arrays with all ones connected only in a 2X3 U in any orientation.

The programs for A146054, there is no canonical definition to state claims against.
-/

/-! ## A146054.P15676760501572150973

`A146056(2*(n+2))`
-/

namespace A146054.P15676760501572150973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146056 (2 * (n + 2))

end

end A146054.P15676760501572150973

/-!
# A146056: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 2X3 U in any orientation.

The programs for A146056, there is no canonical definition to state claims against.
-/

/-! ## A146056.P3507312082531824168

`A207873(A095326(n+1))`
-/

namespace A146056.P3507312082531824168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207873 (A095326 (n + 1)).toNat

end

end A146056.P3507312082531824168

/-! ## A146056.P6722373442476272399

`and(A147163(n+5), A147254(n+1))`
-/

namespace A146056.P6722373442476272399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A147163 (n + 5)) (A147254 (n + 1))

end

end A146056.P6722373442476272399

/-! ## A146056.P590219373384921409

`A147076(n+1)+A028930(A146062(n+1))`
-/

namespace A146056.P590219373384921409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147076 (n + 1) + A028930 (A146062 (n + 1)).toNat

end

end A146056.P590219373384921409

/-! ## A146056.P18417209785154287704

`A001650(∑[A283918(n+1)]^A003165(n+1))`
-/

namespace A146056.P18417209785154287704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A003165 (n + 1) : ℤ))).toNat

end

end A146056.P18417209785154287704

/-! ## A146056.P7080612691489166863

`A147562(A058952(n+1))%A385435(A363429(n))`
-/

namespace A146056.P7080612691489166863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A147562 (A058952 (n + 1)).toNat) (A385435 (A363429 n).toNat)

end

end A146056.P7080612691489166863

/-!
# A146057: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 2X3 U in any orientation.

The programs for A146057, there is no canonical definition to state claims against.
-/

/-! ## A146057.P17397392587582756843

`A146059(2*(n+2))`
-/

namespace A146057.P17397392587582756843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146059 (2 * (n + 2))

end

end A146057.P17397392587582756843

/-! ## A146057.P3968587039116849746

`A318719(A074862(n+1))`
-/

namespace A146057.P3968587039116849746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (A074862 (n + 1)).toNat

end

end A146057.P3968587039116849746

/-! ## A146057.P8626329448418083721

`A317543(A091489(n+2))`
-/

namespace A146057.P8626329448418083721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317543 (A091489 (n + 2)).toNat

end

end A146057.P8626329448418083721

/-!
# A146058: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 2X3 U in any orientation.

The programs for A146058, there is no canonical definition to state claims against.
-/

/-! ## A146058.P5164001822944369698

`A072089(A146369(n+2))`
-/

namespace A146058.P5164001822944369698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (A146369 (n + 2)).toNat

end

end A146058.P5164001822944369698

/-! ## A146058.P10469775435132104013

`A124741(A124753(n*A213652(n)))`
-/

namespace A146058.P10469775435132104013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124741 (A124753 ((n : ℤ) * A213652 n).toNat).toNat

end

end A146058.P10469775435132104013

/-!
# A146059: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 2X3 U in any orientation.

The programs for A146059, there is no canonical definition to state claims against.
-/

/-! ## A146059.P15236148939884008828

`A028234(A147220(n+1)+A129296(n+1))`
-/

namespace A146059.P15236148939884008828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A147220 (n + 1) + A129296 (n + 1)).toNat

end

end A146059.P15236148939884008828

/-! ## A146059.P14050683874628242745

`gcd(A002808(A002524(n)), A007092(2*n+1))`
-/

namespace A146059.P14050683874628242745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002808 (A002524 n).toNat) (A007092 (2 * n + 1))

end

end A146059.P14050683874628242745

/-!
# A146060: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 2X3 U in any orientation.

The programs for A146060, there is no canonical definition to state claims against.
-/

/-! ## A146060.P1506640716260424794

`or(1, A291168(∑[n+4]-3))`
-/

namespace A146060.P1506640716260424794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A291168 (∑ j ∈ Finset.range (n + 1), f1 j - 3))

end

end A146060.P1506640716260424794

/-! ## A146060.P11825123802921092233

`A291168(char[2^n-1]+∑[n+4]-3)`
-/

namespace A146060.P11825123802921092233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291168 (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 3)).toNat

end

end A146060.P11825123802921092233

/-! ## A146060.P1558424286909953646

`A287286(A184297(n+1))`
-/

namespace A146060.P1558424286909953646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287286 (A184297 (n + 1)).toNat

end

end A146060.P1558424286909953646

/-! ## A146060.P16633214078757340075

`or(1, A085263(A229182(n)))`
-/

namespace A146060.P16633214078757340075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A085263 (A229182 n).toNat)

end

end A146060.P16633214078757340075

/-! ## A146060.P3473124470713802004

`or(1, A228247(A132461(n)))`
-/

namespace A146060.P3473124470713802004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A228247 (A132461 n).toNat)

end

end A146060.P3473124470713802004

/-!
# A146061: Eigentriangle, row sums = A000009, the number of partitions of n into odd parts.

The programs for A146061, there is no canonical definition to state claims against.
-/

/-! ## A146061.P9959700876353736703

`A286752(A101737(n+1))+A097807(n)`
-/

namespace A146061.P9959700876353736703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286752 (A101737 (n + 1)).toNat + A097807 n

end

end A146061.P9959700876353736703

/-! ## A146061.P3366187604828256844

`A144152(n+1)-A082858(A144156(n))`
-/

namespace A146061.P3366187604828256844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144152 (n + 1) - A082858 (A144156 n).toNat

end

end A146061.P3366187604828256844

/-! ## A146061.P7122511000766817510

`A328511(n+1)+A195017(A001924(A130321(n)))`
-/

namespace A146061.P7122511000766817510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328511 (n + 1) + A195017 (A001924 (A130321 n).toNat).toNat

end

end A146061.P7122511000766817510

/-! ## A146061.P14848799690950439984

`A160338(A347481(n+1))-A142150(A004736(n+1))`
-/

namespace A146061.P14848799690950439984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160338 (A347481 (n + 1)).toNat - A142150 (A004736 (n + 1)).toNat

end

end A146061.P14848799690950439984

/-! ## A146061.P2229425786812711423

`A353513(A186434(n+1))+A097807(n)`
-/

namespace A146061.P2229425786812711423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353513 (A186434 (n + 1)).toNat + A097807 n

end

end A146061.P2229425786812711423

/-!
# A146062: Number of n X n binary arrays symmetric under 180 degree rotation with all 1's connected only in a 2 X 3 U in any orientation.

The programs for A146062, there is no canonical definition to state claims against.
-/

/-! ## A146062.P14814386554707067468

`A317543(A018789(1+n))`
-/

namespace A146062.P14814386554707067468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317543 (A018789 (1 + n)).toNat

end

end A146062.P14814386554707067468

/-! ## A146062.P14227302175450831149

`A350535(A369546(n+1))`
-/

namespace A146062.P14227302175450831149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350535 (A369546 (n + 1)).toNat

end

end A146062.P14227302175450831149

/-! ## A146062.P15493944428000797586

`A272882(A074862(n+2))`
-/

namespace A146062.P15493944428000797586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272882 (A074862 (n + 2)).toNat

end

end A146062.P15493944428000797586

/-!
# A146063: Number of n X n binary arrays with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146063, there is no canonical definition to state claims against.
-/

/-! ## A146063.P15976154632543793260

`A146065(2*(n+2))`
-/

namespace A146063.P15976154632543793260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146065 (2 * (n + 2))

end

end A146063.P15976154632543793260

/-!
# A146065: Number of n X n binary arrays symmetric under horizontal and vertical reflection with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146065, there is no canonical definition to state claims against.
-/

/-! ## A146065.P946443159556554338

`A146063(A028310(floor(n/2)))`
-/

namespace A146065.P946443159556554338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146063 (A028310 ⌊(n : ℚ) / 2⌋.toNat).toNat

end

end A146065.P946443159556554338

/-! ## A146065.P4409791967194066776

`A241154(A309283(n)+A309247(n))`
-/

namespace A146065.P4409791967194066776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241154 (A309283 n + A309247 n).toNat

end

end A146065.P4409791967194066776

/-! ## A146065.P14840369510688297103

`and(-3, A053615(or(n, 5^floor(n/2))))`
-/

namespace A146065.P14840369510688297103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A053615 (Int.lor (n : ℤ) (SequenceMachineLib.roundAway ((5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)))).toNat)

end

end A146065.P14840369510688297103

/-! ## A146065.P9216978169552439157

`and(5^floor(n/2), A054576(5^floor(n/2)))`
-/

namespace A146065.P9216978169552439157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) (A054576 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat)

end

end A146065.P9216978169552439157

/-! ## A146065.P6026493804197725182

`A094802(A146242(n+1))`
-/

namespace A146065.P6026493804197725182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094802 (A146242 (n + 1)).toNat

end

end A146065.P6026493804197725182

/-!
# A146066: Number of n X n binary arrays symmetric about main diagonal with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146066, there is no canonical definition to state claims against.
-/

/-! ## A146066.P10018971955684484994

`A146068(2*(n+2))`
-/

namespace A146066.P10018971955684484994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146068 (2 * (n + 2))

end

end A146066.P10018971955684484994

/-! ## A146066.P9094904628965487935

`A146812(A147190(2*n+1))+A123108(A146850(n+2))`
-/

namespace A146066.P9094904628965487935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146812 (A147190 (2 * n + 1)).toNat + A123108 (A146850 (n + 2)).toNat

end

end A146066.P9094904628965487935

/-!
# A146067: Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146067, there is no canonical definition to state claims against.
-/

/-! ## A146067.P12439218296504094099

`A359708(A006723(n+1))`
-/

namespace A146067.P12439218296504094099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359708 (A006723 (n + 1)).toNat

end

end A146067.P12439218296504094099

/-! ## A146067.P15135862480535176112

`A352633(A146449(n+1))`
-/

namespace A146067.P15135862480535176112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352633 (A146449 (n + 1)).toNat

end

end A146067.P15135862480535176112

/-! ## A146067.P7373895251486821667

`A342466(A325578(n+1))`
-/

namespace A146067.P7373895251486821667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342466 (A325578 (n + 1)).toNat

end

end A146067.P7373895251486821667

/-! ## A146067.P11001076005978845249

`filter[A006723(n), A075437(#)]`
-/

namespace A146067.P11001076005978845249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075437 (f1 j).toNat = 1) n)

end

end A146067.P11001076005978845249

/-! ## A146067.P11760343100819655439

`filter[A006723(n), A091447(#)]`
-/

namespace A146067.P11760343100819655439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A091447 (f1 j).toNat = 1) n)

end

end A146067.P11760343100819655439

/-!
# A146068: Number of n X n binary arrays symmetric about the diagonal and under 90 degree rotation with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146068, there is no canonical definition to state claims against.
-/

/-! ## A146068.P4972538227045425829

`A146066(row(floor(C(n, 2)/4))+1)`
-/

namespace A146068.P4972538227045425829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146066 (SequenceMachineLib.triRow ⌊(Nat.choose n 2 : ℚ) / 4⌋.toNat + 1)

end

end A146068.P4972538227045425829

/-! ## A146068.P5377055430878812099

`A347179(A146450(n+1))`
-/

namespace A146068.P5377055430878812099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347179 (A146450 (n + 1)).toNat

end

end A146068.P5377055430878812099

/-! ## A146068.P8738732175816051540

`A358062(A147198(n+1))`
-/

namespace A146068.P8738732175816051540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358062 (A147198 (n + 1)).toNat

end

end A146068.P8738732175816051540

/-! ## A146068.P4972126936351204176

`A147056(A147190(n+1))+A004526(A147206(n+3))`
-/

namespace A146068.P4972126936351204176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147056 (A147190 (n + 1)).toNat + A004526 (A147206 (n + 3)).toNat

end

end A146068.P4972126936351204176

/-! ## A146068.P12635915291792592765

`A147056(A147252(n+1))+A004526(A147206(n+3))`
-/

namespace A146068.P12635915291792592765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147056 (A147252 (n + 1)).toNat + A004526 (A147206 (n + 3)).toNat

end

end A146068.P12635915291792592765

/-!
# A146069: Number of n X n binary arrays symmetric under 90 degree rotation with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146069, there is no canonical definition to state claims against.
-/

/-! ## A146069.P17550933907878453553

`A212321(A326588(2*n)+A303297(n+1))`
-/

namespace A146069.P17550933907878453553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212321 (A326588 (2 * n) + A303297 (n + 1)).toNat

end

end A146069.P17550933907878453553

/-! ## A146069.P8481316018039673647

`A291168(∑[floor(2*sqrt(n))+n])`
-/

namespace A146069.P8481316018039673647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * Real.sqrt (n : ℝ)⌋ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291168 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A146069.P8481316018039673647

/-! ## A146069.P18195260100042635298

`A093513(floor(n/3)^∑[floor(n/5)])`
-/

namespace A146069.P18195260100042635298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093513 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 3⌋ : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ))).toNat

end

end A146069.P18195260100042635298

/-! ## A146069.P12072142348297808252

`A160124(C(n, 5))%(C(n, 4)+1)+1`
-/

namespace A146069.P12072142348297808252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A160124 (Nat.choose n 5)) (Nat.choose n 4 + 1 : ℤ) + 1

end

end A146069.P12072142348297808252

/-! ## A146069.P1741742067874294222

`A033260(A149544(n))`
-/

namespace A146069.P1741742067874294222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033260 (A149544 n).toNat

end

end A146069.P1741742067874294222

/-!
# A146070: Number of n X n binary arrays symmetric under 180 degree rotation with all ones connected only in a 5-point zee 1,1 2,1 2,2 2,3 3,3 in any orientation.

The programs for A146070, there is no canonical definition to state claims against.
-/

/-! ## A146070.P3431283451509827250

`A158405(2*A161779(n))`
-/

namespace A146070.P3431283451509827250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158405 (2 * A161779 n).toNat

end

end A146070.P3431283451509827250

/-! ## A146070.P12540083888163481225

`and(A027748(A363546(n)), A355165(n))`
-/

namespace A146070.P12540083888163481225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027748 (A363546 n).toNat) (A355165 n)

end

end A146070.P12540083888163481225

/-! ## A146070.P9361274069355770575

`A334690(A102726(n))%A000079(n+1)`
-/

namespace A146070.P9361274069355770575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A334690 (A102726 n).toNat) (A000079 (n + 1))

end

end A146070.P9361274069355770575

/-!
# A146071: Consider A145834 as the first step of the sieving (subtracting the sum of its prime factors with repetition from the composite numbers). This sequence is the result of the subsequent application of above described sieving - thus all terms of this sequence arise as prime numbers.

The programs for A146071, there is no canonical definition to state claims against.
-/

/-! ## A146071.P8231677200003503462

`A353051(Δ[A053767(n)])`
-/

namespace A146071.P8231677200003503462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353051 (f1 (n + 1) - f1 n).toNat

end

end A146071.P8231677200003503462

/-!
# A146075: Weight distribution of [41,21,9] binary quadratic-residue (or QR) code.

The programs for A146075, there is no canonical definition to state claims against.
-/

/-! ## A146075.P3436742296739811607

`A165190(ceil(n/8)^comp[4*n])`
-/

namespace A146075.P3436742296739811607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (⌈(n : ℚ) / 8⌉ ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n).toNat

end

end A146075.P3436742296739811607

/-! ## A146075.P13765438413169787940

`A127477(A305046(n+1))`
-/

namespace A146075.P13765438413169787940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127477 (A305046 (n + 1)).toNat

end

end A146075.P13765438413169787940

/-! ## A146075.P9535418081282188951

`A247889(A254783(n+1))`
-/

namespace A146075.P9535418081282188951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247889 (A254783 (n + 1)).toNat

end

end A146075.P9535418081282188951

/-! ## A146075.P3210234741724173473

`A028899(A244106(n+9))`
-/

namespace A146075.P3210234741724173473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028899 (A244106 (n + 9)).toNat

end

end A146075.P3210234741724173473

/-! ## A146075.P11876660774790922518

`A063656(C(A055022(n), n))`
-/

namespace A146075.P11876660774790922518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063656 (Nat.choose (A055022 n).toNat n)

end

end A146075.P11876660774790922518

/-!
# A146076: Sum of even divisors of n.

The programs for A146076, the canonical program `A146076.P5513778411624192836` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146076 has offset 1).

The definition of A146076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146076.P5513778411624192836

`A000203(n+1)-A000593(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146076

/-- `A000203(n+1)-A000593(n+1)` -/
def P5513778411624192836.Spec : Prop :=
  ∀ n, P5513778411624192836.a n = A146076 (n + 1)

theorem P5513778411624192836.correct : P5513778411624192836.Spec := by
  intro n
  simp only [A146076, Nat.add_sub_cancel]

end A146076

/-! ## A146076.P9121843655604226059

`A000203(n+1)*(1-1/A038712(n+1))`
-/

namespace A146076.P9121843655604226059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) * (1 - 1 / (A038712 (n + 1) : ℚ))

end

end A146076.P9121843655604226059

namespace A146076

/-- `A000203(n+1)*(1-1/A038712(n+1))` -/
def P9121843655604226059.Spec : Prop :=
  ∀ n, P9121843655604226059.a n = (A146076 (n + 1) : ℚ)

end A146076

/-! ## A146076.P17104987525111824100

`∑{d}[1+n, #%or(1, #)]`
-/

namespace A146076.P17104987525111824100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d % Nat.lor 1 d

end

end A146076.P17104987525111824100

namespace A146076

/-- `∑{d}[1+n, #%or(1, #)]` -/
def P17104987525111824100.Spec : Prop :=
  ∀ n, (P17104987525111824100.a n : ℤ) = A146076 (n + 1)

end A146076

/-! ## A146076.P12882711641551086365

`2*∑{d}[∑[n]%(n+1), #]`
-/

namespace A146076.P12882711641551086365
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ d ∈ Nat.divisors (f1 n), d)

end

end A146076.P12882711641551086365

namespace A146076

/-- `2*∑{d}[∑[n]%(n+1), #]` -/
def P12882711641551086365.Spec : Prop :=
  ∀ n, (P12882711641551086365.a n : ℤ) = A146076 (n + 1)

end A146076

/-! ## A146076.P11199139179691809960

`∑{d}[1+n, (#+1)%2*#]`
-/

namespace A146076.P11199139179691809960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d + 1) % 2 * d

end

end A146076.P11199139179691809960

namespace A146076

/-- `∑{d}[1+n, (#+1)%2*#]` -/
def P11199139179691809960.Spec : Prop :=
  ∀ n, (P11199139179691809960.a n : ℤ) = A146076 (n + 1)

end A146076

/-! ## A146076.P7955199529213491772

`∑{d}[∑[n+1]%(n+1), (n+1)/#]`
-/

namespace A146076.P7955199529213491772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (d : ℚ)

end

end A146076.P7955199529213491772

namespace A146076

/-- `∑{d}[∑[n+1]%(n+1), (n+1)/#]` -/
def P7955199529213491772.Spec : Prop :=
  ∀ n, P7955199529213491772.a n = (A146076 (n + 1) : ℚ)

end A146076

/-! ## A146076.P13830569273561043312

`∑{d}[n+1, (1+(-1)^#)*(n+1)/#]`
-/

namespace A146076.P13830569273561043312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 + (-1) ^ d : ℚ) * ((n + 1 : ℚ) / (d : ℚ))

end

end A146076.P13830569273561043312

namespace A146076

/-- `∑{d}[n+1, (1+(-1)^#)*(n+1)/#]` -/
def P13830569273561043312.Spec : Prop :=
  ∀ n, P13830569273561043312.a n = (A146076 (n + 1) : ℚ)

end A146076

/-! ## A146076.P10271450421225918798

`2*∑{d}[∑[A001057(n)], #]`
-/

namespace A146076.P10271450421225918798
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A146076.P10271450421225918798

namespace A146076

/-- `2*∑{d}[∑[A001057(n)], #]` -/
def P10271450421225918798.Spec : Prop :=
  ∀ n, (P10271450421225918798.a n : ℤ) = A146076 (n + 1)

end A146076

/-! ## A146076.P4889902237874598433

`2*n%2*A245092(n)`
-/

namespace A146076.P4889902237874598433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (n % 2) : ℕ) : ℤ) * A245092 n

end

end A146076.P4889902237874598433

namespace A146076

/-- `2*n%2*A245092(n)` -/
def P4889902237874598433.Spec : Prop :=
  ∀ n, P4889902237874598433.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P11596600174323553540

`and(1, n)*A326136(n+1)`
-/

namespace A146076.P11596600174323553540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) * A326136 (n + 1)

end

end A146076.P11596600174323553540

namespace A146076

/-- `and(1, n)*A326136(n+1)` -/
def P11596600174323553540.Spec : Prop :=
  ∀ n, P11596600174323553540.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P8890319112730484910

`2*and(1, n)*A000203(floor(n/2)+1)`
-/

namespace A146076.P8890319112730484910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.land 1 n : ℤ) * A000203 (⌊(n : ℚ) / 2⌋ + 1).toNat

end

end A146076.P8890319112730484910

namespace A146076

/-- `2*and(1, n)*A000203(floor(n/2)+1)` -/
def P8890319112730484910.Spec : Prop :=
  ∀ n, P8890319112730484910.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P4101771483167489516

`A010673(n)*A245092(n)`
-/

namespace A146076.P4101771483167489516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n * A245092 n

end

end A146076.P4101771483167489516

namespace A146076

/-- `A010673(n)*A245092(n)` -/
def P4101771483167489516.Spec : Prop :=
  ∀ n, P4101771483167489516.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P7551736849863472332

`A000035(n)*A326136(n+1)`
-/

namespace A146076.P7551736849863472332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A326136 (n + 1)

end

end A146076.P7551736849863472332

namespace A146076

/-- `A000035(n)*A326136(n+1)` -/
def P7551736849863472332.Spec : Prop :=
  ∀ n, P7551736849863472332.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P12783403811967134653

`A010673(n)*A326065(n+1)`
-/

namespace A146076.P12783403811967134653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010673 n * A326065 (n + 1)

end

end A146076.P12783403811967134653

namespace A146076

/-- `A010673(n)*A326065(n+1)` -/
def P12783403811967134653.Spec : Prop :=
  ∀ n, P12783403811967134653.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P7824311978562192557

`(1-A033999(n))*A245092(n)`
-/

namespace A146076.P7824311978562192557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A033999 n) * A245092 n

end

end A146076.P7824311978562192557

namespace A146076

/-- `(1-A033999(n))*A245092(n)` -/
def P7824311978562192557.Spec : Prop :=
  ∀ n, P7824311978562192557.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P18252194886572238432

`lcm(A010673(n), A326136(n+1))`
-/

namespace A146076.P18252194886572238432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010673 n) (A326136 (n + 1))

end

end A146076.P18252194886572238432

namespace A146076

/-- `lcm(A010673(n), A326136(n+1))` -/
def P18252194886572238432.Spec : Prop :=
  ∀ n, (P18252194886572238432.a n : ℤ) = A146076 (n + 1)

end A146076

/-! ## A146076.P14899110925179978866

`and(2, A004277(n))*A245092(n)`
-/

namespace A146076.P14899110925179978866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A004277 n) * A245092 n

end

end A146076.P14899110925179978866

namespace A146076

/-- `and(2, A004277(n))*A245092(n)` -/
def P14899110925179978866.Spec : Prop :=
  ∀ n, P14899110925179978866.a n = A146076 (n + 1)

end A146076

/-! ## A146076.P1543185905992943913

`A326052(n+1)+A326050(n+1)`
-/

namespace A146076.P1543185905992943913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326052 (n + 1) + A326050 (n + 1)

end

end A146076.P1543185905992943913

namespace A146076

/-- `A326052(n+1)+A326050(n+1)` -/
def P1543185905992943913.Spec : Prop :=
  ∀ n, P1543185905992943913.a n = A146076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1543185905992943913.correct : P1543185905992943913.Spec := by
  intro n
  simp only [A146076, Nat.add_sub_cancel, A146076.P1543185905992943913.a, A146076.P5513778411624192836.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A326050, A326050.P4515014402688933711.a, A326052, A326052.P4438226606935639787.a, A050452, A050452.P8848155708238405563.a, A082052, A082052.P17956952017327585217.f1, A082052.P17956952017327585217.a, A050449, A050449.P3812122387069373176.f1, A050449.P3812122387069373176.a, A166486, A166486.P13501783531280266850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A146076

/-! ## A146076.P9518379735627848015

`A000593(n+1)-A002129(n+1)`
-/

namespace A146076.P9518379735627848015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) - A002129 (n + 1)

end

end A146076.P9518379735627848015

namespace A146076

/-- `A000593(n+1)-A002129(n+1)` -/
def P9518379735627848015.Spec : Prop :=
  ∀ n, P9518379735627848015.a n = A146076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9518379735627848015.correct : P9518379735627848015.Spec := by
  intro n
  simp only [A146076, Nat.add_sub_cancel, A146076.P9518379735627848015.a, A146076.P5513778411624192836.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000593, A000593.P10331878810394225172.f1, A000593.P10331878810394225172.a, A002129, A002129.P14132575705783117531.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A146076

/-! ## A146076.P4407792194526194390

`A074400(n+1)-A054785(n+1)`
-/

namespace A146076.P4407792194526194390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1) - A054785 (n + 1)

end

end A146076.P4407792194526194390

namespace A146076

/-- `A074400(n+1)-A054785(n+1)` -/
def P4407792194526194390.Spec : Prop :=
  ∀ n, P4407792194526194390.a n = A146076 (n + 1)

end A146076

/-!
# A146078: Expansion of 1/(1-x*(1-9*x)).

The programs for A146078, the canonical program `A146078.P3938494697576129915` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146078 has offset 0).

The definition of A146078 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+9x^2))` (program `A146078.P3938494697576129915`, by `A146078.P3938494697576129915.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146078.P3938494697576129915

`ogf(1/(1-x+9x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146078

/-- `ogf(1/(1-x+9x^2))` -/
def P3938494697576129915.Spec : Prop :=
  ∀ n, P3938494697576129915.a n = A146078 n

theorem P3938494697576129915.correct : P3938494697576129915.Spec := by
  intro n
  simp only [A146078]

end A146078

/-! ## A146078.P10530262501282904823

`a(n-1)-9*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146078.P10530262501282904823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 9 * a (n - 2)

end

end A146078.P10530262501282904823

namespace A146078

/-- `a(n-1)-9*a(n-2)` -/
def P10530262501282904823.Spec : Prop :=
  ∀ n, P10530262501282904823.a n = A146078 n

/-- Found by the tactic `generating_function`. -/
theorem P10530262501282904823.correct : P10530262501282904823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146078, Nat.add_sub_cancel, A146078.P10530262501282904823.a, A146078.P3938494697576129915.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146078

/-! ## A146078.P357302648095626740

`∑{#}[n, A109466(C(n+1, 2)+#)*9^(n-#)]`
-/

namespace A146078.P357302648095626740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A109466 (Nat.choose (n + 1) 2 + k) : ℚ) * (9 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A146078.P357302648095626740

namespace A146078

/-- `∑{#}[n, A109466(C(n+1, 2)+#)*9^(n-#)]` -/
def P357302648095626740.Spec : Prop :=
  ∀ n, P357302648095626740.a n = (A146078 n : ℚ)

end A146078

/-! ## A146078.P3224293521654576878

`∏[(a(n-1)-9)/a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A146078.P3224293521654576878
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (f1 (n - 1) - 9) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A146078.P3224293521654576878

namespace A146078

/-- `∏[(a(n-1)-9)/a(n-1)]` -/
def P3224293521654576878.Spec : Prop :=
  ∀ n, P3224293521654576878.a n = (A146078 n : ℚ)

end A146078

/-! ## A146078.P13083397121428689179

`A133665(n)-2*a(n-1)` with `a(0)=1`
-/

namespace A146078.P13083397121428689179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A133665 n - 2 * a (n - 1)

end

end A146078.P13083397121428689179

namespace A146078

/-- `A133665(n)-2*a(n-1)` -/
def P13083397121428689179.Spec : Prop :=
  ∀ n, P13083397121428689179.a n = A146078 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13083397121428689179.correct : P13083397121428689179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146078] [A146078.P13083397121428689179.a, A146078.P3938494697576129915.a] [A133665, A133665.P16946203945819826560.a]

end A146078

/-! ## A146078.P4262145929749200223

`∑{#}[floor(n/2), C(n-#, #)*(-9)^#]`
-/

namespace A146078.P4262145929749200223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-9) ^ k

end

end A146078.P4262145929749200223

namespace A146078

/-- `∑{#}[floor(n/2), C(n-#, #)*(-9)^#]` -/
def P4262145929749200223.Spec : Prop :=
  ∀ n, P4262145929749200223.a n = A146078 n

end A146078

/-!
# A146079: Period 9: repeat 2,4,8,5,4,5,8,4,2.

The programs for A146079, the canonical program `A146079.P6492804251308497016` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146079 has offset 0).

The definition of A146079 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A146079.anchor (n : ℕ) : A146079 n = (([2, 4, 8, 5, 4, 5, 8, 4, 2].getD (n % 9) 0 : ℕ) : ℤ)` in `Proof.A146.A146079`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146079.P6492804251308497016

`a(n-9)` with `a(0)=2, a(1)=4, a(2)=8, a(3)=5, a(4)=4, a(5)=5, a(6)=8, a(7)=4, a(8)=2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146079

/-- `a(n-9)` -/
def P6492804251308497016.Spec : Prop :=
  ∀ n, (P6492804251308497016.a n : ℤ) = A146079 n

theorem P6492804251308497016.correct : P6492804251308497016.Spec := by
  intro n
  simp only [A146079]

end A146079

/-!
# A146080: Expansion of 1/(1-x*(1-10*x)).

The programs for A146080, the canonical program `A146080.P13445032914508050931` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146080 has offset 0).

The definition of A146080 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+10x^2))` (program `A146080.P13445032914508050931`, by `A146080.P13445032914508050931.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146080.P13445032914508050931

`ogf(1/(1-x+10x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146080

/-- `ogf(1/(1-x+10x^2))` -/
def P13445032914508050931.Spec : Prop :=
  ∀ n, P13445032914508050931.a n = A146080 n

theorem P13445032914508050931.correct : P13445032914508050931.Spec := by
  intro n
  simp only [A146080]

end A146080

/-! ## A146080.P14021051112959672265

`a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146080.P14021051112959672265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 10 * a (n - 2)

end

end A146080.P14021051112959672265

namespace A146080

/-- `a(n-1)-10*a(n-2)` -/
def P14021051112959672265.Spec : Prop :=
  ∀ n, P14021051112959672265.a n = A146080 n

/-- Found by the tactic `generating_function`. -/
theorem P14021051112959672265.correct : P14021051112959672265.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146080, Nat.add_sub_cancel, A146080.P14021051112959672265.a, A146080.P13445032914508050931.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146080

/-! ## A146080.P11380069794034545784

`∑{#}[n, A109466(C(n+1, 2)+#)*10^(n-#)]`
-/

namespace A146080.P11380069794034545784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A109466 (Nat.choose (n + 1) 2 + k) : ℚ) * (10 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A146080.P11380069794034545784

namespace A146080

/-- `∑{#}[n, A109466(C(n+1, 2)+#)*10^(n-#)]` -/
def P11380069794034545784.Spec : Prop :=
  ∀ n, P11380069794034545784.a n = (A146080 n : ℚ)

end A146080

/-! ## A146080.P13767041470901299156

`a(n-1)-(a(n-2)+a(n-2)/(1/3)²)` with `a(0)=1, a(1)=1`
-/

namespace A146080.P13767041470901299156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (a (n - 2) + a (n - 2) / ((1 : ℚ) / 3) ^ 2)

end

end A146080.P13767041470901299156

namespace A146080

/-- `a(n-1)-(a(n-2)+a(n-2)/(1/3)²)` -/
def P13767041470901299156.Spec : Prop :=
  ∀ n, P13767041470901299156.a n = (A146080 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13767041470901299156.correct : P13767041470901299156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146080, Nat.add_sub_cancel, A146080.P13767041470901299156.a, A146080.P13445032914508050931.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146080

/-! ## A146080.P3388784140640373739

`a(n-1)-a(n-2)/(1/3)²-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146080.P3388784140640373739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - a (n - 2) / ((1 : ℚ) / 3) ^ 2 - a (n - 2)

end

end A146080.P3388784140640373739

namespace A146080

/-- `a(n-1)-a(n-2)/(1/3)²-a(n-2)` -/
def P3388784140640373739.Spec : Prop :=
  ∀ n, P3388784140640373739.a n = (A146080 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3388784140640373739.correct : P3388784140640373739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146080, Nat.add_sub_cancel, A146080.P3388784140640373739.a, A146080.P13445032914508050931.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146080

/-! ## A146080.P1194137831721654561

`∏[1-10/a(n-1)]/4` with `a(0)=4, a(1)=1`
-/

namespace A146080.P1194137831721654561
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  1 - 10 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 4

end

end A146080.P1194137831721654561

namespace A146080

/-- `∏[1-10/a(n-1)]/4` -/
def P1194137831721654561.Spec : Prop :=
  ∀ n, P1194137831721654561.a n = (A146080 n : ℚ)

end A146080

/-! ## A146080.P17231189484831672385

`∑{#}[floor(n/2), C(n-#, #)*(-10)^#]`
-/

namespace A146080.P17231189484831672385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-10) ^ k

end

end A146080.P17231189484831672385

namespace A146080

/-- `∑{#}[floor(n/2), C(n-#, #)*(-10)^#]` -/
def P17231189484831672385.Spec : Prop :=
  ∀ n, P17231189484831672385.a n = A146080 n

end A146080

/-!
# A146081: First differences of A145980.

The programs for A146081, the canonical program `A146081.P3586309163147182051` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146081 has offset 0).

The definition of A146081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146081.P3586309163147182051

`74*n+110`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146081

/-- `74*n+110` -/
def P3586309163147182051.Spec : Prop :=
  ∀ n, (P3586309163147182051.a n : ℤ) = A146081 n

theorem P3586309163147182051.correct : P3586309163147182051.Spec := by
  intro n
  simp only [A146081]

end A146081

/-!
# A146082: a(n) = A146081(n) mod 9.

The programs for A146082, the canonical program `A146082.P4938261948382299047` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146082 has offset 0).

The definition of A146082 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146082.P14586874301250303883

`(74*n+110)%9`
-/

namespace A146082.P14586874301250303883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (74 * n + 110) % 9

end

end A146082.P14586874301250303883

namespace A146082

/-- `(74*n+110)%9` -/
def P14586874301250303883.Spec : Prop :=
  ∀ n, (P14586874301250303883.a n : ℤ) = A146082 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14586874301250303883.correct : P14586874301250303883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146082] [A146082.P14586874301250303883.a, A146082.P4938261948382299047.a] [A146081, A146081.P3586309163147182051.a]

end A146082

/-! ## A146082.P4938261948382299047

`A146081(n)%9`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146082

/-- `A146081(n)%9` -/
def P4938261948382299047.Spec : Prop :=
  ∀ n, P4938261948382299047.a n = A146082 n

theorem P4938261948382299047.correct : P4938261948382299047.Spec := by
  intro n
  simp only [A146082]

end A146082

/-!
# A146083: Expansion of 1/(1 - x*(1 - 11*x)).

The programs for A146083, the canonical program `A146083.P3500874003958137541` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146083 has offset 0).

The definition of A146083 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+11x^2))` (program `A146083.P3500874003958137541`, by `A146083.P3500874003958137541.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146083.P3500874003958137541

`ogf(1/(1-x+11x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146083

/-- `ogf(1/(1-x+11x^2))` -/
def P3500874003958137541.Spec : Prop :=
  ∀ n, P3500874003958137541.a n = A146083 n

theorem P3500874003958137541.correct : P3500874003958137541.Spec := by
  intro n
  simp only [A146083]

end A146083

/-! ## A146083.P5615046850567660809

`a(n-1)-11*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146083.P5615046850567660809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 11 * a (n - 2)

end

end A146083.P5615046850567660809

namespace A146083

/-- `a(n-1)-11*a(n-2)` -/
def P5615046850567660809.Spec : Prop :=
  ∀ n, P5615046850567660809.a n = A146083 n

/-- Found by the tactic `generating_function`. -/
theorem P5615046850567660809.correct : P5615046850567660809.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146083, Nat.add_sub_cancel, A146083.P5615046850567660809.a, A146083.P3500874003958137541.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146083

/-! ## A146083.P462812085387312005

`∑{#}[n, A109466(C(n+1, 2)+#)*11^(n-#)]`
-/

namespace A146083.P462812085387312005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A109466 (Nat.choose (n + 1) 2 + k) : ℚ) * (11 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A146083.P462812085387312005

namespace A146083

/-- `∑{#}[n, A109466(C(n+1, 2)+#)*11^(n-#)]` -/
def P462812085387312005.Spec : Prop :=
  ∀ n, P462812085387312005.a n = (A146083 n : ℚ)

end A146083

/-! ## A146083.P3057460329579048126

`∑{#}[floor(n/2), C(n-#, #)*(-11)^#]`
-/

namespace A146083.P3057460329579048126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℤ) * (-11) ^ k

end

end A146083.P3057460329579048126

namespace A146083

/-- `∑{#}[floor(n/2), C(n-#, #)*(-11)^#]` -/
def P3057460329579048126.Spec : Prop :=
  ∀ n, P3057460329579048126.a n = A146083 n

end A146083

/-!
# A146084: Expansion of 1/(1-x(1-12x)).

The programs for A146084, the canonical program `A146084.P4827488879670690483` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146084 has offset 0).

The definition of A146084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x+12x^2))` (program `A146084.P4827488879670690483`, by `A146084.P4827488879670690483.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A146084.P4827488879670690483

`ogf(1/(1-x+12x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146084

/-- `ogf(1/(1-x+12x^2))` -/
def P4827488879670690483.Spec : Prop :=
  ∀ n, P4827488879670690483.a n = A146084 n

theorem P4827488879670690483.correct : P4827488879670690483.Spec := by
  intro n
  simp only [A146084]

end A146084

/-! ## A146084.P17301781059169104522

`a(n-1)-12*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A146084.P17301781059169104522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - 12 * a (n - 2)

end

end A146084.P17301781059169104522

namespace A146084

/-- `a(n-1)-12*a(n-2)` -/
def P17301781059169104522.Spec : Prop :=
  ∀ n, P17301781059169104522.a n = A146084 n

/-- Found by the tactic `generating_function`. -/
theorem P17301781059169104522.correct : P17301781059169104522.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146084, Nat.add_sub_cancel, A146084.P17301781059169104522.a, A146084.P4827488879670690483.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146084

/-!
# A146085: Positive integers a(n) such that for every integer m == 1 (mod 3), m >= 4, there exists a unique representation of m as a sum of the form a(l) + 3*a(s).

The programs for A146085, there is no canonical definition to state claims against.
-/

/-! ## A146085.P16458026388582964293

`eq[1, A105186(n)]`
-/

namespace A146085.P16458026388582964293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105186 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A146085.P16458026388582964293

/-! ## A146085.P10971380484313760407

`eq[1, A163325(n)]`
-/

namespace A146085.P10971380484313760407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163325 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A146085.P10971380484313760407

/-! ## A146085.P10366784355936917262

`A163330(∑[n])+1`
-/

namespace A146085.P10366784355936917262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163330 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A146085.P10366784355936917262

/-! ## A146085.P9667381856310066405

`record[A163330(n)+1]`
-/

namespace A146085.P9667381856310066405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163330 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A146085.P9667381856310066405

/-! ## A146085.P550295483870607043

`record[1-A065369(n)]`
-/

namespace A146085.P550295483870607043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A065369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A146085.P550295483870607043

/-! ## A146085.P9699353941201578909

`fo[A163326(n)]+1`
-/

namespace A146085.P9699353941201578909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163326 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A146085.P9699353941201578909

/-! ## A146085.P9187779186794467057

`fo[A163529(n)]+1`
-/

namespace A146085.P9187779186794467057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163529 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A146085.P9187779186794467057

/-! ## A146085.P15388480935267086557

`3*A037314(n)+1`
-/

namespace A146085.P15388480935267086557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A037314 n + 1

end

end A146085.P15388480935267086557

/-! ## A146085.P10110195664778910718

`A163328(∑[n+2]-1)`
-/

namespace A146085.P10110195664778910718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163328 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A146085.P10110195664778910718

/-! ## A146085.P16407895806940995391

`3*A163328(∑[n])+1`
-/

namespace A146085.P16407895806940995391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A163328 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A146085.P16407895806940995391

/-!
# A146086: Number of n-digit numbers with each digit odd where the digits 1 and 3 occur an even number of times.

The programs for A146086, the canonical program `A146086.P5724964958736556546` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146086 has offset 1).

The definition of A146086 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146086.P12995514368732953176

`ogf((3-16x+15x^2)/(1-9x+23x^2-15x^3))`
-/

namespace A146086.P12995514368732953176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -16, 15] [1, -9, 23, -15] n

end

end A146086.P12995514368732953176

namespace A146086

/-- `ogf((3-16x+15x^2)/(1-9x+23x^2-15x^3))` -/
def P12995514368732953176.Spec : Prop :=
  ∀ n, P12995514368732953176.a n = A146086 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12995514368732953176.correct : P12995514368732953176.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A146086, Nat.add_sub_cancel, A146086.P12995514368732953176.a, A146086.P5724964958736556546.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A146086

/-! ## A146086.P2667857780472108716

`(5^(n+1)+2*3^(n+1)+1)/4`
-/

namespace A146086.P2667857780472108716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ (n + 1) + 2 * 3 ^ (n + 1) + 1 : ℚ) / 4

end

end A146086.P2667857780472108716

namespace A146086

/-- `(5^(n+1)+2*3^(n+1)+1)/4` -/
def P2667857780472108716.Spec : Prop :=
  ∀ n, P2667857780472108716.a n = (A146086 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2667857780472108716.correct : P2667857780472108716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A146086, Nat.add_sub_cancel, A146086.P2667857780472108716.a, A146086.P5724964958736556546.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A146086, Nat.add_sub_cancel, A146086.P2667857780472108716.a, A146086.P5724964958736556546.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A146086

/-! ## A146086.P5724964958736556546

`9*a(n-1)-23*a(n-2)+15*a(n-3)` with `a(0)=3, a(1)=11, a(2)=45`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A146086

/-- `9*a(n-1)-23*a(n-2)+15*a(n-3)` -/
def P5724964958736556546.Spec : Prop :=
  ∀ n, P5724964958736556546.a n = A146086 (n + 1)

theorem P5724964958736556546.correct : P5724964958736556546.Spec := by
  intro n
  simp only [A146086, Nat.add_sub_cancel]

end A146086

/-! ## A146086.P94874764154893647

`-xor(∑[5^n+3^n], -1)`
-/

namespace A146086.P94874764154893647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n + 3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1)

end

end A146086.P94874764154893647

namespace A146086

/-- `-xor(∑[5^n+3^n], -1)` -/
def P94874764154893647.Spec : Prop :=
  ∀ n, P94874764154893647.a n = A146086 (n + 1)

end A146086

/-! ## A146086.P2444244437656025269

`5*a(n-1)-(3^n+1)` with `a(0)=3`
-/

namespace A146086.P2444244437656025269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  5 * a (n - 1) - (3 ^ n + 1 : ℤ)

end

end A146086.P2444244437656025269

namespace A146086

/-- `5*a(n-1)-(3^n+1)` -/
def P2444244437656025269.Spec : Prop :=
  ∀ n, P2444244437656025269.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2444244437656025269.correct : P2444244437656025269.Spec := by
  sequence_tactic Tactics.keepers_merged [A146086] [A146086.P2444244437656025269.a, A146086.P5724964958736556546.a] []

end A146086

/-! ## A146086.P206998516501881094

`5^n+3^n+a(n-1)` with `a(0)=3`
-/

namespace A146086.P206998516501881094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  5 ^ n + (3 ^ n + a (n - 1))

end

end A146086.P206998516501881094

namespace A146086

/-- `5^n+3^n+a(n-1)` -/
def P206998516501881094.Spec : Prop :=
  ∀ n, (P206998516501881094.a n : ℤ) = A146086 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P206998516501881094.correct : P206998516501881094.Spec := by
  sequence_tactic Tactics.keepers_merged [A146086] [A146086.P206998516501881094.a, A146086.P5724964958736556546.a] []

end A146086

/-! ## A146086.P1883606164693803284

`1+∑[A074606(n)]`
-/

namespace A146086.P1883606164693803284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074606 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146086.P1883606164693803284

namespace A146086

/-- `1+∑[A074606(n)]` -/
def P1883606164693803284.Spec : Prop :=
  ∀ n, P1883606164693803284.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1883606164693803284.correct : P1883606164693803284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146086] [A146086.P1883606164693803284.f1, A146086.P1883606164693803284.a, A146086.P5724964958736556546.a] [A074606, A074606.P17107400510171925079.a]

end A146086

/-! ## A146086.P7147514034029879850

`∑[A074507(n)]-n`
-/

namespace A146086.P7147514034029879850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074507 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A146086.P7147514034029879850

namespace A146086

/-- `∑[A074507(n)]-n` -/
def P7147514034029879850.Spec : Prop :=
  ∀ n, P7147514034029879850.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7147514034029879850.correct : P7147514034029879850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146086] [A146086.P7147514034029879850.f1, A146086.P7147514034029879850.a, A146086.P5724964958736556546.a] [A074507, A074507.P11026524760515639452.a]

end A146086

/-! ## A146086.P9795136284847998362

`2*A087439(n)+1`
-/

namespace A146086.P9795136284847998362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087439 n + 1

end

end A146086.P9795136284847998362

namespace A146086

/-- `2*A087439(n)+1` -/
def P9795136284847998362.Spec : Prop :=
  ∀ n, P9795136284847998362.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9795136284847998362.correct : P9795136284847998362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146086] [A146086.P9795136284847998362.a, A146086.P5724964958736556546.a] [A087439, A087439.P12745674260093999143.a]

end A146086

/-! ## A146086.P17745624997223693691

`∑[2*A081186(n)]+1`
-/

namespace A146086.P17745624997223693691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A146086.P17745624997223693691

namespace A146086

/-- `∑[2*A081186(n)]+1` -/
def P17745624997223693691.Spec : Prop :=
  ∀ n, P17745624997223693691.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17745624997223693691.correct : P17745624997223693691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146086] [A146086.P17745624997223693691.f1, A146086.P17745624997223693691.a, A146086.P5724964958736556546.a] [A081186, A081186.P6048156065260451589.a]

end A146086

/-! ## A146086.P11088192301847429136

`or(1, ∑[2*(floor(A155603(n)/2)+1)])`
-/

namespace A146086.P11088192301847429136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (⌊(A155603 n : ℚ) / 2⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146086.P11088192301847429136

namespace A146086

/-- `or(1, ∑[2*(floor(A155603(n)/2)+1)])` -/
def P11088192301847429136.Spec : Prop :=
  ∀ n, P11088192301847429136.a n = A146086 (n + 1)

end A146086

/-! ## A146086.P3069981067531683112

`∑[A120950(n)+A004277(n)]`
-/

namespace A146086.P3069981067531683112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120950 n + A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A146086.P3069981067531683112

namespace A146086

/-- `∑[A120950(n)+A004277(n)]` -/
def P3069981067531683112.Spec : Prop :=
  ∀ n, P3069981067531683112.a n = A146086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3069981067531683112.correct : P3069981067531683112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146086] [A146086.P3069981067531683112.f1, A146086.P3069981067531683112.a, A146086.P5724964958736556546.a] [A004277, A004277.P16884561295845951342.a, A120950, A120950.P13378149000170030905.a]

end A146086

/-! ## A146086.P17971365544333955054

`xor(1, ∑[A000351(n)+A000244(n)])`
-/

namespace A146086.P17971365544333955054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n + A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146086.P17971365544333955054

namespace A146086

/-- `xor(1, ∑[A000351(n)+A000244(n)])` -/
def P17971365544333955054.Spec : Prop :=
  ∀ n, P17971365544333955054.a n = A146086 (n + 1)

end A146086

/-!
# A146087: a(n) = 3*A146085(n) - 1.

The programs for A146087, there is no canonical definition to state claims against.
-/

/-! ## A146087.P15351998216339894487

`3*A146085(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A146087.P15351998216339894487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A146085 (n + 1) - 1

end

end A146087.P15351998216339894487

/-! ## A146087.P2041396704200562792

`1+A146091(1+n)`
-/

namespace A146087.P2041396704200562792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A146091 (1 + n)

end

end A146087.P2041396704200562792

/-! ## A146087.P17019352299115036272

`2+A037314(3*n)`
-/

namespace A146087.P17019352299115036272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A037314 (3 * n)

end

end A146087.P17019352299115036272

/-! ## A146087.P16412768778044026334

`2+3*A163330(∑[n])`
-/

namespace A146087.P16412768778044026334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + 3 * A163330 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146087.P16412768778044026334

/-! ## A146087.P1475524944566987886

`A208665(3*n+2)/3`
-/

namespace A146087.P1475524944566987886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208665 (3 * n + 2) : ℚ) / 3

end

end A146087.P1475524944566987886

/-! ## A146087.P4471227135471338329

`A338086(3*n+2)/4`
-/

namespace A146087.P4471227135471338329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338086 (3 * n + 2) : ℚ) / 4

end

end A146087.P4471227135471338329

/-! ## A146087.P12551337251067592350

`A037314(A016789(n))`
-/

namespace A146087.P12551337251067592350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037314 (A016789 n).toNat

end

end A146087.P12551337251067592350

/-! ## A146087.P5257192828988455556

`A017185(A037314(n))`
-/

namespace A146087.P5257192828988455556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017185 (A037314 n).toNat

end

end A146087.P5257192828988455556

/-! ## A146087.P8228167558741677214

`record[A065369(A017185(n))]`
-/

namespace A146087.P8228167558741677214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065369 (A017185 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A146087.P8228167558741677214

/-! ## A146087.P9443406821390792927

`A002517(A146091(n+1))`
-/

namespace A146087.P9443406821390792927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002517 (A146091 (n + 1)).toNat

end

end A146087.P9443406821390792927

/-!
# A146091: a(n) = 3*A146085(n) - 2.

The programs for A146091, there is no canonical definition to state claims against.
-/

/-! ## A146091.P17533708642089400083

`3*A146085(n+1)-2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A146091.P17533708642089400083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A146085 (n + 1) - 2

end

end A146091.P17533708642089400083

/-! ## A146091.P12977504667839094473

`A146087(1+n)-1`
-/

namespace A146091.P12977504667839094473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146087 (1 + n) - 1

end

end A146091.P12977504667839094473

/-! ## A146091.P11576809802806975506

`A037314(3*n+1)`
-/

namespace A146091.P11576809802806975506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037314 (3 * n + 1)

end

end A146091.P11576809802806975506

/-! ## A146091.P1403199893668372550

`1+3*A163330(∑[n])`
-/

namespace A146091.P1403199893668372550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 3 * A163330 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A146091.P1403199893668372550

/-! ## A146091.P7349182113268129057

`-xor(-1, A037314(3*n))`
-/

namespace A146091.P7349182113268129057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-1) (A037314 (3 * n))

end

end A146091.P7349182113268129057

/-! ## A146091.P4884786051120736397

`A208665(3*n+1)/3`
-/

namespace A146091.P4884786051120736397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208665 (3 * n + 1) : ℚ) / 3

end

end A146091.P4884786051120736397

/-! ## A146091.P8031249649460228988

`A338086(3*n+1)/4`
-/

namespace A146091.P8031249649460228988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338086 (3 * n + 1) : ℚ) / 4

end

end A146091.P8031249649460228988

/-! ## A146091.P10814827037592707462

`A017173(A037314(n))`
-/

namespace A146091.P10814827037592707462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017173 (A037314 n).toNat

end

end A146091.P10814827037592707462

/-! ## A146091.P9260447352128708554

`record[A105186(A017209(n))]`
-/

namespace A146091.P9260447352128708554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105186 (A017209 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A146091.P9260447352128708554

/-! ## A146091.P18380568667330440958

`A004483(A146087(n+1))`
-/

namespace A146091.P18380568667330440958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 (A146087 (n + 1)).toNat

end

end A146091.P18380568667330440958

/-!
# A146093: Bell numbers (A000110) read mod 3.

The programs for A146093, the canonical program `A146093.P4301936020464282472` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146093 has offset 0).

The definition of A146093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146093.P4301936020464282472

`A000110(n)%3`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146093

/-- `A000110(n)%3` -/
def P4301936020464282472.Spec : Prop :=
  ∀ n, P4301936020464282472.a n = A146093 n

theorem P4301936020464282472.correct : P4301936020464282472.Spec := by
  intro n
  simp only [A146093]

end A146093

/-! ## A146093.P9836987941343711283

`(a(n-3)+a(n-2))%3` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A146093.P9836987941343711283
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (a (n - 3) + a (n - 2)) % 3

end

end A146093.P9836987941343711283

namespace A146093

/-- `(a(n-3)+a(n-2))%3` -/
def P9836987941343711283.Spec : Prop :=
  ∀ n, (P9836987941343711283.a n : ℤ) = A146093 n

end A146093

/-!
# A146094: Bell numbers (A000110) read mod 4.

The programs for A146094, the canonical program `A146094.P17441325442542413620` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146094 has offset 0).

The definition of A146094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146094.P17441325442542413620

`A000110(n)%4`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146094

/-- `A000110(n)%4` -/
def P17441325442542413620.Spec : Prop :=
  ∀ n, P17441325442542413620.a n = A146094 n

theorem P17441325442542413620.correct : P17441325442542413620.Spec := by
  intro n
  simp only [A146094]

end A146094

/-!
# A146095: Bell numbers (A000110) read mod 5.

The programs for A146095, the canonical program `A146095.P2983517602875735325` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146095 has offset 0).

The definition of A146095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146095.P2983517602875735325

`A000110(n)%5`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146095

/-- `A000110(n)%5` -/
def P2983517602875735325.Spec : Prop :=
  ∀ n, P2983517602875735325.a n = A146095 n

theorem P2983517602875735325.correct : P2983517602875735325.Spec := by
  intro n
  simp only [A146095]

end A146095

/-! ## A146095.P18017980214213889046

`(a(n-4)+a(n-5))%5` with `a(0)=1, a(1)=1, a(2)=2, a(3)=0, a(4)=0`
-/

namespace A146095.P18017980214213889046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 0, 0] fun n a =>
  (a (n - 4) + a (n - 5)) % 5

end

end A146095.P18017980214213889046

namespace A146095

/-- `(a(n-4)+a(n-5))%5` -/
def P18017980214213889046.Spec : Prop :=
  ∀ n, (P18017980214213889046.a n : ℤ) = A146095 n

end A146095

/-! ## A146095.P17717408910647697444

`A146100(n)%5`
-/

namespace A146095.P17717408910647697444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146100 n) 5

end

end A146095.P17717408910647697444

namespace A146095

/-- `A146100(n)%5` -/
def P17717408910647697444.Spec : Prop :=
  ∀ n, P17717408910647697444.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17717408910647697444.correct : P17717408910647697444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P17717408910647697444.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146100, A146100.P5563382916504406745.a]

end A146095

/-! ## A146095.P12194265377575810013

`A146105(n)%5`
-/

namespace A146095.P12194265377575810013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146105 n) 5

end

end A146095.P12194265377575810013

namespace A146095

/-- `A146105(n)%5` -/
def P12194265377575810013.Spec : Prop :=
  ∀ n, P12194265377575810013.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12194265377575810013.correct : P12194265377575810013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P12194265377575810013.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146105, A146105.P3535934600374162943.a]

end A146095

/-! ## A146095.P14813278242435474207

`A146110(n)%5`
-/

namespace A146095.P14813278242435474207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146110 n) 5

end

end A146095.P14813278242435474207

namespace A146095

/-- `A146110(n)%5` -/
def P14813278242435474207.Spec : Prop :=
  ∀ n, P14813278242435474207.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14813278242435474207.correct : P14813278242435474207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P14813278242435474207.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146110, A146110.P1710604547079191569.a]

end A146095

/-! ## A146095.P4402728784538704607

`A146115(n)%5`
-/

namespace A146095.P4402728784538704607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146115 n) 5

end

end A146095.P4402728784538704607

namespace A146095

/-- `A146115(n)%5` -/
def P4402728784538704607.Spec : Prop :=
  ∀ n, P4402728784538704607.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4402728784538704607.correct : P4402728784538704607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P4402728784538704607.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146115, A146115.P15356802500065920005.a]

end A146095

/-! ## A146095.P10373839239012449822

`A146120(n)%5`
-/

namespace A146095.P10373839239012449822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146120 n) 5

end

end A146095.P10373839239012449822

namespace A146095

/-- `A146120(n)%5` -/
def P10373839239012449822.Spec : Prop :=
  ∀ n, P10373839239012449822.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10373839239012449822.correct : P10373839239012449822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P10373839239012449822.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146120, A146120.P10910258608344790140.a]

end A146095

/-! ## A146095.P16678448914584429826

`A010874(A146105(n))`
-/

namespace A146095.P16678448914584429826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A146105 n).toNat

end

end A146095.P16678448914584429826

namespace A146095

/-- `A010874(A146105(n))` -/
def P16678448914584429826.Spec : Prop :=
  ∀ n, P16678448914584429826.a n = A146095 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16678448914584429826.correct : P16678448914584429826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146095] [A146095.P16678448914584429826.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A010874, A010874.P10724650744425709314.a, A146105, A146105.P3535934600374162943.a]

end A146095

/-! ## A146095.P4760656684221517941

`A188164(2*n)%5`
-/

namespace A146095.P4760656684221517941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188164 (2 * n)) 5

end

end A146095.P4760656684221517941

namespace A146095

/-- `A188164(2*n)%5` -/
def P4760656684221517941.Spec : Prop :=
  ∀ n, P4760656684221517941.a n = A146095 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4760656684221517941.correct : P4760656684221517941.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146095] [A146095.P4760656684221517941.a, A146095.P2983517602875735325.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A188164, A188164.P4210421331743734255.a]

end A146095

/-! ## A146095.P16576986946453870232

`A196834(n)%5`
-/

namespace A146095.P16576986946453870232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196834 n) 5

end

end A146095.P16576986946453870232

namespace A146095

/-- `A196834(n)%5` -/
def P16576986946453870232.Spec : Prop :=
  ∀ n, P16576986946453870232.a n = A146095 n

end A146095

/-!
# A146096: Bell numbers (A000110) read mod 6.

The programs for A146096, the canonical program `A146096.P7181895558878054752` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146096 has offset 0).

The definition of A146096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146096.P7181895558878054752

`A000110(n)%6`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146096

/-- `A000110(n)%6` -/
def P7181895558878054752.Spec : Prop :=
  ∀ n, P7181895558878054752.a n = A146096 n

theorem P7181895558878054752.correct : P7181895558878054752.Spec := by
  intro n
  simp only [A146096]

end A146096

/-!
# A146097: Bell numbers (A000110) read mod 7.

The programs for A146097, the canonical program `A146097.P1225102627233309140` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146097 has offset 0).

The definition of A146097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146097.P1225102627233309140

`A000110(n)%7`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146097

/-- `A000110(n)%7` -/
def P1225102627233309140.Spec : Prop :=
  ∀ n, P1225102627233309140.a n = A146097 n

theorem P1225102627233309140.correct : P1225102627233309140.Spec := by
  intro n
  simp only [A146097]

end A146097

/-! ## A146097.P2051029967455564648

`A146104(n)%7`
-/

namespace A146097.P2051029967455564648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146104 n) 7

end

end A146097.P2051029967455564648

namespace A146097

/-- `A146104(n)%7` -/
def P2051029967455564648.Spec : Prop :=
  ∀ n, P2051029967455564648.a n = A146097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2051029967455564648.correct : P2051029967455564648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146097] [A146097.P2051029967455564648.a, A146097.P1225102627233309140.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146104, A146104.P18133127197390847768.a]

end A146097

/-! ## A146097.P6402075067666567501

`A146111(n)%7`
-/

namespace A146097.P6402075067666567501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146111 n) 7

end

end A146097.P6402075067666567501

namespace A146097

/-- `A146111(n)%7` -/
def P6402075067666567501.Spec : Prop :=
  ∀ n, P6402075067666567501.a n = A146097 n

end A146097

/-! ## A146097.P10347768938462702517

`A146118(n)%7`
-/

namespace A146097.P10347768938462702517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A146118 n) 7

end

end A146097.P10347768938462702517

namespace A146097

/-- `A146118(n)%7` -/
def P10347768938462702517.Spec : Prop :=
  ∀ n, P10347768938462702517.a n = A146097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10347768938462702517.correct : P10347768938462702517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146097] [A146097.P10347768938462702517.a, A146097.P1225102627233309140.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A146118, A146118.P5572118832429537208.a]

end A146097

/-! ## A146097.P6962456775961911123

`A010876(A146104(n))`
-/

namespace A146097.P6962456775961911123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010876 (A146104 n).toNat

end

end A146097.P6962456775961911123

namespace A146097

/-- `A010876(A146104(n))` -/
def P6962456775961911123.Spec : Prop :=
  ∀ n, P6962456775961911123.a n = A146097 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6962456775961911123.correct : P6962456775961911123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A146097] [A146097.P6962456775961911123.a, A146097.P1225102627233309140.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A010876, A010876.P890353537978076798.a, A146104, A146104.P18133127197390847768.a]

end A146097

/-! ## A146097.P226627943544998731

`A070696(2*A146118(n))/2`
-/

namespace A146097.P226627943544998731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070696 (2 * A146118 n).toNat : ℚ) / 2

end

end A146097.P226627943544998731

namespace A146097

/-- `A070696(2*A146118(n))/2` -/
def P226627943544998731.Spec : Prop :=
  ∀ n, P226627943544998731.a n = (A146097 n : ℚ)

end A146097

/-! ## A146097.P16043891558321167740

`A327884(∑[n])%7`
-/

namespace A146097.P16043891558321167740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327884 (∑ j ∈ Finset.range (n + 1), f1 j)) 7

end

end A146097.P16043891558321167740

namespace A146097

/-- `A327884(∑[n])%7` -/
def P16043891558321167740.Spec : Prop :=
  ∀ n, P16043891558321167740.a n = A146097 n

end A146097

/-! ## A146097.P2800186213443892517

`Δ[A005001(n)]%7`
-/

namespace A146097.P2800186213443892517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 7

end

end A146097.P2800186213443892517

namespace A146097

/-- `Δ[A005001(n)]%7` -/
def P2800186213443892517.Spec : Prop :=
  ∀ n, P2800186213443892517.a n = A146097 n

end A146097

/-! ## A146097.P11774730136727735693

`A188164(2*n)%7`
-/

namespace A146097.P11774730136727735693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188164 (2 * n)) 7

end

end A146097.P11774730136727735693

namespace A146097

/-- `A188164(2*n)%7` -/
def P11774730136727735693.Spec : Prop :=
  ∀ n, P11774730136727735693.a n = A146097 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11774730136727735693.correct : P11774730136727735693.Spec := by
  sequence_tactic Tactics.window7_closers_references [A146097] [A146097.P11774730136727735693.a, A146097.P1225102627233309140.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A188164, A188164.P4210421331743734255.a]

end A146097

/-! ## A146097.P2954382603083204694

`A221159(n)%7`
-/

namespace A146097.P2954382603083204694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A221159 n) 7

end

end A146097.P2954382603083204694

namespace A146097

/-- `A221159(n)%7` -/
def P2954382603083204694.Spec : Prop :=
  ∀ n, P2954382603083204694.a n = A146097 n

end A146097

/-!
# A146098: Bell numbers (A000110) read mod 8.

The programs for A146098, the canonical program `A146098.P7765215083237128800` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146098 has offset 0).

The definition of A146098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146098.P7765215083237128800

`A000110(n)%8`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146098

/-- `A000110(n)%8` -/
def P7765215083237128800.Spec : Prop :=
  ∀ n, P7765215083237128800.a n = A146098 n

theorem P7765215083237128800.correct : P7765215083237128800.Spec := by
  intro n
  simp only [A146098]

end A146098

/-!
# A146099: Bell numbers (A000110) read mod 9.

The programs for A146099, the canonical program `A146099.P1961477518401864283` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A146099 has offset 0).

The definition of A146099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A146099.P1961477518401864283

`A000110(n)%9`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A146099

/-- `A000110(n)%9` -/
def P1961477518401864283.Spec : Prop :=
  ∀ n, P1961477518401864283.a n = A146099 n

theorem P1961477518401864283.correct : P1961477518401864283.Spec := by
  intro n
  simp only [A146099]

end A146099

