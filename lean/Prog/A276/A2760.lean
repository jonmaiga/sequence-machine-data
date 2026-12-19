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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A276000: Least k such that n! divides phi(k!) (k > 0).

The programs for A276000, the canonical program `A276000.P751044510267481257` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276000 has offset 1).

The definition of A276000 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276000.P10885051368883325629

`max(A275985(n+1), a(n-1))` with `a(0)=1`
-/

namespace A276000.P10885051368883325629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A275985 (n + 1)) (a (n - 1))

end

end A276000.P10885051368883325629

namespace A276000

/-- `max(A275985(n+1), a(n-1))` -/
def P10885051368883325629.Spec : Prop :=
  ∀ n, P10885051368883325629.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P751044510267481257

`A184985(1+n)+A175856(n+1)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A276000

/-- `A184985(1+n)+A175856(n+1)` -/
def P751044510267481257.Spec : Prop :=
  ∀ n, P751044510267481257.a n = A276000 (n + 1)

theorem P751044510267481257.correct : P751044510267481257.Spec := by
  intro n
  simp only [A276000, Nat.add_sub_cancel]

end A276000

/-! ## A276000.P6232084540381079147

`A001747(A000720(n+1)+1)-A000010(n+1)%2`
-/

namespace A276000.P6232084540381079147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (A000720 (n + 1) + 1).toNat - Int.tmod (A000010 (n + 1)) 2

end

end A276000.P6232084540381079147

namespace A276000

/-- `A001747(A000720(n+1)+1)-A000010(n+1)%2` -/
def P6232084540381079147.Spec : Prop :=
  ∀ n, P6232084540381079147.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P14881098885210565993

`A001747(A000720(n+1)+1)-A002322(n+1)%2`
-/

namespace A276000.P14881098885210565993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (A000720 (n + 1) + 1).toNat - Int.tmod (A002322 (n + 1)) 2

end

end A276000.P14881098885210565993

namespace A276000

/-- `A001747(A000720(n+1)+1)-A002322(n+1)%2` -/
def P14881098885210565993.Spec : Prop :=
  ∀ n, P14881098885210565993.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P6852331013337610997

`fp[fp[A275985(n+1)]]`
-/

namespace A276000.P6852331013337610997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275985 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A276000.P6852331013337610997

namespace A276000

/-- `fp[fp[A275985(n+1)]]` -/
def P6852331013337610997.Spec : Prop :=
  ∀ n, (P6852331013337610997.a n : ℤ) = A276000 (n + 1)

end A276000

/-! ## A276000.P12383176752045459827

`A275985(A136548(n+2))`
-/

namespace A276000.P12383176752045459827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275985 (A136548 (n + 2)).toNat

end

end A276000.P12383176752045459827

namespace A276000

/-- `A275985(A136548(n+2))` -/
def P12383176752045459827.Spec : Prop :=
  ∀ n, P12383176752045459827.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P6014110168003580437

`2*A136548(n+2)-A329678(2*n)`
-/

namespace A276000.P6014110168003580437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136548 (n + 2) - A329678 (2 * n)

end

end A276000.P6014110168003580437

namespace A276000

/-- `2*A136548(n+2)-A329678(2*n)` -/
def P6014110168003580437.Spec : Prop :=
  ∀ n, P6014110168003580437.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P12790250148460344820

`2*A136548(n+2)-A000007(A004526(n))`
-/

namespace A276000.P12790250148460344820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136548 (n + 2) - A000007 (A004526 n).toNat

end

end A276000.P12790250148460344820

namespace A276000

/-- `2*A136548(n+2)-A000007(A004526(n))` -/
def P12790250148460344820.Spec : Prop :=
  ∀ n, P12790250148460344820.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P6071015135551108393

`2*A006530((n+1)*a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A276000.P6071015135551108393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * A006530 ((n + 1 : ℤ) * a (n - 1)).toNat

end

end A276000.P6071015135551108393

namespace A276000

/-- `2*A006530((n+1)*a(n-1))` -/
def P6071015135551108393.Spec : Prop :=
  ∀ n, P6071015135551108393.a n = A276000 (n + 1)

end A276000

/-! ## A276000.P5866344096462246431

`A026491(A006530(lcm(n+1, a(n-1))))-2` with `a(0)=1`
-/

namespace A276000.P5866344096462246431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026491 (A006530 (Int.lcm (n + 1 : ℤ) (a (n - 1)))).toNat - 2

end

end A276000.P5866344096462246431

namespace A276000

/-- `A026491(A006530(lcm(n+1, a(n-1))))-2` -/
def P5866344096462246431.Spec : Prop :=
  ∀ n, P5866344096462246431.a n = A276000 (n + 1)

end A276000

/-!
# A276001: Numbers n for which A060502(n) <= 1; numbers with at most one distinct slope in their factorial representation.

The programs for A276001, the canonical program `A276001.P13429958229266341358` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276001 has offset 0).

The definition of A276001 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 249 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276001.P10091351570292593463

`lt[A060502(n), 2]`
-/

namespace A276001.P10091351570292593463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A276001.P10091351570292593463

namespace A276001

/-- `lt[A060502(n), 2]` -/
def P10091351570292593463.Spec : Prop :=
  ∀ n, (P10091351570292593463.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P13429958229266341358

`eq[A060130(n), A275811(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276001

/-- `eq[A060130(n), A275811(n)]` -/
def P13429958229266341358.Spec : Prop :=
  ∀ n, (P13429958229266341358.a n : ℤ) = A276001 n

theorem P13429958229266341358.correct : P13429958229266341358.Spec := by
  intro n
  simp only [A276001]

end A276001

/-! ## A276001.P2217858401217302997

`eq[A060502(n)², A060128(n)]`
-/

namespace A276001.P2217858401217302997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P2217858401217302997

namespace A276001

/-- `eq[A060502(n)², A060128(n)]` -/
def P2217858401217302997.Spec : Prop :=
  ∀ n, (P2217858401217302997.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P16653030312007621354

`eq[A060130(n)*A060502(n), A060130(n)]`
-/

namespace A276001.P16653030312007621354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n * A060502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P16653030312007621354

namespace A276001

/-- `eq[A060130(n)*A060502(n), A060130(n)]` -/
def P16653030312007621354.Spec : Prop :=
  ∀ n, (P16653030312007621354.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P15819576315484418923

`eq[A060502(n)*A275806(n), A275806(n)]`
-/

namespace A276001.P15819576315484418923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n * A275806 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P15819576315484418923

namespace A276001

/-- `eq[A060502(n)*A275806(n), A275806(n)]` -/
def P15819576315484418923.Spec : Prop :=
  ∀ n, (P15819576315484418923.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P12286468557696272218

`eq[A060502(n)*A276010(n), A276010(n)]`
-/

namespace A276001.P12286468557696272218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n * A276010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P12286468557696272218

namespace A276001

/-- `eq[A060502(n)*A276010(n), A276010(n)]` -/
def P12286468557696272218.Spec : Prop :=
  ∀ n, (P12286468557696272218.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P5579770480026879155

`eq[A057427(n), A060502(n)]`
-/

namespace A276001.P5579770480026879155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P5579770480026879155

namespace A276001

/-- `eq[A057427(n), A060502(n)]` -/
def P5579770480026879155.Spec : Prop :=
  ∀ n, (P5579770480026879155.a n : ℤ) = A276001 n

end A276001

/-! ## A276001.P6836456087649751380

`eq[A060502(n)*A225901(n), A225901(n)]`
-/

namespace A276001.P6836456087649751380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n * A225901 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276001.P6836456087649751380

namespace A276001

/-- `eq[A060502(n)*A225901(n), A225901(n)]` -/
def P6836456087649751380.Spec : Prop :=
  ∀ n, (P6836456087649751380.a n : ℤ) = A276001 n

end A276001

/-!
# A276002: Numbers n for which A060502(n) = 2; numbers with exactly two occupied slopes in their factorial representation.

The programs for A276002, the canonical program `A276002.P11711029540605992249` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276002 has offset 1).

The definition of A276002 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4293 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276002.P11711029540605992249

`eq[2, A060502(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276002

/-- `eq[2, A060502(n)]` -/
def P11711029540605992249.Spec : Prop :=
  ∀ n, (P11711029540605992249.a n : ℤ) = A276002 (n + 1)

theorem P11711029540605992249.correct : P11711029540605992249.Spec := by
  intro n
  simp only [A276002, Nat.add_sub_cancel]

end A276002

/-! ## A276002.P16789153911335031324

`eq[2, A000120(A276010(n))]`
-/

namespace A276002.P16789153911335031324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A276010 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P16789153911335031324

namespace A276002

/-- `eq[2, A000120(A276010(n))]` -/
def P16789153911335031324.Spec : Prop :=
  ∀ n, (P16789153911335031324.a n : ℤ) = A276002 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16789153911335031324.correct : P16789153911335031324.Spec := by
  sequence_tactic Tactics.offset_window_closers [A276002] [A276002.P16789153911335031324.f1, A276002.P16789153911335031324.f2, A276002.P16789153911335031324.a, A276002.P11711029540605992249.f1, A276002.P11711029540605992249.f2, A276002.P11711029540605992249.a] []

end A276002

/-! ## A276002.P10284987181942349621

`eq[A060500(n)+2, A060129(n)]`
-/

namespace A276002.P10284987181942349621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276002.P10284987181942349621

namespace A276002

/-- `eq[A060500(n)+2, A060129(n)]` -/
def P10284987181942349621.Spec : Prop :=
  ∀ n, (P10284987181942349621.a n : ℤ) = A276002 (n + 1)

end A276002

/-! ## A276002.P18066374299209188524

`eq[2, A276004(n)+A060128(n)]`
-/

namespace A276002.P18066374299209188524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 n + A060128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P18066374299209188524

namespace A276002

/-- `eq[2, A276004(n)+A060128(n)]` -/
def P18066374299209188524.Spec : Prop :=
  ∀ n, (P18066374299209188524.a n : ℤ) = A276002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18066374299209188524.correct : P18066374299209188524.Spec := by
  intro n
  simp only [A276002, Nat.add_sub_cancel, A276002.P18066374299209188524.f1, A276002.P18066374299209188524.f2, A276002.P18066374299209188524.a, A276002.P11711029540605992249.f1, A276002.P11711029540605992249.f2, A276002.P11711029540605992249.a, A060128, A060128.P8126266743795021499.a, A060502, A060502.P1112733647808556019.a, A276004, A276004.P9871111909170337496.a, A000120, A000120.P2816527436160941581.a, A060129, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A084558, A084558.P8374569854218058976.a, A087207, A087207.P11502774318173954539.a, A257687, A257687.P7012285749589745258.a, A275734, A275734.P4231877627435016018.a, A275851, A275851.P14930903077410984904.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A225901, A225901.P12643003353699511436.a, A231720, A231720.P17111948023975065534.a, A275735, A275735.P13123651452498445677.a, A275849, A275849.P4895897018110962975.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276002

/-! ## A276002.P3413364707546224937

`eq[2, A060500(A060125(n))]`
-/

namespace A276002.P3413364707546224937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A060125 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P3413364707546224937

namespace A276002

/-- `eq[2, A060500(A060125(n))]` -/
def P3413364707546224937.Spec : Prop :=
  ∀ n, (P3413364707546224937.a n : ℤ) = A276002 (n + 1)

end A276002

/-! ## A276002.P7795476838150094238

`eq[2, A001221(A275734(n))]`
-/

namespace A276002.P7795476838150094238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A275734 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P7795476838150094238

namespace A276002

/-- `eq[2, A001221(A275734(n))]` -/
def P7795476838150094238.Spec : Prop :=
  ∀ n, (P7795476838150094238.a n : ℤ) = A276002 (n + 1)

end A276002

/-! ## A276002.P11906851620511377206

`eq[2, A001221(A278234(n))]`
-/

namespace A276002.P11906851620511377206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A278234 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P11906851620511377206

namespace A276002

/-- `eq[2, A001221(A278234(n))]` -/
def P11906851620511377206.Spec : Prop :=
  ∀ n, (P11906851620511377206.a n : ℤ) = A276002 (n + 1)

end A276002

/-! ## A276002.P9803631612050058805

`eq[2, A275806(A225901(n))]`
-/

namespace A276002.P9803631612050058805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276002.P9803631612050058805

namespace A276002

/-- `eq[2, A275806(A225901(n))]` -/
def P9803631612050058805.Spec : Prop :=
  ∀ n, (P9803631612050058805.a n : ℤ) = A276002 (n + 1)

end A276002

/-!
# A276003: Numbers n for which A060502(n) = 3; numbers with exactly three occupied slopes in their factorial representation.

The programs for A276003, the canonical program `A276003.P13415081942420822273` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276003 has offset 1).

The definition of A276003 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276003.P13415081942420822273

`eq[3, A060502(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276003

/-- `eq[3, A060502(n)]` -/
def P13415081942420822273.Spec : Prop :=
  ∀ n, (P13415081942420822273.a n : ℤ) = A276003 (n + 1)

theorem P13415081942420822273.correct : P13415081942420822273.Spec := by
  intro n
  simp only [A276003, Nat.add_sub_cancel]

end A276003

/-! ## A276003.P675317084382494729

`eq[3, A000120(A276010(n))]`
-/

namespace A276003.P675317084382494729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A276010 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P675317084382494729

namespace A276003

/-- `eq[3, A000120(A276010(n))]` -/
def P675317084382494729.Spec : Prop :=
  ∀ n, (P675317084382494729.a n : ℤ) = A276003 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P675317084382494729.correct : P675317084382494729.Spec := by
  sequence_tactic Tactics.offset_window_closers [A276003] [A276003.P675317084382494729.f1, A276003.P675317084382494729.f2, A276003.P675317084382494729.a, A276003.P13415081942420822273.f1, A276003.P13415081942420822273.f2, A276003.P13415081942420822273.a] []

end A276003

/-! ## A276003.P17824694203641709887

`eq[A060500(n)+3, A060129(n)]`
-/

namespace A276003.P17824694203641709887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276003.P17824694203641709887

namespace A276003

/-- `eq[A060500(n)+3, A060129(n)]` -/
def P17824694203641709887.Spec : Prop :=
  ∀ n, (P17824694203641709887.a n : ℤ) = A276003 (n + 1)

end A276003

/-! ## A276003.P4301868863454537499

`eq[3, A276004(n)+A060128(n)]`
-/

namespace A276003.P4301868863454537499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 n + A060128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P4301868863454537499

namespace A276003

/-- `eq[3, A276004(n)+A060128(n)]` -/
def P4301868863454537499.Spec : Prop :=
  ∀ n, (P4301868863454537499.a n : ℤ) = A276003 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4301868863454537499.correct : P4301868863454537499.Spec := by
  intro n
  simp only [A276003, Nat.add_sub_cancel, A276003.P4301868863454537499.f1, A276003.P4301868863454537499.f2, A276003.P4301868863454537499.a, A276003.P13415081942420822273.f1, A276003.P13415081942420822273.f2, A276003.P13415081942420822273.a, A060128, A060128.P8126266743795021499.a, A060502, A060502.P1112733647808556019.a, A276004, A276004.P9871111909170337496.a, A000120, A000120.P2816527436160941581.a, A060129, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A084558, A084558.P8374569854218058976.a, A087207, A087207.P11502774318173954539.a, A257687, A257687.P7012285749589745258.a, A275734, A275734.P4231877627435016018.a, A275851, A275851.P14930903077410984904.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A225901, A225901.P12643003353699511436.a, A231720, A231720.P17111948023975065534.a, A275735, A275735.P13123651452498445677.a, A275849, A275849.P4895897018110962975.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276003

/-! ## A276003.P15705959517080773436

`eq[3, A060500(A060125(n))]`
-/

namespace A276003.P15705959517080773436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A060125 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P15705959517080773436

namespace A276003

/-- `eq[3, A060500(A060125(n))]` -/
def P15705959517080773436.Spec : Prop :=
  ∀ n, (P15705959517080773436.a n : ℤ) = A276003 (n + 1)

end A276003

/-! ## A276003.P1113400048318922115

`eq[1, A320005(A278234(n))]`
-/

namespace A276003.P1113400048318922115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320005 (A278234 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P1113400048318922115

namespace A276003

/-- `eq[1, A320005(A278234(n))]` -/
def P1113400048318922115.Spec : Prop :=
  ∀ n, (P1113400048318922115.a n : ℤ) = A276003 (n + 1)

end A276003

/-! ## A276003.P6768993407228679090

`eq[3, A001221(A275734(n))]`
-/

namespace A276003.P6768993407228679090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A275734 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P6768993407228679090

namespace A276003

/-- `eq[3, A001221(A275734(n))]` -/
def P6768993407228679090.Spec : Prop :=
  ∀ n, (P6768993407228679090.a n : ℤ) = A276003 (n + 1)

end A276003

/-! ## A276003.P3081369114795162009

`eq[3, A275806(A225901(n))]`
-/

namespace A276003.P3081369114795162009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276003.P3081369114795162009

namespace A276003

/-- `eq[3, A275806(A225901(n))]` -/
def P3081369114795162009.Spec : Prop :=
  ∀ n, (P3081369114795162009.a n : ℤ) = A276003 (n + 1)

end A276003

/-!
# A276004: a(n) is the number of nonzero digits in the factorial-base representation of n that are matched by more significant digits from left; a(n) = A060502(n) - A060128(n).

The programs for A276004, the canonical program `A276004.P9871111909170337496` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276004 has offset 0).

The definition of A276004 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060128, A060502, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276004.P9871111909170337496

`A060502(n)-A060128(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276004

/-- `A060502(n)-A060128(n)` -/
def P9871111909170337496.Spec : Prop :=
  ∀ n, P9871111909170337496.a n = A276004 n

theorem P9871111909170337496.correct : P9871111909170337496.Spec := by
  intro n
  simp only [A276004]

end A276004

/-! ## A276004.P7385760213890125061

`A060130(n)-A060500(n)`
-/

namespace A276004.P7385760213890125061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A060500 n

end

end A276004.P7385760213890125061

namespace A276004

/-- `A060130(n)-A060500(n)` -/
def P7385760213890125061.Spec : Prop :=
  ∀ n, P7385760213890125061.a n = A276004 n

end A276004

/-! ## A276004.P12935307741073635478

`A060500(A060125(n))-A060128(n)`
-/

namespace A276004.P12935307741073635478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 (A060125 n).toNat - A060128 n

end

end A276004.P12935307741073635478

namespace A276004

/-- `A060500(A060125(n))-A060128(n)` -/
def P12935307741073635478.Spec : Prop :=
  ∀ n, P12935307741073635478.a n = A276004 n

end A276004

/-! ## A276004.P12611499286797085843

`A060130(n)-A060502(A060125(n))`
-/

namespace A276004.P12611499286797085843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A060502 (A060125 n).toNat

end

end A276004.P12611499286797085843

namespace A276004

/-- `A060130(n)-A060502(A060125(n))` -/
def P12611499286797085843.Spec : Prop :=
  ∀ n, P12611499286797085843.a n = A276004 n

end A276004

/-! ## A276004.P2649302667227492315

`A060129(n)-(A060500(n)+A060128(n))`
-/

namespace A276004.P2649302667227492315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060129 n - (A060500 n + A060128 n)

end

end A276004.P2649302667227492315

namespace A276004

/-- `A060129(n)-(A060500(n)+A060128(n))` -/
def P2649302667227492315.Spec : Prop :=
  ∀ n, P2649302667227492315.a n = A276004 n

end A276004

/-! ## A276004.P17527338157160937929

`A060130(n)+A060502(n)-A060129(n)`
-/

namespace A276004.P17527338157160937929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n + (A060502 n - A060129 n)

end

end A276004.P17527338157160937929

namespace A276004

/-- `A060130(n)+A060502(n)-A060129(n)` -/
def P17527338157160937929.Spec : Prop :=
  ∀ n, P17527338157160937929.a n = A276004 n

/-- Found by the tactic `unfold_references`. -/
theorem P17527338157160937929.correct : P17527338157160937929.Spec := by
  intro n
  simp only [A276004, Nat.add_sub_cancel, A276004.P17527338157160937929.a, A276004.P9871111909170337496.a, A060128, A060128.P8126266743795021499.a, A060129, A060129.P1451503764109404867.a, A060130, A060130.P13983426075283678403.a, A060502, A060502.P1112733647808556019.a, A000120, A000120.P2816527436160941581.a, A084558, A084558.P8374569854218058976.a, A257687, A257687.P7012285749589745258.a, A275851, A275851.P14930903077410984904.a, A276010, A276010.P12256910944463858958.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A231720, A231720.P17111948023975065534.a, A275734, A275734.P4231877627435016018.a, A275849, A275849.P4895897018110962975.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A048765, A048765.P11533445910234315117.f1, A048765.P11533445910234315117.a, A055396, A055396.P17826085050628259744.a, A073575, A073575.P7103665367580094078.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A225901, A225901.P12643003353699511436.a, A275735, A275735.P13123651452498445677.a, A275850, A275850.P3951182528396381145.a, A316341, A316341.P8015023514485529273.f1, A316341.P8015023514485529273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276004

/-! ## A276004.P2288447994293568133

`A060502(n)-A056170(A275725(n))`
-/

namespace A276004.P2288447994293568133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A056170 (A275725 n).toNat

end

end A276004.P2288447994293568133

namespace A276004

/-- `A060502(n)-A056170(A275725(n))` -/
def P2288447994293568133.Spec : Prop :=
  ∀ n, P2288447994293568133.a n = A276004 n

end A276004

/-!
# A276005: Numbers with hit-free factorial base representations; positions of zeros in A276004 & A276007.

The programs for A276005, the canonical program `A276005.P867910934760415365` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276005 has offset 0).

The definition of A276005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276005.P867910934760415365

`eq[0, A276004(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276005

/-- `eq[0, A276004(n)]` -/
def P867910934760415365.Spec : Prop :=
  ∀ n, (P867910934760415365.a n : ℤ) = A276005 n

theorem P867910934760415365.correct : P867910934760415365.Spec := by
  intro n
  simp only [A276005]

end A276005

/-! ## A276005.P7874965126242599477

`eq[0, A276007(n)]`
-/

namespace A276005.P7874965126242599477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276005.P7874965126242599477

namespace A276005

/-- `eq[0, A276007(n)]` -/
def P7874965126242599477.Spec : Prop :=
  ∀ n, (P7874965126242599477.a n : ℤ) = A276005 n

end A276005

/-! ## A276005.P6705792723731051992

`eq[A060128(n), A060502(n)]`
-/

namespace A276005.P6705792723731051992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276005.P6705792723731051992

namespace A276005

/-- `eq[A060128(n), A060502(n)]` -/
def P6705792723731051992.Spec : Prop :=
  ∀ n, (P6705792723731051992.a n : ℤ) = A276005 n

end A276005

/-! ## A276005.P2607552557703045650

`eq[A060130(n), A060500(n)]`
-/

namespace A276005.P2607552557703045650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276005.P2607552557703045650

namespace A276005

/-- `eq[A060130(n), A060500(n)]` -/
def P2607552557703045650.Spec : Prop :=
  ∀ n, (P2607552557703045650.a n : ℤ) = A276005 n

end A276005

/-! ## A276005.P8606014432604422081

`comp[A276006(n+1)]`
-/

namespace A276005.P8606014432604422081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276006 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276005.P8606014432604422081

namespace A276005

/-- `comp[A276006(n+1)]` -/
def P8606014432604422081.Spec : Prop :=
  ∀ n, (P8606014432604422081.a n : ℤ) = A276005 n

end A276005

/-! ## A276005.P11481823272349912117

`lt[A275964(A275957(n)), 1]`
-/

namespace A276005.P11481823272349912117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275964 (A275957 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A276005.P11481823272349912117

namespace A276005

/-- `lt[A275964(A275957(n)), 1]` -/
def P11481823272349912117.Spec : Prop :=
  ∀ n, (P11481823272349912117.a n : ℤ) = A276005 n

end A276005

/-!
# A276006: Numbers with at least one hit in their factorial base representations (see comments for the definition); positions of nonzeros in A276004 & A276007.

The programs for A276006, the canonical program `A276006.P1875851029475819178` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276006 has offset 1).

The definition of A276006 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276006.P16180194725982157854

`comp[A276005(n)]`
-/

namespace A276006.P16180194725982157854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276005 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A276006.P16180194725982157854

namespace A276006

/-- `comp[A276005(n)]` -/
def P16180194725982157854.Spec : Prop :=
  ∀ n, (P16180194725982157854.a n : ℤ) = A276006 (n + 1)

end A276006

/-! ## A276006.P1875851029475819178

`lt[0, A276004(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276006

/-- `lt[0, A276004(n)]` -/
def P1875851029475819178.Spec : Prop :=
  ∀ n, (P1875851029475819178.a n : ℤ) = A276006 (n + 1)

theorem P1875851029475819178.correct : P1875851029475819178.Spec := by
  intro n
  simp only [A276006, Nat.add_sub_cancel]

end A276006

/-! ## A276006.P7438481112338810242

`lt[0, A276007(n)]`
-/

namespace A276006.P7438481112338810242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A276006.P7438481112338810242

namespace A276006

/-- `lt[0, A276007(n)]` -/
def P7438481112338810242.Spec : Prop :=
  ∀ n, (P7438481112338810242.a n : ℤ) = A276006 (n + 1)

end A276006

/-! ## A276006.P12529835136014223972

`eq[1, A000194(a(A276004(n)))]` with `a(0)=3`
-/

namespace A276006.P12529835136014223972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000194 (f2 (A276004 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276006.P12529835136014223972

namespace A276006

/-- `eq[1, A000194(a(A276004(n)))]` -/
def P12529835136014223972.Spec : Prop :=
  ∀ n, (P12529835136014223972.a n : ℤ) = A276006 (n + 1)

end A276006

/-! ## A276006.P8704819830998447284

`eq[1, A033676(a(A276007(n))+1)]` with `a(0)=3`
-/

namespace A276006.P8704819830998447284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A033676 (f2 (A276007 n).toNat + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276006.P8704819830998447284

namespace A276006

/-- `eq[1, A033676(a(A276007(n))+1)]` -/
def P8704819830998447284.Spec : Prop :=
  ∀ n, (P8704819830998447284.a n : ℤ) = A276006 (n + 1)

end A276006

/-! ## A276006.P15882268387307567331

`eq[1, A342007(a(A276007(n))+1)]` with `a(0)=3`
-/

namespace A276006.P15882268387307567331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A342007 (f2 (A276007 n).toNat + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276006.P15882268387307567331

namespace A276006

/-- `eq[1, A342007(a(A276007(n))+1)]` -/
def P15882268387307567331.Spec : Prop :=
  ∀ n, (P15882268387307567331.a n : ℤ) = A276006 (n + 1)

end A276006

/-! ## A276006.P224509672917305771

`lt[0, A275964(A275957(n))]`
-/

namespace A276006.P224509672917305771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275964 (A275957 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A276006.P224509672917305771

namespace A276006

/-- `lt[0, A275964(A275957(n))]` -/
def P224509672917305771.Spec : Prop :=
  ∀ n, (P224509672917305771.a n : ℤ) = A276006 (n + 1)

end A276006

/-!
# A276007: a(n) = number of nonzero digits in factorial base representation of n that hit less significant nonzero digits to the right. See comments for exact definition.

The programs for A276007, there is no canonical definition to state claims against.
-/

/-! ## A276007.P8515602318719016619

`A323514(A323523(n))+A276004(n)`
-/

namespace A276007.P8515602318719016619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323514 (A323523 n).toNat + A276004 n

end

end A276007.P8515602318719016619

/-! ## A276007.P7712072125169960255

`A060130(n)+A323514(A323523(n))-A060500(n)`
-/

namespace A276007.P7712072125169960255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n + (A323514 (A323523 n).toNat - A060500 n)

end

end A276007.P7712072125169960255

/-! ## A276007.P9915417390127449866

`A060502(n)+A323514(A323523(n))-A060128(n)`
-/

namespace A276007.P9915417390127449866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n + (A323514 (A323523 n).toNat - A060128 n)

end

end A276007.P9915417390127449866

/-! ## A276007.P4318149107994842557

`A276004(n)*A318498(A153515(n+1))`
-/

namespace A276007.P4318149107994842557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 n * A318498 (A153515 (n + 1)).toNat

end

end A276007.P4318149107994842557

/-! ## A276007.P17109638517528511665

`(A060130(n)-A060500(n))*A318498(A153515(n+1))`
-/

namespace A276007.P17109638517528511665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A060130 n - A060500 n) * A318498 (A153515 (n + 1)).toNat

end

end A276007.P17109638517528511665

/-!
# A276008: Substitute ones for all nonzero digits in factorial base representation of n: a(n) = A059590(A275727(n)).

The programs for A276008, there is no canonical definition to state claims against.
-/

/-! ## A276008.P12117503499790347602

`A059590(A275727(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276008.P12117503499790347602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (A275727 n).toNat

end

end A276008.P12117503499790347602

/-! ## A276008.P8229698506217301260

`n-A276009(n)`
-/

namespace A276008.P8229698506217301260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A276009 n

end

end A276008.P8229698506217301260

/-! ## A276008.P10597963797667320098

`A266123(A225901(n)+n)`
-/

namespace A276008.P10597963797667320098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266123 (A225901 n + (n : ℤ)).toNat

end

end A276008.P10597963797667320098

/-! ## A276008.P14770551565684007768

`A266193(A225901(n)+n)`
-/

namespace A276008.P14770551565684007768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266193 (A225901 n + (n : ℤ)).toNat

end

end A276008.P14770551565684007768

/-! ## A276008.P12856980594432365076

`A225901(A276009(A225901(n))+n)`
-/

namespace A276008.P12856980594432365076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A276009 (A225901 n).toNat + (n : ℤ)).toNat

end

end A276008.P12856980594432365076

/-! ## A276008.P9480192239963410543

`n-A257684(A153880(n))`
-/

namespace A276008.P9480192239963410543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A257684 (A153880 n).toNat

end

end A276008.P9480192239963410543

/-! ## A276008.P17692239930729084388

`A276075(A275733(n))`
-/

namespace A276008.P17692239930729084388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276075 (A275733 n).toNat

end

end A276008.P17692239930729084388

/-! ## A276008.P1044529787141691430

`A343042(∑[n+1]+1)`
-/

namespace A276008.P1044529787141691430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343042 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A276008.P1044529787141691430

/-!
# A276009: Decrement each nonzero digit by one in factorial base representation of n: a(n) = n - A276008(n).

The programs for A276009, there is no canonical definition to state claims against.
-/

/-! ## A276009.P5856038917368808478

`n-A276008(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276009.P5856038917368808478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A276008 n

end

end A276009.P5856038917368808478

/-! ## A276009.P13529032098384675527

`A153880(A257684(n))`
-/

namespace A276009.P13529032098384675527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 (A257684 n).toNat

end

end A276009.P13529032098384675527

/-! ## A276009.P4450070846694491850

`n-A059590(A275727(n))`
-/

namespace A276009.P4450070846694491850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A059590 (A275727 n).toNat

end

end A276009.P4450070846694491850

/-! ## A276009.P7019754271561397813

`n-A266123(A225901(n)+n)`
-/

namespace A276009.P7019754271561397813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A266123 (A225901 n + (n : ℤ)).toNat

end

end A276009.P7019754271561397813

/-! ## A276009.P6020123053453201852

`n-A266193(A225901(n)+n)`
-/

namespace A276009.P6020123053453201852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A266193 (A225901 n + (n : ℤ)).toNat

end

end A276009.P6020123053453201852

/-! ## A276009.P12159945921602876856

`A257684(A153880(n))`
-/

namespace A276009.P12159945921602876856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257684 (A153880 n).toNat

end

end A276009.P12159945921602876856

/-! ## A276009.P4647626650248551200

`A276952(A225901(n)+n)-A225901(n)`
-/

namespace A276009.P4647626650248551200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276952 (A225901 n + (n : ℤ)).toNat - A225901 n

end

end A276009.P4647626650248551200

/-! ## A276009.P5360344628380318566

`n-A276075(A275733(n))`
-/

namespace A276009.P5360344628380318566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A276075 (A275733 n).toNat

end

end A276009.P5360344628380318566

/-!
# A276010: a(0) = 0, for n >= 1, a(n) = A275736(n) OR a(A257684(n)), where OR is given by A003986.

The programs for A276010, the canonical program `A276010.P12256910944463858958` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276010 has offset 0).

The definition of A276010 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275734, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276010.P12256910944463858958

`A087207(A275734(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276010

/-- `A087207(A275734(n))` -/
def P12256910944463858958.Spec : Prop :=
  ∀ n, P12256910944463858958.a n = A276010 n

theorem P12256910944463858958.correct : P12256910944463858958.Spec := by
  intro n
  simp only [A276010]

end A276010

/-! ## A276010.P16341676662107132489

`∑{p}[A275734(n), A048675(#)]`
-/

namespace A276010.P16341676662107132489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A048675 p

end

end A276010.P16341676662107132489

namespace A276010

/-- `∑{p}[A275734(n), A048675(#)]` -/
def P16341676662107132489.Spec : Prop :=
  ∀ n, P16341676662107132489.a n = A276010 n

end A276010

/-! ## A276010.P175414080324071526

`∑{p}[A275734(n), A248663(#)]`
-/

namespace A276010.P175414080324071526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A248663 p

end

end A276010.P175414080324071526

namespace A276010

/-- `∑{p}[A275734(n), A248663(#)]` -/
def P175414080324071526.Spec : Prop :=
  ∀ n, P175414080324071526.a n = A276010 n

end A276010

/-! ## A276010.P15747767322314786502

`or(a(A257684(n)), A275736(n))` with `a(0)=0`
-/

namespace A276010.P15747767322314786502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor (a (A257684 n).toNat) (A275736 n)

end

end A276010.P15747767322314786502

namespace A276010

/-- `or(a(A257684(n)), A275736(n))` -/
def P15747767322314786502.Spec : Prop :=
  ∀ n, P15747767322314786502.a n = A276010 n

end A276010

/-! ## A276010.P5503687373157740961

`or(a(A257684(n)), A275808(n))` with `a(0)=0`
-/

namespace A276010.P5503687373157740961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor (a (A257684 n).toNat) (A275808 n)

end

end A276010.P5503687373157740961

namespace A276010

/-- `or(a(A257684(n)), A275808(n))` -/
def P5503687373157740961.Spec : Prop :=
  ∀ n, P5503687373157740961.a n = A276010 n

end A276010

/-! ## A276010.P11718100675366077756

`A048675(∏{p}[A275734(n), #])`
-/

namespace A276010.P11718100675366077756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A276010.P11718100675366077756

namespace A276010

/-- `A048675(∏{p}[A275734(n), #])` -/
def P11718100675366077756.Spec : Prop :=
  ∀ n, P11718100675366077756.a n = A276010 n

end A276010

/-! ## A276010.P14697692486902960303

`A248663(∏{p}[A275734(n), #])`
-/

namespace A276010.P14697692486902960303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248663 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A276010.P14697692486902960303

namespace A276010

/-- `A248663(∏{p}[A275734(n), #])` -/
def P14697692486902960303.Spec : Prop :=
  ∀ n, P14697692486902960303.a n = A276010 n

end A276010

/-!
# A276011: Permutation of nonnegative integers: a(n) = A273662(A225901(A273670(n))).

The programs for A276011, the canonical program `A276011.P8737927388129471222` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276011 has offset 0).

The definition of A276011 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A225901, A273662, A273670, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276011.P8737927388129471222

`A273662(A225901(A273670(n)))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A276011

/-- `A273662(A225901(A273670(n)))` -/
def P8737927388129471222.Spec : Prop :=
  ∀ n, P8737927388129471222.a n = A276011 n

theorem P8737927388129471222.correct : P8737927388129471222.Spec := by
  intro n
  simp only [A276011]

end A276011

/-! ## A276011.P13268096195262614075

`fo[A276012(n)]`
-/

namespace A276011.P13268096195262614075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276012 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A276011.P13268096195262614075

namespace A276011

/-- `fo[A276012(n)]` -/
def P13268096195262614075.Spec : Prop :=
  ∀ n, (P13268096195262614075.a n : ℤ) = A276011 n

end A276011

/-! ## A276011.P9214874732886068134

`A257682(A225901(A273670(n))-1)`
-/

namespace A276011.P9214874732886068134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257682 (A225901 (A273670 n).toNat - 1).toNat

end

end A276011.P9214874732886068134

namespace A276011

/-- `A257682(A225901(A273670(n))-1)` -/
def P9214874732886068134.Spec : Prop :=
  ∀ n, P9214874732886068134.a n = A276011 n

end A276011

/-! ## A276011.P3602738710297298721

`A225901(A275837(A275842(n)))`
-/

namespace A276011.P3602738710297298721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A275837 (A275842 n).toNat).toNat

end

end A276011.P3602738710297298721

namespace A276011

/-- `A225901(A275837(A275842(n)))` -/
def P3602738710297298721.Spec : Prop :=
  ∀ n, P3602738710297298721.a n = A276011 n

end A276011

/-! ## A276011.P18387315256215198801

`A273667(A275842(n))`
-/

namespace A276011.P18387315256215198801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273667 (A275842 n).toNat

end

end A276011.P18387315256215198801

namespace A276011

/-- `A273667(A275842(n))` -/
def P18387315256215198801.Spec : Prop :=
  ∀ n, P18387315256215198801.a n = A276011 n

end A276011

/-!
# A276012: Permutation of nonnegative integers: a(n) = A273663(A225901(A256450(n))).

The programs for A276012, the canonical program `A276012.P12187291090506064052` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276012 has offset 0).

The definition of A276012 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A225901, A256450, A273663, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276012.P12187291090506064052

`A273663(A225901(A256450(n)))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276012

/-- `A273663(A225901(A256450(n)))` -/
def P12187291090506064052.Spec : Prop :=
  ∀ n, P12187291090506064052.a n = A276012 n

theorem P12187291090506064052.correct : P12187291090506064052.Spec := by
  intro n
  simp only [A276012]

end A276012

/-! ## A276012.P15563100998100935317

`fo[A276011(n)]`
-/

namespace A276012.P15563100998100935317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A276012.P15563100998100935317

namespace A276012

/-- `fo[A276011(n)]` -/
def P15563100998100935317.Spec : Prop :=
  ∀ n, (P15563100998100935317.a n : ℤ) = A276012 n

end A276012

/-! ## A276012.P18426165159413960155

`A276952(A225901(A256450(n))-1)`
-/

namespace A276012.P18426165159413960155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276952 (A225901 (A256450 n).toNat - 1).toNat

end

end A276012.P18426165159413960155

namespace A276012

/-- `A276952(A225901(A256450(n))-1)` -/
def P18426165159413960155.Spec : Prop :=
  ∀ n, P18426165159413960155.a n = A276012 n

end A276012

/-! ## A276012.P5865363406207731738

`A275841(A273668(n))`
-/

namespace A276012.P5865363406207731738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275841 (A273668 n).toNat

end

end A276012.P5865363406207731738

namespace A276012

/-- `A275841(A273668(n))` -/
def P5865363406207731738.Spec : Prop :=
  ∀ n, P5865363406207731738.a n = A276012 n

end A276012

/-!
# A276013: Diagonal of (1 - 9 x y) / ((1 - 3 y - 2 x + 3 y^2 + 8 x^2 y) * (1 - u - z) * (1 - v - w)).

The programs for A276013, there is no canonical definition to state claims against.
-/

/-! ## A276013.P7261905465701597513

`A145853(A171476(n))*A207646(n)`
-/

namespace A276013.P7261905465701597513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145853 (A171476 n).toNat * A207646 n

end

end A276013.P7261905465701597513

/-!
# A276014: Diagonal of (1 - 9 x y) / ((1 - 3 y - 2 x + 3 y^2 + 9 x^2 y) * (1 - u - v - z - w)).

The programs for A276014, there is no canonical definition to state claims against.
-/

/-! ## A276014.P315062284299772821

`A004987(n)*A008977(n)`
-/

namespace A276014.P315062284299772821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004987 n * A008977 n

end

end A276014.P315062284299772821

/-! ## A276014.P710229322629406647

`A001448(n)*A002894(n)*A004987(n)`
-/

namespace A276014.P710229322629406647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001448 n * A002894 n * A004987 n

end

end A276014.P710229322629406647

/-! ## A276014.P1866615207302693339

`A002894(n)*A004987(n)*A000984(A005843(n))`
-/

namespace A276014.P1866615207302693339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002894 n * A004987 n * A000984 (A005843 n).toNat

end

end A276014.P1866615207302693339

/-! ## A276014.P11106321410420257249

`A004991(n)/A328399(A008458(n))*A008977(n)`
-/

namespace A276014.P11106321410420257249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004991 n : ℚ) / (A328399 (A008458 n).toNat : ℚ) * (A008977 n : ℚ)

end

end A276014.P11106321410420257249

/-! ## A276014.P13564987482020246646

`A000984(n)²*A004987(n)*A000984(A005843(n))`
-/

namespace A276014.P13564987482020246646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n ^ 2 * A004987 n * A000984 (A005843 n).toNat

end

end A276014.P13564987482020246646

/-!
# A276015: Diagonal of (1 - 9 x y) / ((1 - 3 y - 2 x + 3 y^2 + 9 x^2 y) * (1 - u - z - u z) * (1 - v - w)).

The programs for A276015, there is no canonical definition to state claims against.
-/

/-! ## A276015.P1181706411977809449

`A004987(n)*A268555(n)`
-/

namespace A276015.P1181706411977809449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004987 n * A268555 n

end

end A276015.P1181706411977809449

/-! ## A276015.P17035725659068114186

`A004117(n)*A125824(n)*A268555(n)`
-/

namespace A276015.P17035725659068114186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004117 n * A125824 n * A268555 n

end

end A276015.P17035725659068114186

/-! ## A276015.P6810236543366981541

`A004991(n)/A016777(n)*A268555(n)`
-/

namespace A276015.P6810236543366981541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004991 n : ℚ) / (A016777 n : ℚ) * (A268555 n : ℚ)

end

end A276015.P6810236543366981541

/-! ## A276015.P11784753448199807998

`A268549(n)/A002894(n)*A268555(n)`
-/

namespace A276015.P11784753448199807998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268549 n : ℚ) / (A002894 n : ℚ) * (A268555 n : ℚ)

end

end A276015.P11784753448199807998

/-! ## A276015.P10662963028603042410

`A268555(n)/A008977(n)*A276014(n)`
-/

namespace A276015.P10662963028603042410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268555 n : ℚ) / (A008977 n : ℚ) * (A276014 n : ℚ)

end

end A276015.P10662963028603042410

/-!
# A276016: Diagonal of (1 - 9 x y)/((1 - 3 y - 2 x + 3 y^2 + 9 x^2 y) * (1 - u - v - w)).

The programs for A276016, there is no canonical definition to state claims against.
-/

/-! ## A276016.P11952725756697444975

`A004987(n)*A006480(n)`
-/

namespace A276016.P11952725756697444975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004987 n * A006480 n

end

end A276016.P11952725756697444975

/-! ## A276016.P4713425712325242787

`A004988(n)*A276018(n)`
-/

namespace A276016.P4713425712325242787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004988 n * A276018 n

end

end A276016.P4713425712325242787

/-! ## A276016.P16930892107375521307

`(n+1)*A007004(n)*A004987(n)`
-/

namespace A276016.P16930892107375521307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A007004 n * A004987 n

end

end A276016.P16930892107375521307

/-! ## A276016.P8986413719238436328

`(2*n+1)*A024486(n)*A004987(n)`
-/

namespace A276016.P8986413719238436328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A024486 n * A004987 n

end

end A276016.P8986413719238436328

/-! ## A276016.P1938877428801122159

`A097186(A000096(n))*A276018(n)`
-/

namespace A276016.P1938877428801122159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097186 (A000096 n).toNat * A276018 n

end

end A276016.P1938877428801122159

/-!
# A276017: Diagonal of (1 - 9 x y)/((1 - 3 y - 2 x + 3 y^2 + 8 x^2 y) * (1 - u - v - w)).

The programs for A276017, there is no canonical definition to state claims against.
-/

/-! ## A276017.P9926632660043595357

`A275047(n)/A184423(n)*A276013(n)`
-/

namespace A276017.P9926632660043595357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275047 n : ℚ) / (A184423 n : ℚ) * (A276013 n : ℚ)

end

end A276017.P9926632660043595357

/-!
# A276018: n^2 * a(n) = 3*(3*n-2)^2 * a(n-1), with a(0) = 1.

The programs for A276018, the canonical program `A276018.P889487982192807700` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276018 has offset 0).

The definition of A276018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276018.P889487982192807700

`3*(3*n-2)²/n²*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276018

/-- `3*(3*n-2)²/n²*a(n-1)` -/
def P889487982192807700.Spec : Prop :=
  ∀ n, P889487982192807700.a n = (A276018 n : ℚ)

end A276018

/-! ## A276018.P3902790931459602551

`A004987(n)/A000244(n)*A004987(n)`
-/

namespace A276018.P3902790931459602551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004987 n : ℚ) / (A000244 n : ℚ) * (A004987 n : ℚ)

end

end A276018.P3902790931459602551

namespace A276018

/-- `A004987(n)/A000244(n)*A004987(n)` -/
def P3902790931459602551.Spec : Prop :=
  ∀ n, P3902790931459602551.a n = (A276018 n : ℚ)

end A276018

/-! ## A276018.P1525469430521121293

`A004987(n)/record[A125824(n)]*A004987(n)`
-/

namespace A276018.P1525469430521121293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125824 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004987 n : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) * (A004987 n : ℚ)

end

end A276018.P1525469430521121293

namespace A276018

/-- `A004987(n)/record[A125824(n)]*A004987(n)` -/
def P1525469430521121293.Spec : Prop :=
  ∀ n, P1525469430521121293.a n = (A276018 n : ℚ)

end A276018

/-! ## A276018.P16642108848278784384

`A004987(n)/A000142(n)*A007559(n)`
-/

namespace A276018.P16642108848278784384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004987 n : ℚ) / (A000142 n : ℚ) * (A007559 n : ℚ)

end

end A276018.P16642108848278784384

namespace A276018

/-- `A004987(n)/A000142(n)*A007559(n)` -/
def P16642108848278784384.Spec : Prop :=
  ∀ n, P16642108848278784384.a n = (A276018 n : ℚ)

end A276018

/-! ## A276018.P7620342521476469496

`A004987(n)²/A000244(n)`
-/

namespace A276018.P7620342521476469496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004987 n ^ 2 : ℚ) / (A000244 n : ℚ)

end

end A276018.P7620342521476469496

namespace A276018

/-- `A004987(n)²/A000244(n)` -/
def P7620342521476469496.Spec : Prop :=
  ∀ n, P7620342521476469496.a n = (A276018 n : ℚ)

end A276018

/-! ## A276018.P8764618147361290805

`A004987(n)²/record[A125824(n)]`
-/

namespace A276018.P8764618147361290805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125824 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004987 n ^ 2 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A276018.P8764618147361290805

namespace A276018

/-- `A004987(n)²/record[A125824(n)]` -/
def P8764618147361290805.Spec : Prop :=
  ∀ n, P8764618147361290805.a n = (A276018 n : ℚ)

end A276018

/-!
# A276019: n^2 * a(n) = (88*n^2 - 132*n + 54) * a(n-1) - 500*(2*n-3)^2 * a(n-2), with a(0)=1, a(1)=10.

The programs for A276019, the canonical program `A276019.P13028568389903638636` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276019 has offset 0).

The definition of A276019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276019.P13028568389903638636

`((88*n²-132*n+54)*a(n-1)-500*(2*n-3)²*a(n-2))/n²` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276019

/-- `((88*n²-132*n+54)*a(n-1)-500*(2*n-3)²*a(n-2))/n²` -/
def P13028568389903638636.Spec : Prop :=
  ∀ n, P13028568389903638636.a n = (A276019 n : ℚ)

end A276019

/-!
# A276022: n^2 * a(n) = 3*(5*n^2 - 5*n + 2) * a(n-1) - 16*(5*n^2 - 10*n + 6) * a(n-2) + 36*(5*n^2 - 15*n + 12) * a(n-3) - 144*(n-2)^2 * a(n-4), with a(0)=1, a(1)=6, a(2)=30, a(3)=144.

The programs for A276022, there is no canonical definition to state claims against.
-/

/-! ## A276022.P7731018972969851429

`A028310((n+1)*A202834(n))`
-/

namespace A276022.P7731018972969851429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ((n + 1 : ℤ) * A202834 n).toNat

end

end A276022.P7731018972969851429

/-! ## A276022.P5038949585933416345

`A023443((n+1)*A202834(n)+1)`
-/

namespace A276022.P5038949585933416345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 ((n + 1 : ℤ) * A202834 n + 1).toNat

end

end A276022.P5038949585933416345

/-!
# A276024: Number of positive subset sums of integer partitions of n.

The programs for A276024, there is no canonical definition to state claims against.
-/

/-! ## A276024.P17349945696391295355

`A304792(1+n)-Δ[A000070(n)]`
-/

namespace A276024.P17349945696391295355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 (1 + n) - (f1 (n + 1) - f1 n)

end

end A276024.P17349945696391295355

/-! ## A276024.P12289474650711479033

`A304792(1+n)-record[A114099(n)]`
-/

namespace A276024.P12289474650711479033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 (1 + n) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276024.P12289474650711479033

/-! ## A276024.P2215145046988091338

`A304792(1+n)-A000041(n+1)`
-/

namespace A276024.P2215145046988091338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 (1 + n) - A000041 (n + 1)

end

end A276024.P2215145046988091338

/-! ## A276024.P6953988712678765443

`A304792(n+1)-∑[A187219(n+1)]`
-/

namespace A276024.P6953988712678765443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276024.P6953988712678765443

/-! ## A276024.P14216400425528182622

`A304792(n+1)-(A000065(n+1)+1)`
-/

namespace A276024.P14216400425528182622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 (n + 1) - (A000065 (n + 1) + 1)

end

end A276024.P14216400425528182622

/-!
# A276025: Next prime after concatenate of n, n times (A000461).

The programs for A276025, there is no canonical definition to state claims against.
-/

/-! ## A276025.P14424400960567951369

`A000040(A000720(A000461(n+1))+1)`
-/

namespace A276025.P14424400960567951369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (A000461 (n + 1)).toNat + 1).toNat

end

end A276025.P14424400960567951369

/-!
# A276026: a(n) = Sum_{k=0..7} (n + k)^2.

The programs for A276026, the canonical program `A276026.P12230266950662178983` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276026 has offset 0).

The definition of A276026 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[7, (n+#)²]` (program `A276026.P12230266950662178983`, by `A276026.P12230266950662178983.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A276026.P12230266950662178983

`∑{#}[7, (n+#)²]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276026

/-- `∑{#}[7, (n+#)²]` -/
def P12230266950662178983.Spec : Prop :=
  ∀ n, (P12230266950662178983.a n : ℤ) = A276026 n

theorem P12230266950662178983.correct : P12230266950662178983.Spec := by
  intro n
  simp only [A276026]

end A276026

/-! ## A276026.P12951478364199992277

`ogf((140-216x+92x^2)/(1-3x+3x^2-x^3))`
-/

namespace A276026.P12951478364199992277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [140, -216, 92] [1, -3, 3, -1] n

end

end A276026.P12951478364199992277

namespace A276026

/-- `ogf((140-216x+92x^2)/(1-3x+3x^2-x^3))` -/
def P12951478364199992277.Spec : Prop :=
  ∀ n, P12951478364199992277.a n = A276026 n

/-- Found by the tactic `generating_function`. -/
theorem P12951478364199992277.correct : P12951478364199992277.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A276026, Nat.add_sub_cancel, A276026.P12951478364199992277.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A276026

/-! ## A276026.P13383802828694250839

`8*n²+56*n+140`
-/

namespace A276026.P13383802828694250839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n ^ 2 + 56 * n + 140

end

end A276026.P13383802828694250839

namespace A276026

/-- `8*n²+56*n+140` -/
def P13383802828694250839.Spec : Prop :=
  ∀ n, (P13383802828694250839.a n : ℤ) = A276026 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13383802828694250839.correct : P13383802828694250839.Spec := by
  sequence_tactic Tactics.keepers_merged [A276026] [A276026.P13383802828694250839.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] []

end A276026

/-! ## A276026.P13399963278447461093

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=140, a(1)=204, a(2)=284`
-/

namespace A276026.P13399963278447461093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [140, 204, 284] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A276026.P13399963278447461093

namespace A276026

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13399963278447461093.Spec : Prop :=
  ∀ n, P13399963278447461093.a n = A276026 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13399963278447461093.correct : P13399963278447461093.Spec := by
  sequence_tactic Tactics.keepers_merged [A276026] [A276026.P13399963278447461093.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] []

end A276026

/-! ## A276026.P10598379814328810932

`2*(2+A217776(n))`
-/

namespace A276026.P10598379814328810932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 + A217776 n)

end

end A276026.P10598379814328810932

namespace A276026

/-- `2*(2+A217776(n))` -/
def P10598379814328810932.Spec : Prop :=
  ∀ n, P10598379814328810932.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10598379814328810932.correct : P10598379814328810932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P10598379814328810932.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A217776, A217776.P3676255171584136823.a]

end A276026

/-! ## A276026.P15319449819439814853

`2*(A250657(n+1)+n+31)`
-/

namespace A276026.P15319449819439814853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A250657 (n + 1) + (n + 31 : ℤ))

end

end A276026.P15319449819439814853

namespace A276026

/-- `2*(A250657(n+1)+n+31)` -/
def P15319449819439814853.Spec : Prop :=
  ∀ n, P15319449819439814853.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15319449819439814853.correct : P15319449819439814853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P15319449819439814853.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A250657, A250657.P3307041040459966666.a]

end A276026

/-! ## A276026.P4403496926296735825

`4*(A046092(n+3)+11)`
-/

namespace A276026.P4403496926296735825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A046092 (n + 3) + 11)

end

end A276026.P4403496926296735825

namespace A276026

/-- `4*(A046092(n+3)+11)` -/
def P4403496926296735825.Spec : Prop :=
  ∀ n, P4403496926296735825.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4403496926296735825.correct : P4403496926296735825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P4403496926296735825.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A046092, A046092.P16411658895297056450.a]

end A276026

/-! ## A276026.P12632411259699015388

`4*(A259555(n+4)-6)`
-/

namespace A276026.P12632411259699015388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A259555 (n + 4) - 6)

end

end A276026.P12632411259699015388

namespace A276026

/-- `4*(A259555(n+4)-6)` -/
def P12632411259699015388.Spec : Prop :=
  ∀ n, P12632411259699015388.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12632411259699015388.correct : P12632411259699015388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P12632411259699015388.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A259555, A259555.P7816943564928333054.a]

end A276026

/-! ## A276026.P11549801127776634614

`4*(A139570(n+3)-(3*n+n+1))`
-/

namespace A276026.P11549801127776634614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A139570 (n + 3) - (3 * n + (n + 1) : ℤ))

end

end A276026.P11549801127776634614

namespace A276026

/-- `4*(A139570(n+3)-(3*n+n+1))` -/
def P11549801127776634614.Spec : Prop :=
  ∀ n, P11549801127776634614.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11549801127776634614.correct : P11549801127776634614.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P11549801127776634614.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A139570, A139570.P14891358259735233621.a]

end A276026

/-! ## A276026.P14889544192079739900

`2*A241851(2*n+7)`
-/

namespace A276026.P14889544192079739900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A241851 (2 * n + 7)

end

end A276026.P14889544192079739900

namespace A276026

/-- `2*A241851(2*n+7)` -/
def P14889544192079739900.Spec : Prop :=
  ∀ n, P14889544192079739900.a n = A276026 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14889544192079739900.correct : P14889544192079739900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276026] [A276026.P14889544192079739900.a, A276026.P12230266950662178983.f1, A276026.P12230266950662178983.a] [A241851, A241851.P11917510233345763991.a]

end A276026

/-! ## A276026.P2810297456662324220

`lcm(4, A241851(A020742(n)))`
-/

namespace A276026.P2810297456662324220
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A241851 (A020742 n).toNat)

end

end A276026.P2810297456662324220

namespace A276026

/-- `lcm(4, A241851(A020742(n)))` -/
def P2810297456662324220.Spec : Prop :=
  ∀ n, (P2810297456662324220.a n : ℤ) = A276026 n

end A276026

/-! ## A276026.P3075959418551045336

`∑{digits}[A109177(n+1), (#+n)²]`
-/

namespace A276026.P3075959418551045336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109177 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (x + n) ^ 2).sum

end

end A276026.P3075959418551045336

namespace A276026

/-- `∑{digits}[A109177(n+1), (#+n)²]` -/
def P3075959418551045336.Spec : Prop :=
  ∀ n, (P3075959418551045336.a n : ℤ) = A276026 n

end A276026

/-! ## A276026.P2031524083079892966

`A098502(∑[n+3]+6)`
-/

namespace A276026.P2031524083079892966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098502 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A276026.P2031524083079892966

namespace A276026

/-- `A098502(∑[n+3]+6)` -/
def P2031524083079892966.Spec : Prop :=
  ∀ n, P2031524083079892966.a n = A276026 n

end A276026

/-! ## A276026.P8548999157366922787

`4*A131098(∑[n+3]+7)`
-/

namespace A276026.P8548999157366922787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A131098 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A276026.P8548999157366922787

namespace A276026

/-- `4*A131098(∑[n+3]+7)` -/
def P8548999157366922787.Spec : Prop :=
  ∀ n, P8548999157366922787.a n = A276026 n

end A276026

/-! ## A276026.P6471371833994057311

`4*A086814(A052905(n)+9)`
-/

namespace A276026.P6471371833994057311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A086814 (A052905 n + 9).toNat

end

end A276026.P6471371833994057311

namespace A276026

/-- `4*A086814(A052905(n)+9)` -/
def P6471371833994057311.Spec : Prop :=
  ∀ n, P6471371833994057311.a n = A276026 n

end A276026

/-!
# A276027: Number of ways to transform a sequence of n ones to a single number by continually removing two numbers and replacing them with their sum modulo 3.

The programs for A276027, there is no canonical definition to state claims against.
-/

/-! ## A276027.P11479197654499614900

`A049905(n+1)-A007828(A049923(n+1))`
-/

namespace A276027.P11479197654499614900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049905 (n + 1) - A007828 (A049923 (n + 1)).toNat

end

end A276027.P11479197654499614900

/-! ## A276027.P12924702595300428468

`A126757(n+1)-A025581(A126748(n+1))`
-/

namespace A276027.P12924702595300428468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126757 (n + 1) - A025581 (A126748 (n + 1)).toNat

end

end A276027.P12924702595300428468

/-!
# A276028: Number of ways to transform a sequence of n zeros and n ones to a single number by continually removing two numbers and replacing them with their sum modulo 3.

The programs for A276028, there is no canonical definition to state claims against.
-/

/-! ## A276028.P8014154404935124527

`A057859(A037992(n)*A062355(n+1))`
-/

namespace A276028.P8014154404935124527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057859 (A037992 n * A062355 (n + 1)).toNat

end

end A276028.P8014154404935124527

/-!
# A276029: Number of ways to transform a sequence of n ones and n twos to a single number by continually removing two numbers and replacing them with their sum modulo 3.

The programs for A276029, there is no canonical definition to state claims against.
-/

/-! ## A276029.P1357240587720292436

`A184776(A184776(ceil(10^n/9)))`
-/

namespace A276029.P1357240587720292436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184776 (A184776 ⌈(10 ^ n : ℚ) / 9⌉.toNat).toNat

end

end A276029.P1357240587720292436

/-!
# A276030: Primes p such that A272207(p) = p.

The programs for A276030, there is no canonical definition to state claims against.
-/

/-! ## A276030.P11833415331866690744

`record[gcd(A030078(n+1), A276664(n+1))]`
-/

namespace A276030.P11833415331866690744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A030078 (n + 1)) (A276664 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276030.P11833415331866690744

/-! ## A276030.P901676772889986924

`record[gcd(A272207(n+1), A276695(n+1))]`
-/

namespace A276030.P901676772889986924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A272207 (n + 1)) (A276695 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276030.P901676772889986924

/-! ## A276030.P11757287171461265153

`record[gcd(A273163(n+1), A276730(n+1))]`
-/

namespace A276030.P11757287171461265153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A273163 (n + 1)) (A276730 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276030.P11757287171461265153

/-! ## A276030.P11619968380285813815

`p?[gcd(A273163(n+1)², A000040(n+1))]`
-/

namespace A276030.P11619968380285813815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A273163 (n + 1) ^ 2) (A000040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A276030.P11619968380285813815

/-! ## A276030.P16714083018871996528

`p?[(n+1)*(A030205(A142150(n))+1)]`
-/

namespace A276030.P16714083018871996528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A030205 (A142150 n).toNat + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276030.P16714083018871996528

/-!
# A276031: Number of edges in the graded poset of the partitions of n taken modulo 3, where a partition into k parts is joined to a partition into k+1 parts if the latter is a refinement of the former.

The programs for A276031, the canonical program `A276031.P10926834797795456497` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276031 has offset 1).

The definition of A276031 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276031.P10926834797795456497

`ogf((x+2x^3-x^4+x^5-2x^6+x^7)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276031

/-- `ogf((x+2x^3-x^4+x^5-2x^6+x^7)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P10926834797795456497.Spec : Prop :=
  ∀ n, P10926834797795456497.a n = A276031 (n + 1)

theorem P10926834797795456497.correct : P10926834797795456497.Spec := by
  intro n
  simp only [A276031, Nat.add_sub_cancel]

end A276031

/-! ## A276031.P2056995903806121082

`floor(a(n-3)+(n+1)²/3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A276031.P2056995903806121082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  ⌊(a (n - 3) : ℚ) + ((n + 1) ^ 2 : ℚ) / 3⌋

end

end A276031.P2056995903806121082

namespace A276031

/-- `floor(a(n-3)+(n+1)²/3)` -/
def P2056995903806121082.Spec : Prop :=
  ∀ n, P2056995903806121082.a n = A276031 (n + 1)

end A276031

/-! ## A276031.P13209813763099730802

`∑[2+a(n-3)]+a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A276031.P13209813763099730802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  2 + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 3)

end

end A276031.P13209813763099730802

namespace A276031

/-- `∑[2+a(n-3)]+a(n-3)` -/
def P13209813763099730802.Spec : Prop :=
  ∀ n, (P13209813763099730802.a n : ℤ) = A276031 (n + 1)

end A276031

/-! ## A276031.P9680955869683398284

`∑[A006446(n+1)-A008611(n+1)]-1`
-/

namespace A276031.P9680955869683398284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006446 (n + 1) - A008611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A276031.P9680955869683398284

namespace A276031

/-- `∑[A006446(n+1)-A008611(n+1)]-1` -/
def P9680955869683398284.Spec : Prop :=
  ∀ n, P9680955869683398284.a n = A276031 (n + 1)

end A276031

/-! ## A276031.P13442731406659001205

`∑[A006446(n+1)-A194960(n+1)]+n`
-/

namespace A276031.P13442731406659001205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006446 (n + 1) - A194960 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A276031.P13442731406659001205

namespace A276031

/-- `∑[A006446(n+1)-A194960(n+1)]+n` -/
def P13442731406659001205.Spec : Prop :=
  ∀ n, P13442731406659001205.a n = A276031 (n + 1)

end A276031

/-! ## A276031.P7748534120626985585

`A092353(n)-A008619(A092942(n))`
-/

namespace A276031.P7748534120626985585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092353 n - A008619 (A092942 n).toNat

end

end A276031.P7748534120626985585

namespace A276031

/-- `A092353(n)-A008619(A092942(n))` -/
def P7748534120626985585.Spec : Prop :=
  ∀ n, P7748534120626985585.a n = A276031 (n + 1)

end A276031

/-! ## A276031.P3413324443643459526

`A006446(n+1)+A092353(n)-A006446(n+2)`
-/

namespace A276031.P3413324443643459526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006446 (n + 1) + (A092353 n - A006446 (n + 2))

end

end A276031.P3413324443643459526

namespace A276031

/-- `A006446(n+1)+A092353(n)-A006446(n+2)` -/
def P3413324443643459526.Spec : Prop :=
  ∀ n, P3413324443643459526.a n = A276031 (n + 1)

end A276031

/-! ## A276031.P11590857050819109684

`record[A066377(n+1)-A143101(n+1)]`
-/

namespace A276031.P11590857050819109684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066377 (n + 1) - A143101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276031.P11590857050819109684

namespace A276031

/-- `record[A066377(n+1)-A143101(n+1)]` -/
def P11590857050819109684.Spec : Prop :=
  ∀ n, P11590857050819109684.a n = A276031 (n + 1)

end A276031

/-!
# A276032: Number of refinements of the partition n^1 with all numbers taken modulo 2.

The programs for A276032, there is no canonical definition to state claims against.
-/

/-! ## A276032.P15917221352589431332

`∑[abs(∑[A099363(n+2)])]`
-/

namespace A276032.P15917221352589431332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099363 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276032.P15917221352589431332

/-! ## A276032.P1254508787159336453

`record[A168256(n)+T(n-1,k)]` with `a(0)=1, a(1)=0`
-/

namespace A276032.P1254508787159336453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A168256 n + SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276032.P1254508787159336453

/-! ## A276032.P5724463589765542459

`∑[abs(1-A126120(n+3))]`
-/

namespace A276032.P5724463589765542459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A126120 (n + 3)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276032.P5724463589765542459

/-! ## A276032.P8931466581497181539

`∑[abs(A210628(n+4)+1)]`
-/

namespace A276032.P8931466581497181539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A210628 (n + 4) + 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276032.P8931466581497181539

/-! ## A276032.P1435701852750008878

`∑[abs(1-A097331(n+4))]`
-/

namespace A276032.P1435701852750008878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A097331 (n + 4)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276032.P1435701852750008878

/-!
# A276033: Number of generalizations of the partition 1^n with all elements taken modulo 2.

The programs for A276033, there is no canonical definition to state claims against.
-/

/-! ## A276033.P11485955706063146393

`∑[A008315(ceil(n/2)²+n)]`
-/

namespace A276033.P11485955706063146393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008315 (⌈(n : ℚ) / 2⌉ ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276033.P11485955706063146393

/-! ## A276033.P5802233895598771606

`∑[A302764(∑[A266072(n)])]`
-/

namespace A276033.P5802233895598771606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266072 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302764 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276033.P5802233895598771606

/-! ## A276033.P10839331822742417316

`A036256(n)-A037951(n+1)`
-/

namespace A276033.P10839331822742417316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036256 n - A037951 (n + 1)

end

end A276033.P10839331822742417316

/-! ## A276033.P3311014881325082161

`∑[A026008(A004442(abs(1-n)))]`
-/

namespace A276033.P3311014881325082161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026008 (A004442 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276033.P3311014881325082161

/-! ## A276033.P9861848346923017105

`∑[A001405(n)-Δ[A037951(n)]]`
-/

namespace A276033.P9861848346923017105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037951 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276033.P9861848346923017105

/-!
# A276034: a(n) is the number of decompositions of 2n into an unordered sum of two primes in A274987.

The programs for A276034, there is no canonical definition to state claims against.
-/

/-! ## A276034.P14989601341352853141

`A276520(2*(1+n))`
-/

namespace A276034.P14989601341352853141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276520 (2 * (1 + n))

end

end A276034.P14989601341352853141

/-!
# A276035: Least k such that n divides phi(k^k) (k > 0).

The programs for A276035, there is no canonical definition to state claims against.
-/

/-! ## A276035.P8882929529629886659

`A275823(A038388(n+1)%A003459(n+1))`
-/

namespace A276035.P8882929529629886659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275823 (Int.tmod (A038388 (n + 1)) (A003459 (n + 1))).toNat

end

end A276035.P8882929529629886659

/-! ## A276035.P14251935241007138525

`gcd(A181811(A001748(n+1)), A295126(n+1))`
-/

namespace A276035.P14251935241007138525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A181811 (A001748 (n + 1)).toNat) (A295126 (n + 1))

end

end A276035.P14251935241007138525

/-! ## A276035.P16105653669804660190

`A038388(A003459(n+1)*A275823(n+1))/A003459(n+1)`
-/

namespace A276035.P16105653669804660190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038388 (A003459 (n + 1) * A275823 (n + 1)).toNat : ℚ) / (A003459 (n + 1) : ℚ)

end

end A276035.P16105653669804660190

/-! ## A276035.P13606364087748428977

`A109395(n+1)*A115362(A182522(n))`
-/

namespace A276035.P13606364087748428977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (n + 1) * A115362 (A182522 n).toNat

end

end A276035.P13606364087748428977

/-! ## A276035.P2912857880758747381

`A001511(A005246(n))*A109395(n+1)`
-/

namespace A276035.P2912857880758747381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A005246 n).toNat * A109395 (n + 1)

end

end A276035.P2912857880758747381

/-!
# A276036: Numbers on the North-South axis of A274640 in order of appearance.

The programs for A276036, there is no canonical definition to state claims against.
-/

/-! ## A276036.P12911498584525423053

`A274640(∑[comp[or(2, n)-1]])`
-/

namespace A276036.P12911498584525423053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274640 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A276036.P12911498584525423053

/-! ## A276036.P17607065508458926449

`A274641(A156859(n))+1`
-/

namespace A276036.P17607065508458926449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274641 (A156859 n).toNat + 1

end

end A276036.P17607065508458926449

/-! ## A276036.P18056336893420349155

`A274641(∑[A014601(n)])+1`
-/

namespace A276036.P18056336893420349155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274641 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 1

end

end A276036.P18056336893420349155

/-!
# A276037: Numbers using only digits 1 and 5.

The programs for A276037, the canonical program `A276037.P5174679337069307622` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276037 has offset 1).

The definition of A276037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276037.P14443411784552221359

`A284921(n+1)-A007931(n+1)`
-/

namespace A276037.P14443411784552221359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284921 (n + 1) - A007931 (n + 1)

end

end A276037.P14443411784552221359

namespace A276037

/-- `A284921(n+1)-A007931(n+1)` -/
def P14443411784552221359.Spec : Prop :=
  ∀ n, P14443411784552221359.a n = A276037 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14443411784552221359.correct : P14443411784552221359.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel, A276037.P14443411784552221359.a, A276037.P5174679337069307622.a, A007931, A007931.P11150484303351267694.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284921, A284921.P2849752813632733205.a, A256077, A256077.P10462771814391243740.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276037

/-! ## A276037.P17868102676107182144

`A284923(n+1)-A032822(n+1)`
-/

namespace A276037.P17868102676107182144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284923 (n + 1) - A032822 (n + 1)

end

end A276037.P17868102676107182144

namespace A276037

/-- `A284923(n+1)-A032822(n+1)` -/
def P17868102676107182144.Spec : Prop :=
  ∀ n, P17868102676107182144.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P1044589827960543879

`A284963(1+n)-A032810(n+1)`
-/

namespace A276037.P1044589827960543879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284963 (1 + n) - A032810 (n + 1)

end

end A276037.P1044589827960543879

namespace A276037

/-- `A284963(1+n)-A032810(n+1)` -/
def P1044589827960543879.Spec : Prop :=
  ∀ n, P1044589827960543879.a n = A276037 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1044589827960543879.correct : P1044589827960543879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276037] [A276037.P1044589827960543879.a, A276037.P5174679337069307622.a] [A032810, A032810.P1971984483397515625.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A256077, A256077.P10462771814391243740.a, A284921, A284921.P2849752813632733205.a]

end A276037

/-! ## A276037.P3166346441476548600

`A284973(n+1)-A032834(n+1)`
-/

namespace A276037.P3166346441476548600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284973 (n + 1) - A032834 (n + 1)

end

end A276037.P3166346441476548600

namespace A276037

/-- `A284973(n+1)-A032834(n+1)` -/
def P3166346441476548600.Spec : Prop :=
  ∀ n, P3166346441476548600.a n = A276037 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3166346441476548600.correct : P3166346441476548600.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel, A276037.P3166346441476548600.a, A276037.P5174679337069307622.a, A032834, A032834.P5670912099542955886.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284973, A284973.P12250254518392136044.a, A032810, A032810.P1971984483397515625.a, A256077, A256077.P10462771814391243740.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A284921, A284921.P2849752813632733205.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276037

/-! ## A276037.P14477030888345161665

`A284922(n+1)-A032917(n+1)`
-/

namespace A276037.P14477030888345161665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284922 (n + 1) - A032917 (n + 1)

end

end A276037.P14477030888345161665

namespace A276037

/-- `A284922(n+1)-A032917(n+1)` -/
def P14477030888345161665.Spec : Prop :=
  ∀ n, P14477030888345161665.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P10199409158247924241

`A284632(n+1)-A256077(n+1)`
-/

namespace A276037.P10199409158247924241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284632 (n + 1) - A256077 (n + 1)

end

end A276037.P10199409158247924241

namespace A276037

/-- `A284632(n+1)-A256077(n+1)` -/
def P10199409158247924241.Spec : Prop :=
  ∀ n, P10199409158247924241.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P5260249068748442532

`A284964(n+1)-A284920(n+1)`
-/

namespace A276037.P5260249068748442532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284964 (n + 1) - A284920 (n + 1)

end

end A276037.P5260249068748442532

namespace A276037

/-- `A284964(n+1)-A284920(n+1)` -/
def P5260249068748442532.Spec : Prop :=
  ∀ n, P5260249068748442532.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P1832412498322473246

`2*A032822(n+1)-A032917(n+1)`
-/

namespace A276037.P1832412498322473246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032822 (n + 1) - A032917 (n + 1)

end

end A276037.P1832412498322473246

namespace A276037

/-- `2*A032822(n+1)-A032917(n+1)` -/
def P1832412498322473246.Spec : Prop :=
  ∀ n, P1832412498322473246.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P8600226020791171939

`2*A032917(n+1)-A256077(n+1)`
-/

namespace A276037.P8600226020791171939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032917 (n + 1) - A256077 (n + 1)

end

end A276037.P8600226020791171939

namespace A276037

/-- `2*A032917(n+1)-A256077(n+1)` -/
def P8600226020791171939.Spec : Prop :=
  ∀ n, P8600226020791171939.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P9483186963249609136

`A284964(n+1)-2*A007931(n+1)`
-/

namespace A276037.P9483186963249609136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284964 (n + 1) - 2 * A007931 (n + 1)

end

end A276037.P9483186963249609136

namespace A276037

/-- `A284964(n+1)-2*A007931(n+1)` -/
def P9483186963249609136.Spec : Prop :=
  ∀ n, P9483186963249609136.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P11586801298655725798

`(A276039(n+1)+A032917(n+1))/2`
-/

namespace A276037.P11586801298655725798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276039 (n + 1) + A032917 (n + 1) : ℚ) / 2

end

end A276037.P11586801298655725798

namespace A276037

/-- `(A276039(n+1)+A032917(n+1))/2` -/
def P11586801298655725798.Spec : Prop :=
  ∀ n, P11586801298655725798.a n = (A276037 (n + 1) : ℚ)

end A276037

/-! ## A276037.P10463265048887712510

`(A284293(n+1)+A032822(n+1))/2`
-/

namespace A276037.P10463265048887712510
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284293 (n + 1) + A032822 (n + 1) : ℚ) / 2

end

end A276037.P10463265048887712510

namespace A276037

/-- `(A284293(n+1)+A032822(n+1))/2` -/
def P10463265048887712510.Spec : Prop :=
  ∀ n, P10463265048887712510.a n = (A276037 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10463265048887712510.correct : P10463265048887712510.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel, A276037.P10463265048887712510.a, A276037.P5174679337069307622.a, A032822, A032822.P12745688592124505838.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A007931, A007931.P11150484303351267694.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A284921, A284921.P2849752813632733205.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276037

/-! ## A276037.P7772583919049737688

`2*A072961(n+1)-A284379(n+1)`
-/

namespace A276037.P7772583919049737688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072961 (n + 1) - A284379 (n + 1)

end

end A276037.P7772583919049737688

namespace A276037

/-- `2*A072961(n+1)-A284379(n+1)` -/
def P7772583919049737688.Spec : Prop :=
  ∀ n, P7772583919049737688.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P6810580395653784956

`A143967(n+1)-2*A256077(n+1)`
-/

namespace A276037.P6810580395653784956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143967 (n + 1) - 2 * A256077 (n + 1)

end

end A276037.P6810580395653784956

namespace A276037

/-- `A143967(n+1)-2*A256077(n+1)` -/
def P6810580395653784956.Spec : Prop :=
  ∀ n, P6810580395653784956.a n = A276037 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6810580395653784956.correct : P6810580395653784956.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel, A276037.P6810580395653784956.a, A276037.P5174679337069307622.a, A143967, A143967.P6406627036648182301.a, A256077, A256077.P10462771814391243740.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A007931, A007931.P11150484303351267694.a, A284963, A284963.P4374081168494453790.a, A284921, A284921.P2849752813632733205.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276037

/-! ## A276037.P4564399804626690870

`2*A284632(n+1)-A143967(n+1)`
-/

namespace A276037.P4564399804626690870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284632 (n + 1) - A143967 (n + 1)

end

end A276037.P4564399804626690870

namespace A276037

/-- `2*A284632(n+1)-A143967(n+1)` -/
def P4564399804626690870.Spec : Prop :=
  ∀ n, P4564399804626690870.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P5174679337069307622

`2*A284293(n+1)-A276039(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276037

/-- `2*A284293(n+1)-A276039(n+1)` -/
def P5174679337069307622.Spec : Prop :=
  ∀ n, P5174679337069307622.a n = A276037 (n + 1)

theorem P5174679337069307622.correct : P5174679337069307622.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel]

end A276037

/-! ## A276037.P3921507019174765275

`2*A284921(n+1)-A284964(n+1)`
-/

namespace A276037.P3921507019174765275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284921 (n + 1) - A284964 (n + 1)

end

end A276037.P3921507019174765275

namespace A276037

/-- `2*A284921(n+1)-A284964(n+1)` -/
def P3921507019174765275.Spec : Prop :=
  ∀ n, P3921507019174765275.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P9306231839418564327

`2*A284971(n+1)-A285011(n+1)`
-/

namespace A276037.P9306231839418564327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284971 (n + 1) - A285011 (n + 1)

end

end A276037.P9306231839418564327

namespace A276037

/-- `2*A284971(n+1)-A285011(n+1)` -/
def P9306231839418564327.Spec : Prop :=
  ∀ n, P9306231839418564327.a n = A276037 (n + 1)

end A276037

/-! ## A276037.P8274911336005170035

`A284922(n+1)-A284632(n+1)/2`
-/

namespace A276037.P8274911336005170035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284922 (n + 1) : ℚ) - (A284632 (n + 1) : ℚ) / 2

end

end A276037.P8274911336005170035

namespace A276037

/-- `A284922(n+1)-A284632(n+1)/2` -/
def P8274911336005170035.Spec : Prop :=
  ∀ n, P8274911336005170035.a n = (A276037 (n + 1) : ℚ)

end A276037

/-! ## A276037.P7850022329538146352

`A284973(n+1)-A284635(n+1)/2`
-/

namespace A276037.P7850022329538146352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284973 (n + 1) : ℚ) - (A284635 (n + 1) : ℚ) / 2

end

end A276037.P7850022329538146352

namespace A276037

/-- `A284973(n+1)-A284635(n+1)/2` -/
def P7850022329538146352.Spec : Prop :=
  ∀ n, P7850022329538146352.a n = (A276037 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7850022329538146352.correct : P7850022329538146352.Spec := by
  intro n
  simp only [A276037, Nat.add_sub_cancel, A276037.P7850022329538146352.a, A276037.P5174679337069307622.a, A276039, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284635, A284635.P906447780553104997.a, A284973, A284973.P12250254518392136044.a, A032834, A032834.P5670912099542955886.a, A256077, A256077.P10462771814391243740.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A032810, A032810.P1971984483397515625.a, A284921, A284921.P2849752813632733205.a, A007931, A007931.P11150484303351267694.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276037

/-!
# A276038: Numbers n such that product of digits of n is a power of 6.

The programs for A276038, the canonical program `A276038.P2474071255086564491` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276038 has offset 1).

The definition of A276038 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 314 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276038.P17602674204510804301

`eq[1, A030105(A007954(n))]`
-/

namespace A276038.P17602674204510804301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030105 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276038.P17602674204510804301

namespace A276038

/-- `eq[1, A030105(A007954(n))]` -/
def P17602674204510804301.Spec : Prop :=
  ∀ n, (P17602674204510804301.a n : ℤ) = A276038 (n + 1)

end A276038

/-! ## A276038.P10326058650283668970

`eq[A053827(A007954(n)), A054977(n)]`
-/

namespace A276038.P10326058650283668970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (A007954 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276038.P10326058650283668970

namespace A276038

/-- `eq[A053827(A007954(n)), A054977(n)]` -/
def P10326058650283668970.Spec : Prop :=
  ∀ n, (P10326058650283668970.a n : ℤ) = A276038 (n + 1)

end A276038

/-! ## A276038.P3246432648307161083

`eq[A053827(A051801(n)), A168046(n)]`
-/

namespace A276038.P3246432648307161083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (A051801 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276038.P3246432648307161083

namespace A276038

/-- `eq[A053827(A051801(n)), A168046(n)]` -/
def P3246432648307161083.Spec : Prop :=
  ∀ n, (P3246432648307161083.a n : ℤ) = A276038 (n + 1)

end A276038

/-! ## A276038.P2474071255086564491

`eq[A007954(n), A234959(A051801(n))]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A276038

/-- `eq[A007954(n), A234959(A051801(n))]` -/
def P2474071255086564491.Spec : Prop :=
  ∀ n, (P2474071255086564491.a n : ℤ) = A276038 (n + 1)

theorem P2474071255086564491.correct : P2474071255086564491.Spec := by
  intro n
  simp only [A276038, Nat.add_sub_cancel]

end A276038

/-! ## A276038.P2705281513357357982

`eq[1, A053827(A007954(n)²)]`
-/

namespace A276038.P2705281513357357982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 (A007954 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276038.P2705281513357357982

namespace A276038

/-- `eq[1, A053827(A007954(n)²)]` -/
def P2705281513357357982.Spec : Prop :=
  ∀ n, (P2705281513357357982.a n : ℤ) = A276038 (n + 1)

end A276038

/-!
# A276039: Numbers using only digits 1 and 7.

The programs for A276039, the canonical program `A276039.P8919672290101557242` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276039 has offset 1).

The definition of A276039 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276039.P8919672290101557242

`record[5*(2*a(floor(n/2))-(-1)^n+1)-n%2-3*n%2+1]` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276039

/-- `record[5*(2*a(floor(n/2))-(-1)^n+1)-n%2-3*n%2+1]` -/
def P8919672290101557242.Spec : Prop :=
  ∀ n, P8919672290101557242.a n = A276039 (n + 1)

theorem P8919672290101557242.correct : P8919672290101557242.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel]

end A276039

/-! ## A276039.P14875658410677841981

`A284923(n+1)-A007931(n+1)`
-/

namespace A276039.P14875658410677841981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284923 (n + 1) - A007931 (n + 1)

end

end A276039.P14875658410677841981

namespace A276039

/-- `A284923(n+1)-A007931(n+1)` -/
def P14875658410677841981.Spec : Prop :=
  ∀ n, P14875658410677841981.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14875658410677841981.correct : P14875658410677841981.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P14875658410677841981.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A007931, A007931.P11150484303351267694.a, A284923, A284923.P12284557239760616221.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A256077, A256077.P10462771814391243740.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P9361085719941411664

`A284922(1+n)-A256077(n+1)`
-/

namespace A276039.P9361085719941411664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284922 (1 + n) - A256077 (n + 1)

end

end A276039.P9361085719941411664

namespace A276039

/-- `A284922(1+n)-A256077(n+1)` -/
def P9361085719941411664.Spec : Prop :=
  ∀ n, P9361085719941411664.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P4822729452251786441

`2*A032822(n+1)-A256077(n+1)`
-/

namespace A276039.P4822729452251786441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032822 (n + 1) - A256077 (n + 1)

end

end A276039.P4822729452251786441

namespace A276039

/-- `2*A032822(n+1)-A256077(n+1)` -/
def P4822729452251786441.Spec : Prop :=
  ∀ n, P4822729452251786441.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P11238107763577755988

`2*A276037(n+1)-A032917(n+1)`
-/

namespace A276039.P11238107763577755988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276037 (n + 1) - A032917 (n + 1)

end

end A276039.P11238107763577755988

namespace A276039

/-- `2*A276037(n+1)-A032917(n+1)` -/
def P11238107763577755988.Spec : Prop :=
  ∀ n, P11238107763577755988.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P452015118900529616

`2*A143967(n+1)-A284380(n+1)`
-/

namespace A276039.P452015118900529616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A143967 (n + 1) - A284380 (n + 1)

end

end A276039.P452015118900529616

namespace A276039

/-- `2*A143967(n+1)-A284380(n+1)` -/
def P452015118900529616.Spec : Prop :=
  ∀ n, P452015118900529616.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P2606161881635268407

`A284964(n+1)-2*A256077(n+1)`
-/

namespace A276039.P2606161881635268407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284964 (n + 1) - 2 * A256077 (n + 1)

end

end A276039.P2606161881635268407

namespace A276039

/-- `A284964(n+1)-2*A256077(n+1)` -/
def P2606161881635268407.Spec : Prop :=
  ∀ n, P2606161881635268407.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P12904174709007053974

`2*A284293(n+1)-A276037(n+1)`
-/

namespace A276039.P12904174709007053974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A284293 (n + 1) - A276037 (n + 1)

end

end A276039.P12904174709007053974

namespace A276039

/-- `2*A284293(n+1)-A276037(n+1)` -/
def P12904174709007053974.Spec : Prop :=
  ∀ n, P12904174709007053974.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12904174709007053974.correct : P12904174709007053974.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P12904174709007053974.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A276037, A276037.P5174679337069307622.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P4778382111191728165

`A284923(n+1)-A284920(n+1)/2`
-/

namespace A276039.P4778382111191728165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A284923 (n + 1) : ℚ) - (A284920 (n + 1) : ℚ) / 2

end

end A276039.P4778382111191728165

namespace A276039

/-- `A284923(n+1)-A284920(n+1)/2` -/
def P4778382111191728165.Spec : Prop :=
  ∀ n, P4778382111191728165.a n = (A276039 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4778382111191728165.correct : P4778382111191728165.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P4778382111191728165.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A284920, A284920.P6534539382753776379.a, A284923, A284923.P12284557239760616221.a, A007931, A007931.P11150484303351267694.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A256077, A256077.P10462771814391243740.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P1624037292442069156

`7*A007931(n+1)-A256292(n+1)`
-/

namespace A276039.P1624037292442069156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A007931 (n + 1) - A256292 (n + 1)

end

end A276039.P1624037292442069156

namespace A276039

/-- `7*A007931(n+1)-A256292(n+1)` -/
def P1624037292442069156.Spec : Prop :=
  ∀ n, P1624037292442069156.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P16002892260319144872

`A007931(n+1)+A213084(n+1)-A032917(n+1)`
-/

namespace A276039.P16002892260319144872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007931 (n + 1) + (A213084 (n + 1) - A032917 (n + 1))

end

end A276039.P16002892260319144872

namespace A276039

/-- `A007931(n+1)+A213084(n+1)-A032917(n+1)` -/
def P16002892260319144872.Spec : Prop :=
  ∀ n, P16002892260319144872.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16002892260319144872.correct : P16002892260319144872.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P16002892260319144872.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A007931, A007931.P11150484303351267694.a, A032917, A032917.P11895141288278399977.a, A213084, A213084.P14711165535100242223.a, A032822, A032822.P12745688592124505838.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A256077, A256077.P10462771814391243740.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P10934976346213256460

`A032917(n+1)+A284293(n+1)-A007931(n+1)`
-/

namespace A276039.P10934976346213256460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032917 (n + 1) + (A284293 (n + 1) - A007931 (n + 1))

end

end A276039.P10934976346213256460

namespace A276039

/-- `A032917(n+1)+A284293(n+1)-A007931(n+1)` -/
def P10934976346213256460.Spec : Prop :=
  ∀ n, P10934976346213256460.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10934976346213256460.correct : P10934976346213256460.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P10934976346213256460.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A007931, A007931.P11150484303351267694.a, A032917, A032917.P11895141288278399977.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A032822, A032822.P12745688592124505838.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A256077, A256077.P10462771814391243740.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P4685072085126583479

`A007931(n+1)+A284922(n+1)-A032810(n+1)`
-/

namespace A276039.P4685072085126583479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007931 (n + 1) + (A284922 (n + 1) - A032810 (n + 1))

end

end A276039.P4685072085126583479

namespace A276039

/-- `A007931(n+1)+A284922(n+1)-A032810(n+1)` -/
def P4685072085126583479.Spec : Prop :=
  ∀ n, P4685072085126583479.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P867058234416350637

`A032822(n+1)+A284632(n+1)-A032810(n+1)`
-/

namespace A276039.P867058234416350637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032822 (n + 1) + (A284632 (n + 1) - A032810 (n + 1))

end

end A276039.P867058234416350637

namespace A276039

/-- `A032822(n+1)+A284632(n+1)-A032810(n+1)` -/
def P867058234416350637.Spec : Prop :=
  ∀ n, P867058234416350637.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P867058234416350637.correct : P867058234416350637.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P867058234416350637.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A284632, A284632.P30408883562725145.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A032917, A032917.P11895141288278399977.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P1806649545925434271

`A032917(n+1)+A284963(n+1)-A032834(n+1)`
-/

namespace A276039.P1806649545925434271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032917 (n + 1) + (A284963 (n + 1) - A032834 (n + 1))

end

end A276039.P1806649545925434271

namespace A276039

/-- `A032917(n+1)+A284963(n+1)-A032834(n+1)` -/
def P1806649545925434271.Spec : Prop :=
  ∀ n, P1806649545925434271.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1806649545925434271.correct : P1806649545925434271.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P1806649545925434271.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A032834, A032834.P5670912099542955886.a, A032917, A032917.P11895141288278399977.a, A284963, A284963.P4374081168494453790.a, A032810, A032810.P1971984483397515625.a, A032822, A032822.P12745688592124505838.a, A256077, A256077.P10462771814391243740.a, A284921, A284921.P2849752813632733205.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A007931, A007931.P11150484303351267694.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A276037, A276037.P5174679337069307622.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P17940205492888577615

`A032822(n+1)+A284922(n+1)-A072961(n+1)`
-/

namespace A276039.P17940205492888577615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032822 (n + 1) + (A284922 (n + 1) - A072961 (n + 1))

end

end A276039.P17940205492888577615

namespace A276039

/-- `A032822(n+1)+A284922(n+1)-A072961(n+1)` -/
def P17940205492888577615.Spec : Prop :=
  ∀ n, P17940205492888577615.a n = A276039 (n + 1)

end A276039

/-! ## A276039.P14148025685491752347

`A032822(n+1)+A213084(n+1)-A276037(n+1)`
-/

namespace A276039.P14148025685491752347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032822 (n + 1) + (A213084 (n + 1) - A276037 (n + 1))

end

end A276039.P14148025685491752347

namespace A276039

/-- `A032822(n+1)+A213084(n+1)-A276037(n+1)` -/
def P14148025685491752347.Spec : Prop :=
  ∀ n, P14148025685491752347.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14148025685491752347.correct : P14148025685491752347.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P14148025685491752347.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A032822, A032822.P12745688592124505838.a, A213084, A213084.P14711165535100242223.a, A276037, A276037.P5174679337069307622.a, A007931, A007931.P11150484303351267694.a, A032917, A032917.P11895141288278399977.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A284921, A284921.P2849752813632733205.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P3037207374920354381

`A032822(n+1)+A284972(n+1)-A256290(n+1)`
-/

namespace A276039.P3037207374920354381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032822 (n + 1) + (A284972 (n + 1) - A256290 (n + 1))

end

end A276039.P3037207374920354381

namespace A276039

/-- `A032822(n+1)+A284972(n+1)-A256290(n+1)` -/
def P3037207374920354381.Spec : Prop :=
  ∀ n, P3037207374920354381.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3037207374920354381.correct : P3037207374920354381.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P3037207374920354381.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A032822, A032822.P12745688592124505838.a, A256290, A256290.P13901619738662344296.a, A284972, A284972.P12271334001359959470.a, A007931, A007931.P11150484303351267694.a, A032834, A032834.P5670912099542955886.a, A256077, A256077.P10462771814391243740.a, A284920, A284920.P6534539382753776379.a, A284963, A284963.P4374081168494453790.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, A032810, A032810.P1971984483397515625.a, A276037, A276037.P5174679337069307622.a, A284921, A284921.P2849752813632733205.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P16798608153517067858

`A276037(n+1)+A284293(n+1)-A032822(n+1)`
-/

namespace A276039.P16798608153517067858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276037 (n + 1) + (A284293 (n + 1) - A032822 (n + 1))

end

end A276039.P16798608153517067858

namespace A276039

/-- `A276037(n+1)+A284293(n+1)-A032822(n+1)` -/
def P16798608153517067858.Spec : Prop :=
  ∀ n, P16798608153517067858.a n = A276039 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16798608153517067858.correct : P16798608153517067858.Spec := by
  intro n
  simp only [A276039, Nat.add_sub_cancel, A276039.P16798608153517067858.a, A276039.P8919672290101557242.f1, A276039.P8919672290101557242.a, A032822, A032822.P12745688592124505838.a, A276037, A276037.P5174679337069307622.a, A284293, A284293.P8749601508240608206.f1, A284293.P8749601508240608206.a, A007931, A007931.P11150484303351267694.a, A284963, A284963.P4374081168494453790.a, A256077, A256077.P10462771814391243740.a, A284921, A284921.P2849752813632733205.a, A000523, A000523.P3314682526375882520.a, A002275, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276039

/-! ## A276039.P18156868511047541705

`A032917(n+1)+A284964(n+1)-A284379(n+1)`
-/

namespace A276039.P18156868511047541705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032917 (n + 1) + (A284964 (n + 1) - A284379 (n + 1))

end

end A276039.P18156868511047541705

namespace A276039

/-- `A032917(n+1)+A284964(n+1)-A284379(n+1)` -/
def P18156868511047541705.Spec : Prop :=
  ∀ n, P18156868511047541705.a n = A276039 (n + 1)

end A276039

/-!
# A276040: Least k such that n^n divides phi(k^k) (k > 0).

The programs for A276040, there is no canonical definition to state claims against.
-/

/-! ## A276040.P1355950404020103322

`C(A117657(2*(n+1)), A161974(A340518(n+1)))`
-/

namespace A276040.P1355950404020103322
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A117657 (2 * (n + 1))).toNat (A161974 (A340518 (n + 1)).toNat).toNat

end

end A276040.P1355950404020103322

/-! ## A276040.P1075719347914589260

`A020639(A120963(n))*A117656(n+1)`
-/

namespace A276040.P1075719347914589260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A120963 n).toNat * A117656 (n + 1)

end

end A276040.P1075719347914589260

/-! ## A276040.P14601152150220658820

`A020639(A336662(n))*A117656(n+1)`
-/

namespace A276040.P14601152150220658820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A336662 n).toNat * A117656 (n + 1)

end

end A276040.P14601152150220658820

/-! ## A276040.P6346540345917884107

`A020639(A093968(n+1))*A117656(n+1)`
-/

namespace A276040.P6346540345917884107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A093968 (n + 1)).toNat * A117656 (n + 1)

end

end A276040.P6346540345917884107

/-!
# A276041: Exponential convolution of odd numbers (A005408) with themselves.

The programs for A276041, the canonical program `A276041.P16318605907472583512` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276041 has offset 0).

The definition of A276041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276041.P16318605907472583512

`2^n*(n²+n+1)`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276041

/-- `2^n*(n²+n+1)` -/
def P16318605907472583512.Spec : Prop :=
  ∀ n, (P16318605907472583512.a n : ℤ) = A276041 n

theorem P16318605907472583512.correct : P16318605907472583512.Spec := by
  intro n
  simp only [A276041]

end A276041

/-! ## A276041.P12408582499533527596

`ogf((1+4x^2)/(1-6x+12x^2-8x^3))`
-/

namespace A276041.P12408582499533527596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 4] [1, -6, 12, -8] n

end

end A276041.P12408582499533527596

namespace A276041

/-- `ogf((1+4x^2)/(1-6x+12x^2-8x^3))` -/
def P12408582499533527596.Spec : Prop :=
  ∀ n, P12408582499533527596.a n = A276041 n

/-- Found by the tactic `generating_function`. -/
theorem P12408582499533527596.correct : P12408582499533527596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A276041, Nat.add_sub_cancel, A276041.P12408582499533527596.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A276041

/-! ## A276041.P13829591814842778576

`6*a(n-1)-12*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=6, a(2)=28`
-/

namespace A276041.P13829591814842778576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 28] fun n a =>
  6 * a (n - 1) - 12 * a (n - 2) + 8 * a (n - 3)

end

end A276041.P13829591814842778576

namespace A276041

/-- `6*a(n-1)-12*a(n-2)+8*a(n-3)` -/
def P13829591814842778576.Spec : Prop :=
  ∀ n, P13829591814842778576.a n = A276041 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13829591814842778576.correct : P13829591814842778576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A276041, Nat.add_sub_cancel, A276041.P13829591814842778576.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A276041, Nat.add_sub_cancel, A276041.P13829591814842778576.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A276041

/-! ## A276041.P17491651791973228951

`∑{#}[2, 2^n*n^#]`
-/

namespace A276041.P17491651791973228951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ n * n ^ k

end

end A276041.P17491651791973228951

namespace A276041

/-- `∑{#}[2, 2^n*n^#]` -/
def P17491651791973228951.Spec : Prop :=
  ∀ n, (P17491651791973228951.a n : ℤ) = A276041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17491651791973228951.correct : P17491651791973228951.Spec := by
  sequence_tactic Tactics.keepers_merged [A276041] [A276041.P17491651791973228951.f1, A276041.P17491651791973228951.a, A276041.P16318605907472583512.a] []

end A276041

/-! ## A276041.P3079562028220319081

`lcm(1+2*∑[n], 2^n)`
-/

namespace A276041.P3079562028220319081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + 2 * (∑ j ∈ Finset.range (n + 1), f1 j)) (2 ^ n)

end

end A276041.P3079562028220319081

namespace A276041

/-- `lcm(1+2*∑[n], 2^n)` -/
def P3079562028220319081.Spec : Prop :=
  ∀ n, (P3079562028220319081.a n : ℤ) = A276041 n

end A276041

/-! ## A276041.P666661538966916967

`xor(1, 2*∑[n])*2^n`
-/

namespace A276041.P666661538966916967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * (∑ j ∈ Finset.range (n + 1), f1 j)) * 2 ^ n

end

end A276041.P666661538966916967

namespace A276041

/-- `xor(1, 2*∑[n])*2^n` -/
def P666661538966916967.Spec : Prop :=
  ∀ n, (P666661538966916967.a n : ℤ) = A276041 n

end A276041

/-! ## A276041.P10410233362871668832

`2*(a(n-1)+n*2^n)` with `a(0)=1`
-/

namespace A276041.P10410233362871668832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + n * 2 ^ n)

end

end A276041.P10410233362871668832

namespace A276041

/-- `2*(a(n-1)+n*2^n)` -/
def P10410233362871668832.Spec : Prop :=
  ∀ n, (P10410233362871668832.a n : ℤ) = A276041 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10410233362871668832.correct : P10410233362871668832.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A276041, Nat.add_sub_cancel, A276041.P10410233362871668832.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A276041, Nat.add_sub_cancel, A276041.P10410233362871668832.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A276041

/-! ## A276041.P18015949540944249844

`or(2^n*or(1, ∑[2*n]), 2^n)`
-/

namespace A276041.P18015949540944249844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 ^ n * Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)) (2 ^ n)

end

end A276041.P18015949540944249844

namespace A276041

/-- `or(2^n*or(1, ∑[2*n]), 2^n)` -/
def P18015949540944249844.Spec : Prop :=
  ∀ n, (P18015949540944249844.a n : ℤ) = A276041 n

end A276041

/-! ## A276041.P1656659426868783309

`2^n+C(n+1, 2)*2^(n+1)`
-/

namespace A276041.P1656659426868783309
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + Nat.choose (n + 1) 2 * 2 ^ (n + 1)

end

end A276041.P1656659426868783309

namespace A276041

/-- `2^n+C(n+1, 2)*2^(n+1)` -/
def P1656659426868783309.Spec : Prop :=
  ∀ n, (P1656659426868783309.a n : ℤ) = A276041 n

/-- Found by the tactic `unfold_references`. -/
theorem P1656659426868783309.correct : P1656659426868783309.Spec := by
  intro n
  simp only [A276041, Nat.add_sub_cancel, A276041.P1656659426868783309.a, A276041.P16318605907472583512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276041

/-! ## A276041.P11279109876830159178

`A100381(n+1)+2^n`
-/

namespace A276041.P11279109876830159178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100381 (n + 1) + (2 ^ n : ℤ)

end

end A276041.P11279109876830159178

namespace A276041

/-- `A100381(n+1)+2^n` -/
def P11279109876830159178.Spec : Prop :=
  ∀ n, P11279109876830159178.a n = A276041 n

/-- Found by the tactic `unfold_references`. -/
theorem P11279109876830159178.correct : P11279109876830159178.Spec := by
  intro n
  simp only [A276041, Nat.add_sub_cancel, A276041.P11279109876830159178.a, A276041.P16318605907472583512.a, A100381, A100381.P11000662029855507408.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276041

/-! ## A276041.P9510925844953600713

`A052481(n+1)-2^n`
-/

namespace A276041.P9510925844953600713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052481 (n + 1) - (2 ^ n : ℤ)

end

end A276041.P9510925844953600713

namespace A276041

/-- `A052481(n+1)-2^n` -/
def P9510925844953600713.Spec : Prop :=
  ∀ n, P9510925844953600713.a n = A276041 n

/-- Found by the tactic `unfold_references`. -/
theorem P9510925844953600713.correct : P9510925844953600713.Spec := by
  intro n
  simp only [A276041, Nat.add_sub_cancel, A276041.P9510925844953600713.a, A276041.P16318605907472583512.a, A052481, A052481.P12009171480250880183.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276041

/-! ## A276041.P1830399219174426615

`∑[((n+1)²+n)*A011782(n)]`
-/

namespace A276041.P1830399219174426615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + n : ℤ) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276041.P1830399219174426615

namespace A276041

/-- `∑[((n+1)²+n)*A011782(n)]` -/
def P1830399219174426615.Spec : Prop :=
  ∀ n, P1830399219174426615.a n = A276041 n

end A276041

/-! ## A276041.P17850868188776165208

`2^n+(n+1)*2*A001787(n)`
-/

namespace A276041.P17850868188776165208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (n + 1 : ℤ) * (2 * A001787 n)

end

end A276041.P17850868188776165208

namespace A276041

/-- `2^n+(n+1)*2*A001787(n)` -/
def P17850868188776165208.Spec : Prop :=
  ∀ n, P17850868188776165208.a n = A276041 n

end A276041

/-! ## A276041.P17075697884010449136

`∑[∑[A001793(n+1)]]-(2^n-1)`
-/

namespace A276041.P17075697884010449136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001793 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((2 ^ n : ℤ) - 1)

end

end A276041.P17075697884010449136

namespace A276041

/-- `∑[∑[A001793(n+1)]]-(2^n-1)` -/
def P17075697884010449136.Spec : Prop :=
  ∀ n, P17075697884010449136.a n = A276041 n

end A276041

/-! ## A276041.P16964704266244921613

`A128796(n)+A014480(n)`
-/

namespace A276041.P16964704266244921613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128796 n + A014480 n

end

end A276041.P16964704266244921613

namespace A276041

/-- `A128796(n)+A014480(n)` -/
def P16964704266244921613.Spec : Prop :=
  ∀ n, P16964704266244921613.a n = A276041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16964704266244921613.correct : P16964704266244921613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276041] [A276041.P16964704266244921613.a, A276041.P16318605907472583512.a] [A014480, A014480.P10023141099273982588.a, A128796, A128796.P2345555735138113176.a]

end A276041

/-! ## A276041.P14634880330490760641

`A196508(n)+A048497(n)`
-/

namespace A276041.P14634880330490760641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196508 n + A048497 n

end

end A276041.P14634880330490760641

namespace A276041

/-- `A196508(n)+A048497(n)` -/
def P14634880330490760641.Spec : Prop :=
  ∀ n, P14634880330490760641.a n = A276041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14634880330490760641.correct : P14634880330490760641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276041] [A276041.P14634880330490760641.a, A276041.P16318605907472583512.a] [A048497, A048497.P101763577909907180.a, A196508, A196508.P5950256969241296671.a]

end A276041

/-! ## A276041.P7803077196338999273

`A248917(n)+A087323(n)`
-/

namespace A276041.P7803077196338999273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248917 n + A087323 n

end

end A276041.P7803077196338999273

namespace A276041

/-- `A248917(n)+A087323(n)` -/
def P7803077196338999273.Spec : Prop :=
  ∀ n, P7803077196338999273.a n = A276041 n

/-- Found by the tactic `unfold_references`. -/
theorem P7803077196338999273.correct : P7803077196338999273.Spec := by
  intro n
  simp only [A276041, Nat.add_sub_cancel, A276041.P7803077196338999273.a, A276041.P16318605907472583512.a, A087323, A087323.P14968093904984587548.a, A248917, A248917.P11121051063052159615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276041

/-! ## A276041.P17237933429650823160

`A295288(n)+A084899(n)`
-/

namespace A276041.P17237933429650823160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295288 n + A084899 n

end

end A276041.P17237933429650823160

namespace A276041

/-- `A295288(n)+A084899(n)` -/
def P17237933429650823160.Spec : Prop :=
  ∀ n, P17237933429650823160.a n = A276041 n

end A276041

/-! ## A276041.P16295121323083408764

`A014477(n)-A036289(n)`
-/

namespace A276041.P16295121323083408764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014477 n - A036289 n

end

end A276041.P16295121323083408764

namespace A276041

/-- `A014477(n)-A036289(n)` -/
def P16295121323083408764.Spec : Prop :=
  ∀ n, P16295121323083408764.a n = A276041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16295121323083408764.correct : P16295121323083408764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276041] [A276041.P16295121323083408764.a, A276041.P16318605907472583512.a] [A014477, A014477.P15801602020113746063.a, A036289, A036289.P13525419631139213940.a]

end A276041

/-! ## A276041.P5845348993201806487

`A055580(n)-A000225(n)`
-/

namespace A276041.P5845348993201806487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055580 n - A000225 n

end

end A276041.P5845348993201806487

namespace A276041

/-- `A055580(n)-A000225(n)` -/
def P5845348993201806487.Spec : Prop :=
  ∀ n, P5845348993201806487.a n = A276041 n

/-- Found by the tactic `unfold_references`. -/
theorem P5845348993201806487.correct : P5845348993201806487.Spec := by
  intro n
  simp only [A276041, Nat.add_sub_cancel, A276041.P5845348993201806487.a, A276041.P16318605907472583512.a, A000225, A000225.P6535533121115206393.a, A055580, A055580.P7902495367089633892.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A276041

/-!
# A276042: Exponential convolution of central polygonal numbers (A000124) with themselves.

The programs for A276042, the canonical program `A276042.P3030039750749181331` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276042 has offset 0).

The definition of A276042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276042.P3030039750749181331

`2^(n-6)*(n^4+2*n^3+19*n²+42*n+64)`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276042

/-- `2^(n-6)*(n^4+2*n^3+19*n²+42*n+64)` -/
def P3030039750749181331.Spec : Prop :=
  ∀ n, P3030039750749181331.a n = (A276042 n : ℚ)

end A276042

/-! ## A276042.P5598604384447601839

`ogf((1-6x+16x^2-18x^3+10x^4)/(1-10x+40x^2-80x^3+80x^4-32x^5))`
-/

namespace A276042.P5598604384447601839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 16, -18, 10] [1, -10, 40, -80, 80, -32] n

end

end A276042.P5598604384447601839

namespace A276042

/-- `ogf((1-6x+16x^2-18x^3+10x^4)/(1-10x+40x^2-80x^3+80x^4-32x^5))` -/
def P5598604384447601839.Spec : Prop :=
  ∀ n, P5598604384447601839.a n = A276042 n

end A276042

/-! ## A276042.P7219081765756024963

`A384243(n)+A383778(n+1)`
-/

namespace A276042.P7219081765756024963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384243 n + A383778 (n + 1)

end

end A276042.P7219081765756024963

namespace A276042

/-- `A384243(n)+A383778(n+1)` -/
def P7219081765756024963.Spec : Prop :=
  ∀ n, P7219081765756024963.a n = A276042 n

end A276042

/-! ## A276042.P17298323684552027475

`∑{#}[n, C(n, #)*A385689(#)]`
-/

namespace A276042.P17298323684552027475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A385689 k

end

end A276042.P17298323684552027475

namespace A276042

/-- `∑{#}[n, C(n, #)*A385689(#)]` -/
def P17298323684552027475.Spec : Prop :=
  ∀ n, P17298323684552027475.a n = A276042 n

end A276042

/-!
# A276043: Least k such that n divides d(sigma(k)) (d = A000005).

The programs for A276043, there is no canonical definition to state claims against.
-/

/-! ## A276043.P1239718006996920316

`A000374(A035513(n+1)*A058389(n))`
-/

namespace A276043.P1239718006996920316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000374 (A035513 (n + 1) * A058389 n).toNat

end

end A276043.P1239718006996920316

/-! ## A276043.P1701046693005390510

`A365543(lcm(A008619(n), A334774(n+1)))`
-/

namespace A276043.P1701046693005390510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365543 (Int.lcm (A008619 n) (A334774 (n + 1)))

end

end A276043.P1701046693005390510

/-! ## A276043.P11936590640309146975

`A220906(3*n+4)*A353843(A000079(n))`
-/

namespace A276043.P11936590640309146975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220906 (3 * n + 4) * A353843 (A000079 n).toNat

end

end A276043.P11936590640309146975

/-!
# A276044: Least k such that phi(k) has exactly n divisors.

The programs for A276044, there is no canonical definition to state claims against.
-/

/-! ## A276044.P12384524748914567244

`fo[A062821(n+1)-1]+1`
-/

namespace A276044.P12384524748914567244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062821 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A276044.P12384524748914567244

/-!
# A276045: Primes p such that d(p*(2p+1)) = 8 where d(n) is the number of divisors of n (A000005).

The programs for A276045, there is no canonical definition to state claims against.
-/

/-! ## A276045.P10336950055954827318

`∪[A123921(n+1), A234095(n+1)]`
-/

namespace A276045.P10336950055954827318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123921 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A276045.P10336950055954827318

/-! ## A276045.P14979458988998396880

`∪[A182348(n+1), A234095(n+1)]`
-/

namespace A276045.P14979458988998396880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A276045.P14979458988998396880

/-! ## A276045.P17287622100354942476

`record[A006530(A039832(1+n))]`
-/

namespace A276045.P17287622100354942476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A039832 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P17287622100354942476

/-! ## A276045.P10211618881084004333

`eq[n, A006530(2*(n+2)-A000005(2*n+1))]`
-/

namespace A276045.P10211618881084004333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 ((2 * (n + 2) : ℤ) - A000005 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276045.P10211618881084004333

/-! ## A276045.P14180665323783189242

`record[A006530(A005237(n+2))]`
-/

namespace A276045.P14180665323783189242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A005237 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P14180665323783189242

/-! ## A276045.P15862147711183421162

`record[A318518(A039832(n+1))]`
-/

namespace A276045.P15862147711183421162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318518 (A039832 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P15862147711183421162

/-! ## A276045.P14004190221526896596

`record[A006530(A140128(n+4))]`
-/

namespace A276045.P14004190221526896596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A140128 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P14004190221526896596

/-! ## A276045.P7460998286333452976

`p?[n*A049820(A000005(2*n+1))]`
-/

namespace A276045.P7460998286333452976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A049820 (A000005 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276045.P7460998286333452976

/-! ## A276045.P5628833350124405255

`p?[eq[4, A000005(2*n+1)]]`
-/

namespace A276045.P5628833350124405255
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A276045.P5628833350124405255

/-! ## A276045.P17820505756423803526

`record[A006530(eq[4, A000005(2*n+1)])]`
-/

namespace A276045.P17820505756423803526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P17820505756423803526

/-! ## A276045.P6884481473518509394

`record[A020639(eq[4, A000005(2*n+1)])]`
-/

namespace A276045.P6884481473518509394
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P6884481473518509394

/-! ## A276045.P10003188576519968859

`p?[n*A213181(A329385(2*n+1))]`
-/

namespace A276045.P10003188576519968859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A213181 (A329385 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276045.P10003188576519968859

/-! ## A276045.P12128938172817432450

`p?[eq[4, A099774(n+1)]]`
-/

namespace A276045.P12128938172817432450
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099774 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A276045.P12128938172817432450

/-! ## A276045.P10776225396812245432

`p?[n*(A193773(n)-1)]`
-/

namespace A276045.P10776225396812245432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A193773 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276045.P10776225396812245432

/-! ## A276045.P11675779162870238187

`eq[A005127(n), A359290(n+1)]`
-/

namespace A276045.P11675779162870238187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005127 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276045.P11675779162870238187

/-! ## A276045.P12137858830664238700

`eq[A005128(n), A359290(n+1)]`
-/

namespace A276045.P12137858830664238700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276045.P12137858830664238700

/-! ## A276045.P9943173575863777168

`eq[A062830(n), A359290(n+1)]`
-/

namespace A276045.P9943173575863777168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276045.P9943173575863777168

/-! ## A276045.P724664278245122789

`eq[A322366(n), A359290(n+1)]`
-/

namespace A276045.P724664278245122789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322366 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276045.P724664278245122789

/-! ## A276045.P863006153579803300

`eq[A341982(n+2), A359290(n+1)]`
-/

namespace A276045.P863006153579803300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341982 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359290 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276045.P863006153579803300

/-! ## A276045.P15629108449988811015

`record[A014963(eq[4, A000005(2*n+1)])]`
-/

namespace A276045.P15629108449988811015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276045.P15629108449988811015

/-!
# A276047: Numbers k such that 4*10^k + 21 is prime.

The programs for A276047, there is no canonical definition to state claims against.
-/

/-! ## A276047.P16224845518422445730

`record[A253889(A344607(2*n))%A001358(n+3)]`
-/

namespace A276047.P16224845518422445730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A253889 (A344607 (2 * n)).toNat) (A001358 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276047.P16224845518422445730

/-!
# A276048: Sequence associated with the functional equation of the Riemann zeta zero spectrum (see formulas).

The programs for A276048, there is no canonical definition to state claims against.
-/

/-! ## A276048.P852948338981530326

`A020500(n+1)^A049559(n+1)`
-/

namespace A276048.P852948338981530326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020500 (n + 1) : ℚ) ^ (A049559 (n + 1) : ℤ)

end

end A276048.P852948338981530326

/-! ## A276048.P15674465460419034496

`A020500(n+1)^A076512(n+1)`
-/

namespace A276048.P15674465460419034496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020500 (n + 1) : ℚ) ^ (A076512 (n + 1) : ℤ)

end

end A276048.P15674465460419034496

/-! ## A276048.P10867404228170639764

`A020500(n+1)^A173557(n+1)`
-/

namespace A276048.P10867404228170639764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020500 (n + 1) : ℚ) ^ (A173557 (n + 1) : ℤ)

end

end A276048.P10867404228170639764

/-! ## A276048.P12060246355557861346

`ceil(2*n*∏{p}[n+1, #/(2*n)])^A000010(A014963(n+1))`
-/

namespace A276048.P12060246355557861346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(2 * n : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (2 * n : ℚ))⌉ : ℚ) ^ (A000010 (A014963 (n + 1)).toNat : ℤ)

end

end A276048.P12060246355557861346

/-! ## A276048.P15010771435119931201

`ceil(2*n*∏{p}[n+1, #/(2*n)])^A000010(A111089(n+1))`
-/

namespace A276048.P15010771435119931201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(2 * n : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (2 * n : ℚ))⌉ : ℚ) ^ (A000010 (A111089 (n + 1)).toNat : ℤ)

end

end A276048.P15010771435119931201

/-!
# A276049: Isolated deficient numbers that are prime.

The programs for A276049, the canonical program `A276049.P10431965570969386100` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276049 has offset 1).

The definition of A276049 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2649 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276049.P11328485489948350240

`p?[A274849(n+1)]`
-/

namespace A276049.P11328485489948350240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A276049.P11328485489948350240

namespace A276049

/-- `p?[A274849(n+1)]` -/
def P11328485489948350240.Spec : Prop :=
  ∀ n, P11328485489948350240.a n = A276049 (n + 1)

end A276049

/-! ## A276049.P7679540983535953515

`∩[A060254(n+1), A274849(n+1)]`
-/

namespace A276049.P7679540983535953515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P7679540983535953515

namespace A276049

/-- `∩[A060254(n+1), A274849(n+1)]` -/
def P7679540983535953515.Spec : Prop :=
  ∀ n, (P7679540983535953515.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P9107829064225191961

`∩[A034849(n+1), A274849(n+1)]`
-/

namespace A276049.P9107829064225191961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P9107829064225191961

namespace A276049

/-- `∩[A034849(n+1), A274849(n+1)]` -/
def P9107829064225191961.Spec : Prop :=
  ∀ n, (P9107829064225191961.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P3563345103901428282

`∩[A000040(n+1), A274849(n+1)]`
-/

namespace A276049.P3563345103901428282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P3563345103901428282

namespace A276049

/-- `∩[A000040(n+1), A274849(n+1)]` -/
def P3563345103901428282.Spec : Prop :=
  ∀ n, (P3563345103901428282.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P12550200622229791738

`∩[A004139(n+1), A274849(n+1)]`
-/

namespace A276049.P12550200622229791738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P12550200622229791738

namespace A276049

/-- `∩[A004139(n+1), A274849(n+1)]` -/
def P12550200622229791738.Spec : Prop :=
  ∀ n, (P12550200622229791738.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P10072749620894576113

`∩[A006005(n+1), A274849(n+1)]`
-/

namespace A276049.P10072749620894576113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P10072749620894576113

namespace A276049

/-- `∩[A006005(n+1), A274849(n+1)]` -/
def P10072749620894576113.Spec : Prop :=
  ∀ n, (P10072749620894576113.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P9755335063843581721

`∩[A045319(n+1), A274849(n+1)]`
-/

namespace A276049.P9755335063843581721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P9755335063843581721

namespace A276049

/-- `∩[A045319(n+1), A274849(n+1)]` -/
def P9755335063843581721.Spec : Prop :=
  ∀ n, (P9755335063843581721.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P3588223845911561650

`∩[A045344(n+1), A274849(n+1)]`
-/

namespace A276049.P3588223845911561650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P3588223845911561650

namespace A276049

/-- `∩[A045344(n+1), A274849(n+1)]` -/
def P3588223845911561650.Spec : Prop :=
  ∀ n, (P3588223845911561650.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P12266391760112519359

`∩[A093515(n+1), A274849(n+1)]`
-/

namespace A276049.P12266391760112519359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P12266391760112519359

namespace A276049

/-- `∩[A093515(n+1), A274849(n+1)]` -/
def P12266391760112519359.Spec : Prop :=
  ∀ n, (P12266391760112519359.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P17792727634286553448

`∩[A008578(n+1), A274849(n+1)]`
-/

namespace A276049.P17792727634286553448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P17792727634286553448

namespace A276049

/-- `∩[A008578(n+1), A274849(n+1)]` -/
def P17792727634286553448.Spec : Prop :=
  ∀ n, (P17792727634286553448.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P17923560832132066664

`∩[A033946(n+1), A274849(n+1)]`
-/

namespace A276049.P17923560832132066664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P17923560832132066664

namespace A276049

/-- `∩[A033946(n+1), A274849(n+1)]` -/
def P17923560832132066664.Spec : Prop :=
  ∀ n, (P17923560832132066664.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P8209406471747130817

`∩[A046022(n+1), A274849(n+1)]`
-/

namespace A276049.P8209406471747130817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P8209406471747130817

namespace A276049

/-- `∩[A046022(n+1), A274849(n+1)]` -/
def P8209406471747130817.Spec : Prop :=
  ∀ n, (P8209406471747130817.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P14422656894928470542

`filter[A274849(n+1), A010051(#)]`
-/

namespace A276049.P14422656894928470542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A276049.P14422656894928470542

namespace A276049

/-- `filter[A274849(n+1), A010051(#)]` -/
def P14422656894928470542.Spec : Prop :=
  ∀ n, P14422656894928470542.a n = A276049 (n + 1)

end A276049

/-! ## A276049.P10431965570969386100

`p?[(n+1)*A294936(n-A294936(n+2)+1)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A276049

/-- `p?[(n+1)*A294936(n-A294936(n+2)+1)]` -/
def P10431965570969386100.Spec : Prop :=
  ∀ n, P10431965570969386100.a n = A276049 (n + 1)

theorem P10431965570969386100.correct : P10431965570969386100.Spec := by
  intro n
  simp only [A276049, Nat.add_sub_cancel]

end A276049

/-! ## A276049.P1103174588367622152

`filter[A274849(n+1), A323152(#)]`
-/

namespace A276049.P1103174588367622152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A276049.P1103174588367622152

namespace A276049

/-- `filter[A274849(n+1), A323152(#)]` -/
def P1103174588367622152.Spec : Prop :=
  ∀ n, P1103174588367622152.a n = A276049 (n + 1)

end A276049

/-! ## A276049.P3360357936836942384

`filter[A274849(n+1), A323153(#)]`
-/

namespace A276049.P3360357936836942384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A276049.P3360357936836942384

namespace A276049

/-- `filter[A274849(n+1), A323153(#)]` -/
def P3360357936836942384.Spec : Prop :=
  ∀ n, P3360357936836942384.a n = A276049 (n + 1)

end A276049

/-! ## A276049.P3139124449404696278

`filter[A274849(n+1), A327861(#)]`
-/

namespace A276049.P3139124449404696278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A276049.P3139124449404696278

namespace A276049

/-- `filter[A274849(n+1), A327861(#)]` -/
def P3139124449404696278.Spec : Prop :=
  ∀ n, P3139124449404696278.a n = A276049 (n + 1)

end A276049

/-! ## A276049.P13744170532650840355

`∩[A001751(n+1), A274849(n+1)]`
-/

namespace A276049.P13744170532650840355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001751 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P13744170532650840355

namespace A276049

/-- `∩[A001751(n+1), A274849(n+1)]` -/
def P13744170532650840355.Spec : Prop :=
  ∀ n, (P13744170532650840355.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P14593835342276824082

`∩[A085118(n+1), A274849(n+1)]`
-/

namespace A276049.P14593835342276824082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P14593835342276824082

namespace A276049

/-- `∩[A085118(n+1), A274849(n+1)]` -/
def P14593835342276824082.Spec : Prop :=
  ∀ n, (P14593835342276824082.a n : ℤ) = A276049 (n + 1)

end A276049

/-! ## A276049.P3104413055444826941

`∩[A066522(n+1), A274849(n+1)]`
-/

namespace A276049.P3104413055444826941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276049.P3104413055444826941

namespace A276049

/-- `∩[A066522(n+1), A274849(n+1)]` -/
def P3104413055444826941.Spec : Prop :=
  ∀ n, (P3104413055444826941.a n : ℤ) = A276049 (n + 1)

end A276049

/-!
# A276050: Isolated deficient numbers that are composite.

The programs for A276050, there is no canonical definition to state claims against.
-/

/-! ## A276050.P4598829443769848170

`filter[A274849(n+1), A005171(#)]`
-/

namespace A276050.P4598829443769848170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A276050.P4598829443769848170

/-! ## A276050.P6181546451525249917

`filter[A274849(1+n), A066247(#)]`
-/

namespace A276050.P6181546451525249917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A276050.P6181546451525249917

/-! ## A276050.P13592575070985531939

`filter[A274849(1+n), A202238(#)]`
-/

namespace A276050.P13592575070985531939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A276050.P13592575070985531939

/-! ## A276050.P13338578062623968139

`filter[A274849(n+1), A292438(#)]`
-/

namespace A276050.P13338578062623968139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A276050.P13338578062623968139

/-! ## A276050.P15410624084691589521

`filter[A274849(n+1), A323162(#)]`
-/

namespace A276050.P15410624084691589521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A276050.P15410624084691589521

/-! ## A276050.P10949361046568395178

`∩[A151740(n+1), A274849(n+1)]`
-/

namespace A276050.P10949361046568395178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P10949361046568395178

/-! ## A276050.P13495141945601504529

`∩[A167611(n+1), A274849(n+1)]`
-/

namespace A276050.P13495141945601504529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P13495141945601504529

/-! ## A276050.P1084845609336092286

`∩[A067800(n+1), A274849(n+1)]`
-/

namespace A276050.P1084845609336092286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P1084845609336092286

/-! ## A276050.P7827847462662866498

`∩[A067887(n+1), A274849(n+1)]`
-/

namespace A276050.P7827847462662866498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P7827847462662866498

/-! ## A276050.P1753268253542892797

`∩[A071904(n+1), A274849(n+1)]`
-/

namespace A276050.P1753268253542892797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071904 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P1753268253542892797

/-! ## A276050.P9459056993044187923

`∩[A274849(n+1), A333039(n+1)]`
-/

namespace A276050.P9459056993044187923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P9459056993044187923

/-! ## A276050.P1035725263126657486

`∩[A014076(n+1), A274849(n+1)]`
-/

namespace A276050.P1035725263126657486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P1035725263126657486

/-! ## A276050.P7288815310829601059

`∩[A270574(n+1), A274849(n+1)]`
-/

namespace A276050.P7288815310829601059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P7288815310829601059

/-! ## A276050.P11811080964297670362

`∩[A264828(n+1), A274849(n+1)]`
-/

namespace A276050.P11811080964297670362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P11811080964297670362

/-! ## A276050.P13392742932574422824

`∩[A078505(n+1), A274849(n+1)]`
-/

namespace A276050.P13392742932574422824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P13392742932574422824

/-! ## A276050.P3742761365426162406

`∩[A083247(n+1), A274849(n+1)]`
-/

namespace A276050.P3742761365426162406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083247 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P3742761365426162406

/-! ## A276050.P17302722561135240371

`∩[A109290(n+1), A274849(n+1)]`
-/

namespace A276050.P17302722561135240371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109290 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P17302722561135240371

/-! ## A276050.P11414730910961421595

`∩[A002808(n+1), A274849(n+1)]`
-/

namespace A276050.P11414730910961421595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P11414730910961421595

/-! ## A276050.P9978153093756167528

`∩[A018252(n+1), A274849(n+1)]`
-/

namespace A276050.P9978153093756167528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P9978153093756167528

/-! ## A276050.P16493698064386676390

`∩[A141468(n+1), A274849(n+1)]`
-/

namespace A276050.P16493698064386676390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A276050.P16493698064386676390

/-!
# A276051: a(n) is the number of top arches with length =1 for all semi meander solutions with n top arches.

The programs for A276051, there is no canonical definition to state claims against.
-/

/-! ## A276051.P17846390526174533808

`floor(3^(n-1))+1-A075120(2^n)`
-/

namespace A276051.P17846390526174533808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1 - A075120 (2 ^ n)

end

end A276051.P17846390526174533808

/-! ## A276051.P9785926512946092837

`floor(3^(n-1))-A008683(4^n+6^n+1)`
-/

namespace A276051.P9785926512946092837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A008683 (4 ^ n + (6 ^ n + 1))

end

end A276051.P9785926512946092837

/-! ## A276051.P3144267655630016093

`floor(3^(n-1))+1-A073610(floor(∑[5^n/3])+1)`
-/

namespace A276051.P3144267655630016093
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1 - A073610 (⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1).toNat

end

end A276051.P3144267655630016093

/-!
# A276052: Least k > 1 such that phi(k*n-1) = phi(k*n+1), or -1 if no such k exists.

The programs for A276052, there is no canonical definition to state claims against.
-/

/-! ## A276052.P17419115214971256628

`A105706(a(n-1))` with `a(0)=5, a(1)=4, a(2)=3, a(3)=2`
-/

namespace A276052.P17419115214971256628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 4, 3, 2] fun n a =>
  A105706 (a (n - 1)).toNat

end

end A276052.P17419115214971256628

/-! ## A276052.P15685912781913817010

`∑{d}[A057146(A282741(n)), #]-n+1`
-/

namespace A276052.P15685912781913817010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057146 (A282741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - (n : ℤ) + 1

end

end A276052.P15685912781913817010

/-!
# A276053: Triangle read by rows: T(n,k) is the number of compositions of n with parts in {1,2,4,6,8,10,...} and having asymmetry degree equal to k (n>=0; 0<=k<=floor(n/3)).

The programs for A276053, there is no canonical definition to state claims against.
-/

/-! ## A276053.P9062871418301658348

`A195082(A028304(n))+A049600(n)`
-/

namespace A276053.P9062871418301658348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195082 (A028304 n).toNat + A049600 n

end

end A276053.P9062871418301658348

/-!
# A276054: Sum of the asymmetry degrees of all compositions of n with parts in {1,2,4,6,8,10,...}.

The programs for A276054, there is no canonical definition to state claims against.
-/

/-! ## A276054.P13261825247925683835

`2*A292836(A008930(n))`
-/

namespace A276054.P13261825247925683835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A292836 (A008930 n).toNat

end

end A276054.P13261825247925683835

/-! ## A276054.P7151429778380515368

`A185173(A025049(n))-1`
-/

namespace A276054.P7151429778380515368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185173 (A025049 n).toNat - 1

end

end A276054.P7151429778380515368

/-! ## A276054.P6158163374498699733

`2*A007149(A284904(n))`
-/

namespace A276054.P6158163374498699733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007149 (A284904 n).toNat

end

end A276054.P6158163374498699733

/-! ## A276054.P12900803668287574698

`and(A014486(A062709(n)), A081156(n))`
-/

namespace A276054.P12900803668287574698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A014486 (A062709 n).toNat) (A081156 n)

end

end A276054.P12900803668287574698

/-! ## A276054.P5375785815754996682

`and(A043516(n+1), A185173(A025049(n)))`
-/

namespace A276054.P5375785815754996682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A043516 (n + 1)) (A185173 (A025049 n).toNat)

end

end A276054.P5375785815754996682

/-!
# A276055: Number of palindromic compositions of n with parts in {1,2,4,6,8,10,...}.

The programs for A276055, the canonical program `A276055.P8454000691251205862` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276055 has offset 0).

The definition of A276055 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 782 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276055.P8454000691251205862

`A006053(A052938(n+1))-A187065(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276055

/-- `A006053(A052938(n+1))-A187065(n)` -/
def P8454000691251205862.Spec : Prop :=
  ∀ n, P8454000691251205862.a n = A276055 n

theorem P8454000691251205862.correct : P8454000691251205862.Spec := by
  intro n
  simp only [A276055]

end A276055

/-! ## A276055.P4666010667854891860

`A187067(A014681(n+3))-A265755(n+1)`
-/

namespace A276055.P4666010667854891860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187067 (A014681 (n + 3)).toNat - A265755 (n + 1)

end

end A276055.P4666010667854891860

namespace A276055

/-- `A187067(A014681(n+3))-A265755(n+1)` -/
def P4666010667854891860.Spec : Prop :=
  ∀ n, P4666010667854891860.a n = A276055 n

end A276055

/-! ## A276055.P7198466195741266178

`A187067(abs(n-1)+1)+A006053(A179820(n))`
-/

namespace A276055.P7198466195741266178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187067 (|(n : ℤ) - 1| + 1).toNat + A006053 (A179820 n).toNat

end

end A276055.P7198466195741266178

namespace A276055

/-- `A187067(abs(n-1)+1)+A006053(A179820(n))` -/
def P7198466195741266178.Spec : Prop :=
  ∀ n, P7198466195741266178.a n = A276055 n

end A276055

/-! ## A276055.P11118373793866790980

`A265755(A014681(n+1))+A265755(A014681(n+3))`
-/

namespace A276055.P11118373793866790980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265755 (A014681 (n + 1)).toNat + A265755 (A014681 (n + 3)).toNat

end

end A276055.P11118373793866790980

namespace A276055

/-- `A265755(A014681(n+1))+A265755(A014681(n+3))` -/
def P11118373793866790980.Spec : Prop :=
  ∀ n, P11118373793866790980.a n = A276055 n

end A276055

/-! ## A276055.P4386769099607579670

`A276053(A001840(n))`
-/

namespace A276055.P4386769099607579670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276053 (A001840 n).toNat

end

end A276055.P4386769099607579670

namespace A276055

/-- `A276053(A001840(n))` -/
def P4386769099607579670.Spec : Prop :=
  ∀ n, P4386769099607579670.a n = A276055 n

end A276055

/-!
# A276056: Triangle read by rows: T(n,k) is the number of compositions of n with parts in {1,3} and having asymmetry degree equal to k, (n>=0; 0<=k<=floor(n/4)).

The programs for A276056, there is no canonical definition to state claims against.
-/

/-! ## A276056.P8702753546257827659

`A085029(A208539(n+1)+1)`
-/

namespace A276056.P8702753546257827659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085029 (A208539 (n + 1) + 1).toNat

end

end A276056.P8702753546257827659

/-! ## A276056.P4512549350797461152

`A050320(n+1)*A160093(A129912(n+1))`
-/

namespace A276056.P4512549350797461152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (n + 1) * A160093 (A129912 (n + 1)).toNat

end

end A276056.P4512549350797461152

/-! ## A276056.P3976502668117005167

`A055640(A129912(n+1))*A345926(n+1)`
-/

namespace A276056.P3976502668117005167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (A129912 (n + 1)).toNat * A345926 (n + 1)

end

end A276056.P3976502668117005167

/-! ## A276056.P11682555733454845684

`A081206(A187829(n+1))*A108514(A093803(n+1))`
-/

namespace A276056.P11682555733454845684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081206 (A187829 (n + 1)).toNat * A108514 (A093803 (n + 1)).toNat

end

end A276056.P11682555733454845684

/-! ## A276056.P5336223797405206328

`A081206(A187829(n+1))*A173557(A032742(n+1))`
-/

namespace A276056.P5336223797405206328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081206 (A187829 (n + 1)).toNat * A173557 (A032742 (n + 1)).toNat

end

end A276056.P5336223797405206328

/-!
# A276057: Sum of the asymmetry degrees of all compositions of n with parts in {1,3}.

The programs for A276057, there is no canonical definition to state claims against.
-/

/-! ## A276057.P12670229438240819698

`A156726(A191786(n))`
-/

namespace A276057.P12670229438240819698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156726 (A191786 n).toNat

end

end A276057.P12670229438240819698

/-! ## A276057.P4508340138351690341

`2*A006065(A211861(n))`
-/

namespace A276057.P4508340138351690341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006065 (A211861 n).toNat

end

end A276057.P4508340138351690341

/-! ## A276057.P10837043036005064370

`A357587(A000041(n))%A000041(n)`
-/

namespace A276057.P10837043036005064370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357587 (A000041 n).toNat) (A000041 n)

end

end A276057.P10837043036005064370

/-! ## A276057.P14119446306864599833

`and(A290325(A153417(n+1)), A327019(n))`
-/

namespace A276057.P14119446306864599833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290325 (A153417 (n + 1)).toNat) (A327019 n)

end

end A276057.P14119446306864599833

/-! ## A276057.P6525061867737591344

`and(A290325(A256103(2*(n+1))), A327019(n))`
-/

namespace A276057.P6525061867737591344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290325 (A256103 (2 * (n + 1))).toNat) (A327019 n)

end

end A276057.P6525061867737591344

/-!
# A276058: Triangle read by rows: T(n,k) is the number of compositions of n with parts in {3,4,5,6,...} and having asymmetry degree equal to k (n>=0; 0<=k<=floor(n/7)).

The programs for A276058, there is no canonical definition to state claims against.
-/

/-! ## A276058.P1888418413712498550

`or(A276060(n), A339861(A141539(3*(n+1))))`
-/

namespace A276058.P1888418413712498550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A276060 n) (A339861 (A141539 (3 * (n + 1))).toNat)

end

end A276058.P1888418413712498550

/-!
# A276059: Sum of the asymmetry degrees of all compositions of n with parts in {3,4,5,6, ...}.

The programs for A276059, there is no canonical definition to state claims against.
-/

/-! ## A276059.P10406836286864430666

`2*A259361(A275073(n))`
-/

namespace A276059.P10406836286864430666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A259361 (A275073 n).toNat

end

end A276059.P10406836286864430666

/-! ## A276059.P4207685195763418831

`A008611(A294564(n))-A008611(A294533(n))`
-/

namespace A276059.P4207685195763418831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A294564 n).toNat - A008611 (A294533 n).toNat

end

end A276059.P4207685195763418831

/-!
# A276060: Triangle read by rows: T(n,k) is the number of compositions of n into parts congruent to 1 mod 3 and having asymmetry degree equal to k (n>=0; 0<=k<=floor(n/5)).

The programs for A276060, there is no canonical definition to state claims against.
-/

/-! ## A276060.P11992667406540513510

`A265523(A187829(A276058(n)))`
-/

namespace A276060.P11992667406540513510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265523 (A187829 (A276058 n).toNat).toNat

end

end A276060.P11992667406540513510

/-! ## A276060.P14814638557172724351

`and(A139252(A276058(n)²), A276058(n))`
-/

namespace A276060.P14814638557172724351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A139252 (A276058 n ^ 2).toNat) (A276058 n)

end

end A276060.P14814638557172724351

/-!
# A276062: Triangle read by rows: T(n,k) is the number of compositions of n with parts in {1,4} and having asymmetry degree equal to k (n>=0; 0<=k<=floor(n/4)).

The programs for A276062, there is no canonical definition to state claims against.
-/

/-! ## A276062.P8532581826931516977

`A333749(A078510(2*n+1)^A333749(n+2))`
-/

namespace A276062.P8532581826931516977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333749 (SequenceMachineLib.roundAway ((A078510 (2 * n + 1) : ℚ) ^ (A333749 (n + 2) : ℤ))).toNat

end

end A276062.P8532581826931516977

/-! ## A276062.P9881912259405593947

`A048858(A167928(n)+A049723(n))`
-/

namespace A276062.P9881912259405593947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048858 (A167928 n + A049723 n).toNat

end

end A276062.P9881912259405593947

/-! ## A276062.P1095035277349236617

`gcd(A258565(A258566(n+1)), A258615(n+1))`
-/

namespace A276062.P1095035277349236617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A258565 (A258566 (n + 1)).toNat) (A258615 (n + 1))

end

end A276062.P1095035277349236617

/-!
# A276063: Sum of the asymmetry degrees of all compositions of n with parts in {1,4}.

The programs for A276063, there is no canonical definition to state claims against.
-/

/-! ## A276063.P15036658528989099813

`A156726(A280240(n)+1)`
-/

namespace A276063.P15036658528989099813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156726 (A280240 n + 1).toNat

end

end A276063.P15036658528989099813

/-!
# A276064: Triangle read by rows: T(n,k) is the number of compositions of n with parts in {1,5} and having asymmetry degree equal to k (n>=0; 0<=k<=floor(n/6)).

The programs for A276064, there is no canonical definition to state claims against.
-/

/-! ## A276064.P1472023929213794782

`p?[A048669(A045683(n))]-1`
-/

namespace A276064.P1472023929213794782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048669 (A045683 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A276064.P1472023929213794782

/-! ## A276064.P4680481931344591715

`A029578(p?[A048669(A045683(n))])`
-/

namespace A276064.P4680481931344591715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048669 (A045683 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A276064.P4680481931344591715

/-! ## A276064.P13144440424148779172

`A353755(A135530(n)+A000225(n))`
-/

namespace A276064.P13144440424148779172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353755 (A135530 n + A000225 n).toNat

end

end A276064.P13144440424148779172

/-! ## A276064.P10036767969308170865

`A001300(n)/A046951(A081668(n))`
-/

namespace A276064.P10036767969308170865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001300 n : ℚ) / (A046951 (A081668 n).toNat : ℚ)

end

end A276064.P10036767969308170865

/-! ## A276064.P8124550645340994233

`A001306(n)/A046951(A081668(n))`
-/

namespace A276064.P8124550645340994233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001306 n : ℚ) / (A046951 (A081668 n).toNat : ℚ)

end

end A276064.P8124550645340994233

/-!
# A276066: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having a total of k double rises and double falls (n>=2,k>=0). A double rise (fall) in a bargraph is any pair of adjacent up (down) steps.

The programs for A276066, there is no canonical definition to state claims against.
-/

/-! ## A276066.P3754813101296919633

`A145895(gcd(n+1, A051767(n+1)))`
-/

namespace A276066.P3754813101296919633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145895 (Int.gcd (n + 1 : ℤ) (A051767 (n + 1)))

end

end A276066.P3754813101296919633

/-! ## A276066.P9841480623387500896

`A283431(A114503(n+1)^A114525(n))`
-/

namespace A276066.P9841480623387500896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283431 (SequenceMachineLib.roundAway ((A114503 (n + 1) : ℚ) ^ (A114525 n : ℤ))).toNat

end

end A276066.P9841480623387500896

/-! ## A276066.P16836028325828225166

`gcd(A145895(n+1), A185284(A038207(n)))`
-/

namespace A276066.P16836028325828225166
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A145895 (n + 1)) (A185284 (A038207 n).toNat)

end

end A276066.P16836028325828225166

/-! ## A276066.P4804214443284971742

`A112603(A112664(n+1)*A112761(n+1))`
-/

namespace A276066.P4804214443284971742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112603 (A112664 (n + 1) * A112761 (n + 1)).toNat

end

end A276066.P4804214443284971742

/-! ## A276066.P12649338694837896204

`A179764(A189507(n+1))`
-/

namespace A276066.P12649338694837896204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179764 (A189507 (n + 1)).toNat

end

end A276066.P12649338694837896204

/-!
# A276067: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having length of first descent k (n>=2, 1<=k<=n-1). A descent is a maximal sequence of consecutive down steps.

The programs for A276067, there is no canonical definition to state claims against.
-/

/-! ## A276067.P436569923645472700

`A125177(n)-A321936(A130321(n))`
-/

namespace A276067.P436569923645472700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125177 n - A321936 (A130321 n).toNat

end

end A276067.P436569923645472700

/-! ## A276067.P1991472359011888397

`A125177(n)-A212619(∑[A353416(n+1)])`
-/

namespace A276067.P1991472359011888397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353416 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125177 n - A212619 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A276067.P1991472359011888397

/-! ## A276067.P2607926913957504705

`A125177(n)-A327153(A325337(3*(n+1)))`
-/

namespace A276067.P2607926913957504705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125177 n - A327153 (A325337 (3 * (n + 1))).toNat

end

end A276067.P2607926913957504705

/-!
# A276068: Sum of the lengths of the first descents in all bargraphs having semiperimeter n (n>=2). A descent is a maximal sequence of consecutive down steps.

The programs for A276068, the canonical program `A276068.P17301897337867829841` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276068 has offset 2).

The definition of A276068 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 194 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276068.P17301897337867829841

`Δ[A086581(n)]+2*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A276068

/-- `Δ[A086581(n)]+2*a(n-1)` -/
def P17301897337867829841.Spec : Prop :=
  ∀ n, P17301897337867829841.a n = A276068 (n + 2)

theorem P17301897337867829841.correct : P17301897337867829841.Spec := by
  intro n
  simp only [A276068, Nat.add_sub_cancel]

end A276068

/-! ## A276068.P16934122694175540322

`Δ[A025242(n+2)+2*a(n-1)]` with `a(0)=0`
-/

namespace A276068.P16934122694175540322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A025242 (n + 2) + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276068.P16934122694175540322

namespace A276068

/-- `Δ[A025242(n+2)+2*a(n-1)]` -/
def P16934122694175540322.Spec : Prop :=
  ∀ n, P16934122694175540322.a n = A276068 (n + 2)

end A276068

/-! ## A276068.P16251642636032176794

`Δ[A082582(n+1)]+2*a(n-1)` with `a(0)=1`
-/

namespace A276068.P16251642636032176794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082582 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 2 * a (n - 1)

end

end A276068.P16251642636032176794

namespace A276068

/-- `Δ[A082582(n+1)]+2*a(n-1)` -/
def P16251642636032176794.Spec : Prop :=
  ∀ n, P16251642636032176794.a n = A276068 (n + 2)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16251642636032176794.correct : P16251642636032176794.Spec := by
  sequence_tactic Tactics.offset_window_closers [A276068] [A276068.P16251642636032176794.f1, A276068.P16251642636032176794.a, A276068.P17301897337867829841.f1, A276068.P17301897337867829841.a] []

end A276068

/-! ## A276068.P7048127834757003578

`Δ[A273342(∑[n]+2)]+2*a(n-1)` with `a(0)=1`
-/

namespace A276068.P7048127834757003578
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273342 (∑ j ∈ Finset.range (n + 1), f2 j + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 2 * a (n - 1)

end

end A276068.P7048127834757003578

namespace A276068

/-- `Δ[A273342(∑[n]+2)]+2*a(n-1)` -/
def P7048127834757003578.Spec : Prop :=
  ∀ n, P7048127834757003578.a n = A276068 (n + 2)

end A276068

/-!
# A276069: Zero terms of A276034.

The programs for A276069, there is no canonical definition to state claims against.
-/

/-! ## A276069.P5861727205051912963

`eq[0, A276034(n+1)]+1`
-/

namespace A276069.P5861727205051912963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276034 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A276069.P5861727205051912963

/-! ## A276069.P17737706753041386467

`lt[A276520(2*(n+1)), 1]+1`
-/

namespace A276069.P17737706753041386467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276520 (2 * (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A276069.P17737706753041386467

/-! ## A276069.P7795930352533214180

`record[A032742(A276522(n+1))]`
-/

namespace A276069.P7795930352533214180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A276522 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276069.P7795930352533214180

/-! ## A276069.P11978461200726240159

`record[A025480(A276522(n+2))]`
-/

namespace A276069.P11978461200726240159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A276522 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276069.P11978461200726240159

/-! ## A276069.P8031076152732162174

`record[A057979(A276522(n+1)+1)]`
-/

namespace A276069.P8031076152732162174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A276522 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276069.P8031076152732162174

/-!
# A276071: n^3 followed by n^2 followed by n^4 followed by n.

The programs for A276071, the canonical program `A276071.P6719500765517648773` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276071 has offset 0).

The definition of A276071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276071.P6719500765517648773

`floor(n/4)^A070352(∑[3-gcd(4, n+2)])`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276071

/-- `floor(n/4)^A070352(∑[3-gcd(4, n+2)])` -/
def P6719500765517648773.Spec : Prop :=
  ∀ n, P6719500765517648773.a n = (A276071 n : ℚ)

end A276071

/-! ## A276071.P15476673294581888526

`A002265(n)^A269591(Δ[A072708(n+1)])`
-/

namespace A276071.P15476673294581888526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072708 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002265 n : ℚ) ^ (A269591 (f1 (n + 1) - f1 n).toNat : ℤ)

end

end A276071.P15476673294581888526

namespace A276071

/-- `A002265(n)^A269591(Δ[A072708(n+1)])` -/
def P15476673294581888526.Spec : Prop :=
  ∀ n, P15476673294581888526.a n = (A276071 n : ℚ)

end A276071

/-! ## A276071.P16799022309760041110

`A002265(n)^Δ[A187331(n+1)]`
-/

namespace A276071.P16799022309760041110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187331 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002265 n : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A276071.P16799022309760041110

namespace A276071

/-- `A002265(n)^Δ[A187331(n+1)]` -/
def P16799022309760041110.Spec : Prop :=
  ∀ n, P16799022309760041110.a n = (A276071 n : ℚ)

end A276071

/-! ## A276071.P14034688145582895624

`A004526(A004526(n))^Δ[A187331(n+1)]`
-/

namespace A276071.P14034688145582895624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187331 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004526 (A004526 n).toNat : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A276071.P14034688145582895624

namespace A276071

/-- `A004526(A004526(n))^Δ[A187331(n+1)]` -/
def P14034688145582895624.Spec : Prop :=
  ∀ n, P14034688145582895624.a n = (A276071 n : ℚ)

end A276071

/-!
# A276072: Radius of the outer Soddy circle (or the longest side) of primitive Heronian triangles whose outer Soddy center lies on its longest side.

The programs for A276072, there is no canonical definition to state claims against.
-/

/-! ## A276072.P3873048269027555514

`A034017(n+3)*A357019(A034017(n+3))`
-/

namespace A276072.P3873048269027555514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034017 (n + 3) * A357019 (A034017 (n + 3)).toNat

end

end A276072.P3873048269027555514

/-!
# A276073: A276076-polynomials evaluated at x=2: a(n) = A048675(A276076(n)).

The programs for A276073, there is no canonical definition to state claims against.
-/

/-! ## A276073.P348741265867794582

`A275727(n)+a(A276009(n))` with `a(0)=0`
-/

namespace A276073.P348741265867794582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A275727 n + a (A276009 n).toNat

end

end A276073.P348741265867794582

/-! ## A276073.P17431318456806225866

`A087808(A277012(n))`
-/

namespace A276073.P17431318456806225866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087808 (A277012 n).toNat

end

end A276073.P17431318456806225866

/-! ## A276073.P892018079841382713

`A028897(A007623(n))`
-/

namespace A276073.P892018079841382713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 (A007623 n).toNat

end

end A276073.P892018079841382713

/-! ## A276073.P10577337786981255496

`A275727(n)+A048675(A351577(n))`
-/

namespace A276073.P10577337786981255496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275727 n + A048675 (A351577 n).toNat

end

end A276073.P10577337786981255496

/-! ## A276073.P3607587767445357220

`2*n-A004396(A153883(n))`
-/

namespace A276073.P3607587767445357220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A004396 (A153883 n).toNat

end

end A276073.P3607587767445357220

/-! ## A276073.P11621299967811641592

`A005408(n)-A133310(A153883(n))`
-/

namespace A276073.P11621299967811641592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - A133310 (A153883 n).toNat

end

end A276073.P11621299967811641592

/-! ## A276073.P3565500421022937990

`A004273(n+1)-A133310(A153883(n))`
-/

namespace A276073.P3565500421022937990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (n + 1) - A133310 (A153883 n).toNat

end

end A276073.P3565500421022937990

/-!
# A276074: A276076-polynomials evaluated at X=2 over the field GF(2): a(n) = A248663(A276076(n)).

The programs for A276074, there is no canonical definition to state claims against.
-/

/-! ## A276074.P14614660862569696331

`A275727(n)-a(A276009(n))` with `a(0)=0`
-/

namespace A276074.P14614660862569696331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A275727 n - a (A276009 n).toNat

end

end A276074.P14614660862569696331

/-! ## A276074.P4341480656345486670

`A248663(A276076(n))`
-/

namespace A276074.P4341480656345486670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248663 (A276076 n).toNat

end

end A276074.P4341480656345486670

/-!
# A276075: a(1) = 0, a(n) = (e1*i1! + e2*i2! + ... + ez*iz!) for n = prime(i1)^e1 * prime(i2)^e2 * ... * prime(iz)^ez, where prime(k) is the k-th prime, A000040(k).

The programs for A276075, the canonical program `A276075.P16285277205891807601` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276075 has offset 1).

The definition of A276075 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276075.P16285277205891807601

`a(A028234(n+1)-1)+A067029(n+1)*A000142(A055396(n+1))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276075

/-- `a(A028234(n+1)-1)+A067029(n+1)*A000142(A055396(n+1))` -/
def P16285277205891807601.Spec : Prop :=
  ∀ n, P16285277205891807601.a n = A276075 (n + 1)

theorem P16285277205891807601.correct : P16285277205891807601.Spec := by
  intro n
  simp only [A276075, Nat.add_sub_cancel]

end A276075

/-! ## A276075.P10776056605362181111

`∑{e}[A181821(1+n), #!]`
-/

namespace A276075.P10776056605362181111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p)

end

end A276075.P10776056605362181111

namespace A276075

/-- `∑{e}[A181821(1+n), #!]` -/
def P10776056605362181111.Spec : Prop :=
  ∀ n, (P10776056605362181111.a n : ℤ) = A276075 (n + 1)

end A276075

/-! ## A276075.P1090750434554356834

`∑{e}[A304660(n+1), #!]`
-/

namespace A276075.P1090750434554356834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p)

end

end A276075.P1090750434554356834

namespace A276075

/-- `∑{e}[A304660(n+1), #!]` -/
def P1090750434554356834.Spec : Prop :=
  ∀ n, (P1090750434554356834.a n : ℤ) = A276075 (n + 1)

end A276075

/-! ## A276075.P6253411919492176778

`∑{e}[A181821(1+n), A000142(#)]`
-/

namespace A276075.P6253411919492176778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000142 (Nat.factorization (f1 n).natAbs p)

end

end A276075.P6253411919492176778

namespace A276075

/-- `∑{e}[A181821(1+n), A000142(#)]` -/
def P6253411919492176778.Spec : Prop :=
  ∀ n, P6253411919492176778.a n = A276075 (n + 1)

end A276075

/-! ## A276075.P2488230452484797124

`∑{e}[A304660(n+1), A000142(#)]`
-/

namespace A276075.P2488230452484797124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000142 (Nat.factorization (f1 n).natAbs p)

end

end A276075.P2488230452484797124

namespace A276075

/-- `∑{e}[A304660(n+1), A000142(#)]` -/
def P2488230452484797124.Spec : Prop :=
  ∀ n, P2488230452484797124.a n = A276075 (n + 1)

end A276075

/-! ## A276075.P8615593121754438785

`∑{e}[A181821(n+1), A233543(A141214(#))]`
-/

namespace A276075.P8615593121754438785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A233543 (A141214 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A276075.P8615593121754438785

namespace A276075

/-- `∑{e}[A181821(n+1), A233543(A141214(#))]` -/
def P8615593121754438785.Spec : Prop :=
  ∀ n, P8615593121754438785.a n = A276075 (n + 1)

end A276075

/-! ## A276075.P7903170166278321461

`∑{e}[A122111(n+1)*A124859(A331188(n+1)), #!]`
-/

namespace A276075.P7903170166278321461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (n + 1) * A124859 (A331188 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorial (Nat.factorization (f1 n).natAbs p)

end

end A276075.P7903170166278321461

namespace A276075

/-- `∑{e}[A122111(n+1)*A124859(A331188(n+1)), #!]` -/
def P7903170166278321461.Spec : Prop :=
  ∀ n, (P7903170166278321461.a n : ℤ) = A276075 (n + 1)

end A276075

/-!
# A276076: Factorial base exp-function: digits in factorial base representation of n become the exponents of successive prime factors whose product a(n) is.

The programs for A276076, the canonical program `A276076.P9396357468648609114` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276076 has offset 0).

The definition of A276076 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A084558, A099563, A257687, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276076.P5260685233464652193

`A275733(n)*a(A276009(n))` with `a(0)=1`
-/

namespace A276076.P5260685233464652193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A275733 n * a (A276009 n).toNat

end

end A276076.P5260685233464652193

namespace A276076

/-- `A275733(n)*a(A276009(n))` -/
def P5260685233464652193.Spec : Prop :=
  ∀ n, P5260685233464652193.a n = A276076 n

end A276076

/-! ## A276076.P9396357468648609114

`a(A257687(n))*A000040(A084558(n))^A099563(n)` with `a(0)=1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A276076

/-- `a(A257687(n))*A000040(A084558(n))^A099563(n)` -/
def P9396357468648609114.Spec : Prop :=
  ∀ n, P9396357468648609114.a n = (A276076 n : ℚ)

end A276076

/-! ## A276076.P16932078029529274812

`A276086(A351576(n))`
-/

namespace A276076.P16932078029529274812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A351576 n).toNat

end

end A276076.P16932078029529274812

namespace A276076

/-- `A276086(A351576(n))` -/
def P16932078029529274812.Spec : Prop :=
  ∀ n, P16932078029529274812.a n = A276076 n

end A276076

/-! ## A276076.P3334101440932661439

`A275733(n)*A351577(n)`
-/

namespace A276076.P3334101440932661439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275733 n * A351577 n

end

end A276076.P3334101440932661439

namespace A276076

/-- `A275733(n)*A351577(n)` -/
def P3334101440932661439.Spec : Prop :=
  ∀ n, P3334101440932661439.a n = A276076 n

end A276076

/-! ## A276076.P4789290199756040719

`A275733(n)*A328572(A351576(n))`
-/

namespace A276076.P4789290199756040719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275733 n * A328572 (A351576 n).toNat

end

end A276076.P4789290199756040719

namespace A276076

/-- `A275733(n)*A328572(A351576(n))` -/
def P4789290199756040719.Spec : Prop :=
  ∀ n, P4789290199756040719.a n = A276076 n

end A276076

/-! ## A276076.P17919836142909111553

`A005940(A277012(n)+1)`
-/

namespace A276076.P17919836142909111553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A277012 n + 1).toNat

end

end A276076.P17919836142909111553

namespace A276076

/-- `A005940(A277012(n)+1)` -/
def P17919836142909111553.Spec : Prop :=
  ∀ n, P17919836142909111553.a n = A276076 n

end A276076

/-! ## A276076.P3530025104066314663

`A054842(A007623(n))`
-/

namespace A276076.P3530025104066314663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054842 (A007623 n).toNat

end

end A276076.P3530025104066314663

namespace A276076

/-- `A054842(A007623(n))` -/
def P3530025104066314663.Spec : Prop :=
  ∀ n, P3530025104066314663.a n = A276076 n

end A276076

/-!
# A276078: Numbers n in whose prime factorization no exponent of any prime(k) exceeds k.

The programs for A276078, there is no canonical definition to state claims against.
-/

/-! ## A276078.P16144825775812524341

`record[A392877(n+1)]`
-/

namespace A276078.P16144825775812524341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276078.P16144825775812524341

/-! ## A276078.P12041987230861878192

`record[A377515(1+n)]`
-/

namespace A276078.P12041987230861878192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377515 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276078.P12041987230861878192

/-! ## A276078.P2583713601828339962

`record[A380085(n+1)]`
-/

namespace A276078.P2583713601828339962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276078.P2583713601828339962

/-! ## A276078.P7732222233187748595

`record[and(n+1, A276077(n+1)-1)]`
-/

namespace A276078.P7732222233187748595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A276077 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276078.P7732222233187748595

/-! ## A276078.P4706592103811317606

`record[A058035(12*(n+1))/12]`
-/

namespace A276078.P4706592103811317606
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058035 (12 * (n + 1)) : ℚ) / 12

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276078.P4706592103811317606

/-!
# A276079: Numbers n such that prime(k)^(k+1) divides n for some k.

The programs for A276079, the canonical program `A276079.P8588323494840997337` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276079 has offset 1).

The definition of A276079 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276079.P8603961499653892461

`lt[0, A376417(n+1)]+1`
-/

namespace A276079.P8603961499653892461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376417 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A276079.P8603961499653892461

namespace A276079

/-- `lt[0, A376417(n+1)]+1` -/
def P8603961499653892461.Spec : Prop :=
  ∀ n, (P8603961499653892461.a n : ℤ) = A276079 (n + 1)

end A276079

/-! ## A276079.P8588323494840997337

`filter[A013929(n+1), A342024(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A276079

/-- `filter[A013929(n+1), A342024(#)]` -/
def P8588323494840997337.Spec : Prop :=
  ∀ n, P8588323494840997337.a n = A276079 (n + 1)

theorem P8588323494840997337.correct : P8588323494840997337.Spec := by
  intro n
  simp only [A276079, Nat.add_sub_cancel]

end A276079

/-! ## A276079.P2010851218673415085

`filter[A162966(n+1), A342024(#)]`
-/

namespace A276079.P2010851218673415085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P2010851218673415085

namespace A276079

/-- `filter[A162966(n+1), A342024(#)]` -/
def P2010851218673415085.Spec : Prop :=
  ∀ n, P2010851218673415085.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P16701471094223388157

`filter[A246282(n+1), A342024(#)]`
-/

namespace A276079.P16701471094223388157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P16701471094223388157

namespace A276079

/-- `filter[A246282(n+1), A342024(#)]` -/
def P16701471094223388157.Spec : Prop :=
  ∀ n, P16701471094223388157.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P10146642133977645515

`filter[A246352(n+1), A342024(#)]`
-/

namespace A276079.P10146642133977645515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P10146642133977645515

namespace A276079

/-- `filter[A246352(n+1), A342024(#)]` -/
def P10146642133977645515.Spec : Prop :=
  ∀ n, P10146642133977645515.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P7802012587254660950

`filter[A274141(n+1), A342024(#)]`
-/

namespace A276079.P7802012587254660950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274141 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P7802012587254660950

namespace A276079

/-- `filter[A274141(n+1), A342024(#)]` -/
def P7802012587254660950.Spec : Prop :=
  ∀ n, P7802012587254660950.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P4716598959490305398

`filter[A343597(n+1), A342024(#)]`
-/

namespace A276079.P4716598959490305398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P4716598959490305398

namespace A276079

/-- `filter[A343597(n+1), A342024(#)]` -/
def P4716598959490305398.Spec : Prop :=
  ∀ n, P4716598959490305398.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P4094065237000342437

`filter[A354360(n+1), A342024(#)]`
-/

namespace A276079.P4094065237000342437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354360 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P4094065237000342437

namespace A276079

/-- `filter[A354360(n+1), A342024(#)]` -/
def P4094065237000342437.Spec : Prop :=
  ∀ n, P4094065237000342437.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P9970073309318624017

`filter[A355740(n+1), A342024(#)]`
-/

namespace A276079.P9970073309318624017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P9970073309318624017

namespace A276079

/-- `filter[A355740(n+1), A342024(#)]` -/
def P9970073309318624017.Spec : Prop :=
  ∀ n, P9970073309318624017.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P17275740573615355650

`filter[A366288(n+1), A342024(#)]`
-/

namespace A276079.P17275740573615355650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P17275740573615355650

namespace A276079

/-- `filter[A366288(n+1), A342024(#)]` -/
def P17275740573615355650.Spec : Prop :=
  ∀ n, P17275740573615355650.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P13979096823982601927

`filter[A389462(n+1), A342024(#)]`
-/

namespace A276079.P13979096823982601927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P13979096823982601927

namespace A276079

/-- `filter[A389462(n+1), A342024(#)]` -/
def P13979096823982601927.Spec : Prop :=
  ∀ n, P13979096823982601927.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P7946965028370140255

`filter[A328303(n+2), A342024(#)]`
-/

namespace A276079.P7946965028370140255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328303 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P7946965028370140255

namespace A276079

/-- `filter[A328303(n+2), A342024(#)]` -/
def P7946965028370140255.Spec : Prop :=
  ∀ n, P7946965028370140255.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P12915569214603984051

`filter[A118672(n+1), A342024(#)]`
-/

namespace A276079.P12915569214603984051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P12915569214603984051

namespace A276079

/-- `filter[A118672(n+1), A342024(#)]` -/
def P12915569214603984051.Spec : Prop :=
  ∀ n, P12915569214603984051.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P17373885190743469368

`filter[A289553(n+1), A342024(#)]`
-/

namespace A276079.P17373885190743469368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289553 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P17373885190743469368

namespace A276079

/-- `filter[A289553(n+1), A342024(#)]` -/
def P17373885190743469368.Spec : Prop :=
  ∀ n, P17373885190743469368.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P9026473464584751517

`filter[A088609(n+1), A342024(#)]`
-/

namespace A276079.P9026473464584751517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088609 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P9026473464584751517

namespace A276079

/-- `filter[A088609(n+1), A342024(#)]` -/
def P9026473464584751517.Spec : Prop :=
  ∀ n, P9026473464584751517.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P16926487760310864882

`filter[A060679(n+1), A342024(#)]`
-/

namespace A276079.P16926487760310864882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060679 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P16926487760310864882

namespace A276079

/-- `filter[A060679(n+1), A342024(#)]` -/
def P16926487760310864882.Spec : Prop :=
  ∀ n, P16926487760310864882.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P15606772280450240195

`filter[A174891(n+1), A342024(#)]`
-/

namespace A276079.P15606772280450240195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P15606772280450240195

namespace A276079

/-- `filter[A174891(n+1), A342024(#)]` -/
def P15606772280450240195.Spec : Prop :=
  ∀ n, P15606772280450240195.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P13298136202933085219

`filter[A179891(n+1), A342024(#)]`
-/

namespace A276079.P13298136202933085219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P13298136202933085219

namespace A276079

/-- `filter[A179891(n+1), A342024(#)]` -/
def P13298136202933085219.Spec : Prop :=
  ∀ n, P13298136202933085219.a n = A276079 (n + 1)

end A276079

/-! ## A276079.P99302338485984989

`comp[A276078(n+1)-1]+1`
-/

namespace A276079.P99302338485984989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276078 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A276079.P99302338485984989

namespace A276079

/-- `comp[A276078(n+1)-1]+1` -/
def P99302338485984989.Spec : Prop :=
  ∀ n, (P99302338485984989.a n : ℤ) = A276079 (n + 1)

end A276079

/-! ## A276079.P17654779809204963434

`filter[A080671(n+1), A342024(#)]`
-/

namespace A276079.P17654779809204963434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342024 (f1 j).toNat = 1) n)

end

end A276079.P17654779809204963434

namespace A276079

/-- `filter[A080671(n+1), A342024(#)]` -/
def P17654779809204963434.Spec : Prop :=
  ∀ n, P17654779809204963434.a n = A276079 (n + 1)

end A276079

/-!
# A276080: a(n) = A276075(A206296(n)).

The programs for A276080, the canonical program `A276080.P5853246461139632301` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276080 has offset 0).

The definition of A276080 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276080.P5853246461139632301

`∑{#}[floor((n-1)/2), (n-2*#)!*C(n-#-1, #)]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A276080

/-- `∑{#}[floor((n-1)/2), (n-2*#)!*C(n-#-1, #)]` -/
def P5853246461139632301.Spec : Prop :=
  ∀ n, (P5853246461139632301.a n : ℤ) = A276080 n

theorem P5853246461139632301.correct : P5853246461139632301.Spec := by
  intro n
  simp only [A276080]

end A276080

/-! ## A276080.P10069755326918886954

`record[Δ[A259859(floor(n/2))]]`
-/

namespace A276080.P10069755326918886954
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259859 ⌊(n : ℚ) / 2⌋.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276080.P10069755326918886954

namespace A276080

/-- `record[Δ[A259859(floor(n/2))]]` -/
def P10069755326918886954.Spec : Prop :=
  ∀ n, P10069755326918886954.a n = A276080 n

end A276080

/-! ## A276080.P15893278442631256109

`Δ[A259859(floor(n²/(n+1)))]`
-/

namespace A276080.P15893278442631256109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259859 ⌊(n ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A276080.P15893278442631256109

namespace A276080

/-- `Δ[A259859(floor(n²/(n+1)))]` -/
def P15893278442631256109.Spec : Prop :=
  ∀ n, P15893278442631256109.a n = A276080 n

end A276080

/-! ## A276080.P11772744747850677640

`A259859(n)-A259859(log2(A011782(n)))`
-/

namespace A276080.P11772744747850677640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259859 n - A259859 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A276080.P11772744747850677640

namespace A276080

/-- `A259859(n)-A259859(log2(A011782(n)))` -/
def P11772744747850677640.Spec : Prop :=
  ∀ n, P11772744747850677640.a n = A276080 n

end A276080

/-!
# A276081: a(n) = A276075(A260443(n)).

The programs for A276081, there is no canonical definition to state claims against.
-/

/-! ## A276081.P16526202840730432059

`A277011(A277020(n))`
-/

namespace A276081.P16526202840730432059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277011 (A277020 n).toNat

end

end A276081.P16526202840730432059

/-! ## A276081.P1734479074147624585

`A276075(A260443(n))`
-/

namespace A276081.P1734479074147624585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276075 (A260443 n).toNat

end

end A276081.P1734479074147624585

/-!
# A276082: a(0) = 0, a(2n) = A153880(a(n)), a(2n+1) = 1+A255411(a(n)).

The programs for A276082, there is no canonical definition to state claims against.
-/

/-! ## A276082.P12972369781729004281

`A225901(A276083(n))`
-/

namespace A276082.P12972369781729004281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A276083 n).toNat

end

end A276082.P12972369781729004281

/-! ## A276082.P5960048617678192786

`A059590(n)+a(and(n, n-1))` with `a(0)=0`
-/

namespace A276082.P5960048617678192786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A059590 n + a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A276082.P5960048617678192786

/-! ## A276082.P11101167771340344037

`A059590(n)+A276091(n)-A276083(n)`
-/

namespace A276082.P11101167771340344037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n + (A276091 n - A276083 n)

end

end A276082.P11101167771340344037

/-! ## A276082.P6617379565035977816

`A059590(2*n)-A276083(n)`
-/

namespace A276082.P6617379565035977816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (2 * n) - A276083 n

end

end A276082.P6617379565035977816

/-! ## A276082.P16762063050656557164

`A153880(A059590(n))-A276083(n)`
-/

namespace A276082.P16762063050656557164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 (A059590 n).toNat - A276083 n

end

end A276082.P16762063050656557164

/-! ## A276082.P690357572382837033

`A276091(n)-A276009(A276083(n))`
-/

namespace A276082.P690357572382837033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276091 n - A276009 (A276083 n).toNat

end

end A276082.P690357572382837033

/-! ## A276082.P14071839710747595002

`A153880(∑{p}[A019565(n), A321898(#)])-A276083(n)`
-/

namespace A276082.P14071839710747595002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A321898 p).toNat - A276083 n

end

end A276082.P14071839710747595002

/-! ## A276082.P6545846402090511267

`A277011(A124108(n))-A276083(n)`
-/

namespace A276082.P6545846402090511267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277011 (A124108 n).toNat - A276083 n

end

end A276082.P6545846402090511267

/-! ## A276082.P7799966365925032424

`A276008(A276083(2*n))-A276083(n)`
-/

namespace A276082.P7799966365925032424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A276083 (2 * n)).toNat - A276083 n

end

end A276082.P7799966365925032424

/-!
# A276083: a(0) = 0, a(2n) = A255411(a(n)), a(2n+1) = 1+A153880(a(n)).

The programs for A276083, there is no canonical definition to state claims against.
-/

/-! ## A276083.P12009482816222718144

`A225901(A276082(n))`
-/

namespace A276083.P12009482816222718144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A276082 n).toNat

end

end A276083.P12009482816222718144

/-! ## A276083.P15108261591984518670

`A059590(n)+A276091(n)-A276082(n)`
-/

namespace A276083.P15108261591984518670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n + (A276091 n - A276082 n)

end

end A276083.P15108261591984518670

/-! ## A276083.P8262625965303343371

`A059590(2*n)-A276082(n)`
-/

namespace A276083.P8262625965303343371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (2 * n) - A276082 n

end

end A276083.P8262625965303343371

/-! ## A276083.P16612702921879008246

`A059590(Δ[n²])-(A276082(n)+1)`
-/

namespace A276083.P16612702921879008246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (A276082 n + 1)

end

end A276083.P16612702921879008246

/-! ## A276083.P7136444607907263515

`A276091(n)-A276009(A276082(n))`
-/

namespace A276083.P7136444607907263515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276091 n - A276009 (A276082 n).toNat

end

end A276083.P7136444607907263515

/-! ## A276083.P6480139567869774834

`A153880(A059590(n))-A276082(n)`
-/

namespace A276083.P6480139567869774834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 (A059590 n).toNat - A276082 n

end

end A276083.P6480139567869774834

/-! ## A276083.P17587545351742241139

`A153880(∑{p}[A019565(n), A321898(#)])-A276082(n)`
-/

namespace A276083.P17587545351742241139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153880 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A321898 p).toNat - A276082 n

end

end A276083.P17587545351742241139

/-! ## A276083.P17208139384834640909

`A277011(A124108(n))-A276082(n)`
-/

namespace A276083.P17208139384834640909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277011 (A124108 n).toNat - A276082 n

end

end A276083.P17208139384834640909

/-! ## A276083.P1291721590719513120

`A276008(A276082(2*n))-A276082(n)`
-/

namespace A276083.P1291721590719513120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A276082 (2 * n)).toNat - A276082 n

end

end A276083.P1291721590719513120

/-!
# A276084: a(n) = Number of trailing zeros in primorial base representation of n (A049345); largest k such that A002110(k) divides n.

The programs for A276084, the canonical program `A276084.P15799807898370521007` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276084 has offset 1).

The definition of A276084 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276084.P15799807898370521007

`A257993(n+1)-1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A276084

/-- `A257993(n+1)-1` -/
def P15799807898370521007.Spec : Prop :=
  ∀ n, P15799807898370521007.a n = A276084 (n + 1)

theorem P15799807898370521007.correct : P15799807898370521007.Spec := by
  intro n
  simp only [A276084, Nat.add_sub_cancel]

end A276084

/-! ## A276084.P8922035947433744052

`A001221(A053589(n+1))`
-/

namespace A276084.P8922035947433744052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A053589 (n + 1)).toNat

end

end A276084.P8922035947433744052

namespace A276084

/-- `A001221(A053589(n+1))` -/
def P8922035947433744052.Spec : Prop :=
  ∀ n, P8922035947433744052.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P12335482414448080291

`A000720(A053669(n+1))-1`
-/

namespace A276084.P12335482414448080291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A053669 (n + 1)).toNat - 1

end

end A276084.P12335482414448080291

namespace A276084

/-- `A000720(A053669(n+1))-1` -/
def P12335482414448080291.Spec : Prop :=
  ∀ n, P12335482414448080291.a n = A276084 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12335482414448080291.correct : P12335482414448080291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276084] [A276084.P12335482414448080291.a, A276084.P15799807898370521007.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A257993, A257993.P18260690725132556195.a]

end A276084

/-! ## A276084.P13016750359792664273

`A001221(A340346(n+1))`
-/

namespace A276084.P13016750359792664273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A340346 (n + 1)).toNat

end

end A276084.P13016750359792664273

namespace A276084

/-- `A001221(A340346(n+1))` -/
def P13016750359792664273.Spec : Prop :=
  ∀ n, P13016750359792664273.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P16389042889537936433

`val(A277022(n+1), 2)`
-/

namespace A276084.P16389042889537936433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A277022 (n + 1)).toNat 2

end

end A276084.P16389042889537936433

namespace A276084

/-- `val(A277022(n+1), 2)` -/
def P16389042889537936433.Spec : Prop :=
  ∀ n, (P16389042889537936433.a n : ℤ) = A276084 (n + 1)

end A276084

/-! ## A276084.P10686249022874387074

`A352822(∏{p}[n+1, #])`
-/

namespace A276084.P10686249022874387074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352822 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A276084.P10686249022874387074

namespace A276084

/-- `A352822(∏{p}[n+1, #])` -/
def P10686249022874387074.Spec : Prop :=
  ∀ n, P10686249022874387074.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P14405135764064179061

`A061395(A329900(n+1))`
-/

namespace A276084.P14405135764064179061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A329900 (n + 1)).toNat

end

end A276084.P14405135764064179061

namespace A276084

/-- `A061395(A329900(n+1))` -/
def P14405135764064179061.Spec : Prop :=
  ∀ n, P14405135764064179061.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P18422720110412744148

`A000035(n)*A378886(n+1)`
-/

namespace A276084.P18422720110412744148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A378886 (n + 1)

end

end A276084.P18422720110412744148

namespace A276084

/-- `A000035(n)*A378886(n+1)` -/
def P18422720110412744148.Spec : Prop :=
  ∀ n, P18422720110412744148.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P1619213182178997345

`A004767(n)%A257993(n+1)`
-/

namespace A276084.P1619213182178997345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004767 n) (A257993 (n + 1))

end

end A276084.P1619213182178997345

namespace A276084

/-- `A004767(n)%A257993(n+1)` -/
def P1619213182178997345.Spec : Prop :=
  ∀ n, P1619213182178997345.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P3141251094570428188

`A004771(n)%A257993(n+1)`
-/

namespace A276084.P3141251094570428188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004771 n) (A257993 (n + 1))

end

end A276084.P3141251094570428188

namespace A276084

/-- `A004771(n)%A257993(n+1)` -/
def P3141251094570428188.Spec : Prop :=
  ∀ n, P3141251094570428188.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P15701628517795520632

`A005563(n)%A257993(n+1)`
-/

namespace A276084.P15701628517795520632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005563 n) (A257993 (n + 1))

end

end A276084.P15701628517795520632

namespace A276084

/-- `A005563(n)%A257993(n+1)` -/
def P15701628517795520632.Spec : Prop :=
  ∀ n, P15701628517795520632.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P18282879408438334341

`A016761(n)%A257993(n+1)`
-/

namespace A276084.P18282879408438334341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016761 n) (A257993 (n + 1))

end

end A276084.P18282879408438334341

namespace A276084

/-- `A016761(n)%A257993(n+1)` -/
def P18282879408438334341.Spec : Prop :=
  ∀ n, P18282879408438334341.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P12998869255098781976

`A016843(n)%A257993(n+1)`
-/

namespace A276084.P12998869255098781976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016843 n) (A257993 (n + 1))

end

end A276084.P12998869255098781976

namespace A276084

/-- `A016843(n)%A257993(n+1)` -/
def P12998869255098781976.Spec : Prop :=
  ∀ n, P12998869255098781976.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P13027076524602737213

`A016975(n)%A257993(n+1)`
-/

namespace A276084.P13027076524602737213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016975 n) (A257993 (n + 1))

end

end A276084.P13027076524602737213

namespace A276084

/-- `A016975(n)%A257993(n+1)` -/
def P13027076524602737213.Spec : Prop :=
  ∀ n, P13027076524602737213.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P8076965184264074832

`A022526(n)%A257993(n+1)`
-/

namespace A276084.P8076965184264074832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022526 n) (A257993 (n + 1))

end

end A276084.P8076965184264074832

namespace A276084

/-- `A022526(n)%A257993(n+1)` -/
def P8076965184264074832.Spec : Prop :=
  ∀ n, P8076965184264074832.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P6144387554981586636

`A001222((n+1)/A111701(n+1))`
-/

namespace A276084.P6144387554981586636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A111701 (n + 1) : ℚ))).toNat

end

end A276084.P6144387554981586636

namespace A276084

/-- `A001222((n+1)/A111701(n+1))` -/
def P6144387554981586636.Spec : Prop :=
  ∀ n, P6144387554981586636.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P911507822093672249

`A123867(n+1)%A257993(n+1)`
-/

namespace A276084.P911507822093672249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123867 (n + 1)) (A257993 (n + 1))

end

end A276084.P911507822093672249

namespace A276084

/-- `A123867(n+1)%A257993(n+1)` -/
def P911507822093672249.Spec : Prop :=
  ∀ n, P911507822093672249.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P3892430484306673565

`and(A123867(n+1), A378886(n+1))`
-/

namespace A276084.P3892430484306673565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A123867 (n + 1)) (A378886 (n + 1))

end

end A276084.P3892430484306673565

namespace A276084

/-- `and(A123867(n+1), A378886(n+1))` -/
def P3892430484306673565.Spec : Prop :=
  ∀ n, P3892430484306673565.a n = A276084 (n + 1)

end A276084

/-! ## A276084.P13446213068764336148

`and(A024020(n), A378886(n+1))`
-/

namespace A276084.P13446213068764336148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024020 n) (A378886 (n + 1))

end

end A276084.P13446213068764336148

namespace A276084

/-- `and(A024020(n), A378886(n+1))` -/
def P13446213068764336148.Spec : Prop :=
  ∀ n, P13446213068764336148.a n = A276084 (n + 1)

end A276084

/-!
# A276085: Primorial base log-function: fully additive with a(p) = p#/p, where p# = A034386(p).

The programs for A276085, the canonical program `A276085.P15454204715786806768` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276085 has offset 1).

The definition of A276085 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276085.P15454204715786806768

`a(A028234(n+1)-1)+A067029(n+1)*A002110(A055396(n+1)-1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276085

/-- `a(A028234(n+1)-1)+A067029(n+1)*A002110(A055396(n+1)-1)` -/
def P15454204715786806768.Spec : Prop :=
  ∀ n, P15454204715786806768.a n = A276085 (n + 1)

theorem P15454204715786806768.correct : P15454204715786806768.Spec := by
  intro n
  simp only [A276085, Nat.add_sub_cancel]

end A276085

/-! ## A276085.P6896712885387037638

`A376413(A372575(1+n))`
-/

namespace A276085.P6896712885387037638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376413 (A372575 (1 + n)).toNat

end

end A276085.P6896712885387037638

namespace A276085

/-- `A376413(A372575(1+n))` -/
def P6896712885387037638.Spec : Prop :=
  ∀ n, P6896712885387037638.a n = A276085 (n + 1)

end A276085

/-! ## A276085.P711531554318208770

`∑{d}[n+1, A328768(A014963(#))]`
-/

namespace A276085.P711531554318208770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328768 (A014963 d).toNat

end

end A276085.P711531554318208770

namespace A276085

/-- `∑{d}[n+1, A328768(A014963(#))]` -/
def P711531554318208770.Spec : Prop :=
  ∀ n, P711531554318208770.a n = A276085 (n + 1)

end A276085

/-! ## A276085.P13617002853128508390

`A373146(n+1)+∑[A258057(n)]`
-/

namespace A276085.P13617002853128508390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373146 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A276085.P13617002853128508390

namespace A276085

/-- `A373146(n+1)+∑[A258057(n)]` -/
def P13617002853128508390.Spec : Prop :=
  ∀ n, P13617002853128508390.a n = A276085 (n + 1)

end A276085

/-! ## A276085.P1061426093615566984

`A373146(n+1)+A003415(n+1)`
-/

namespace A276085.P1061426093615566984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373146 (n + 1) + A003415 (n + 1)

end

end A276085.P1061426093615566984

namespace A276085

/-- `A373146(n+1)+A003415(n+1)` -/
def P1061426093615566984.Spec : Prop :=
  ∀ n, P1061426093615566984.a n = A276085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1061426093615566984.correct : P1061426093615566984.Spec := by
  intro n
  simp only [A276085, Nat.add_sub_cancel, A276085.P1061426093615566984.a, A276085.P15454204715786806768.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A067029, A067029.P8935409760018782162.a, A373146, A373146.P15020100916809049614.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A349394, A349394.P210516795435731064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276085

/-! ## A276085.P16744932932030510963

`A346105(n+1)-A346105(A064989(n+1))`
-/

namespace A276085.P16744932932030510963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346105 (n + 1) - A346105 (A064989 (n + 1)).toNat

end

end A276085.P16744932932030510963

namespace A276085

/-- `A346105(n+1)-A346105(A064989(n+1))` -/
def P16744932932030510963.Spec : Prop :=
  ∀ n, P16744932932030510963.a n = A276085 (n + 1)

end A276085

/-! ## A276085.P16705767318586730243

`A346105(n+1)-A346105(A200746(n+1)/(n+1))`
-/

namespace A276085.P16705767318586730243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346105 (n + 1) - A346105 (SequenceMachineLib.roundAway ((A200746 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A276085.P16705767318586730243

namespace A276085

/-- `A346105(n+1)-A346105(A200746(n+1)/(n+1))` -/
def P16705767318586730243.Spec : Prop :=
  ∀ n, P16705767318586730243.a n = A276085 (n + 1)

end A276085

/-! ## A276085.P8452329542154263780

`A328769(n+1)/(n+1)`
-/

namespace A276085.P8452329542154263780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328769 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A276085.P8452329542154263780

namespace A276085

/-- `A328769(n+1)/(n+1)` -/
def P8452329542154263780.Spec : Prop :=
  ∀ n, P8452329542154263780.a n = (A276085 (n + 1) : ℚ)

end A276085

/-! ## A276085.P5639483049195324386

`∑{e}[A181821(n+1), A181811(A000040(#))]`
-/

namespace A276085.P5639483049195324386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A181811 (A000040 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A276085.P5639483049195324386

namespace A276085

/-- `∑{e}[A181821(n+1), A181811(A000040(#))]` -/
def P5639483049195324386.Spec : Prop :=
  ∀ n, P5639483049195324386.a n = A276085 (n + 1)

end A276085

/-!
# A276086: Primorial base exp-function: digits in primorial base representation of n become the exponents of successive prime factors whose product a(n) is.

The programs for A276086, the canonical program `A276086.P2628529171982043184` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276086 has offset 0).

The definition of A276086 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A276086.anchor (n : ℕ) : A276086 n = ∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℤ) ^ ((n / ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j) % Nat.nth Nat.Prime i)` in `Proof.A276.A276086`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A276086.P16376435112952255847

`A328843(n)+A328844(n)`
-/

namespace A276086.P16376435112952255847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328843 n + A328844 n

end

end A276086.P16376435112952255847

namespace A276086

/-- `A328843(n)+A328844(n)` -/
def P16376435112952255847.Spec : Prop :=
  ∀ n, P16376435112952255847.a n = A276086 n

end A276086

/-! ## A276086.P4351643754915515951

`A328571(n)*A328572(n)`
-/

namespace A276086.P4351643754915515951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 n * A328572 n

end

end A276086.P4351643754915515951

namespace A276086

/-- `A328571(n)*A328572(n)` -/
def P4351643754915515951.Spec : Prop :=
  ∀ n, P4351643754915515951.a n = A276086 n

end A276086

/-! ## A276086.P8190667130756961270

`A053669(n)*a(A276151(n))` with `a(0)=1`
-/

namespace A276086.P8190667130756961270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053669 n * a (A276151 n).toNat

end

end A276086.P8190667130756961270

namespace A276086

/-- `A053669(n)*a(A276151(n))` -/
def P8190667130756961270.Spec : Prop :=
  ∀ n, P8190667130756961270.a n = A276086 n

end A276086

/-! ## A276086.P2628529171982043184

`A053669(n)*a(n-A002110(A276084(n)))` with `a(0)=1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A276086

/-- `A053669(n)*a(n-A002110(A276084(n)))` -/
def P2628529171982043184.Spec : Prop :=
  ∀ n, P2628529171982043184.a n = A276086 n

theorem P2628529171982043184.correct : P2628529171982043184.Spec := by
  intro n
  simp only [A276086]

end A276086

/-! ## A276086.P10743079812309748346

`A053669(n)^A276088(n)*a(A276093(n))` with `a(0)=1`
-/

namespace A276086.P10743079812309748346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A053669 n : ℚ) ^ (A276088 n : ℤ) * a (A276093 n).toNat

end

end A276086.P10743079812309748346

namespace A276086

/-- `A053669(n)^A276088(n)*a(A276093(n))` -/
def P10743079812309748346.Spec : Prop :=
  ∀ n, P10743079812309748346.a n = (A276086 n : ℚ)

end A276086

/-! ## A276086.P11644507634906729508

`A328476(n)+A328580(n)`
-/

namespace A276086.P11644507634906729508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328476 n + A328580 n

end

end A276086.P11644507634906729508

namespace A276086

/-- `A328476(n)+A328580(n)` -/
def P11644507634906729508.Spec : Prop :=
  ∀ n, P11644507634906729508.a n = A276086 n

end A276086

/-! ## A276086.P16538477446351293454

`A328475(n)*A328580(n)`
-/

namespace A276086.P16538477446351293454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 n * A328580 n

end

end A276086.P16538477446351293454

namespace A276086

/-- `A328475(n)*A328580(n)` -/
def P16538477446351293454.Spec : Prop :=
  ∀ n, P16538477446351293454.a n = A276086 n

end A276086

/-! ## A276086.P14827251430168324982

`A351225(n)+n`
-/

namespace A276086.P14827251430168324982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 n + (n : ℤ)

end

end A276086.P14827251430168324982

namespace A276086

/-- `A351225(n)+n` -/
def P14827251430168324982.Spec : Prop :=
  ∀ n, P14827251430168324982.a n = A276086 n

/-- Found by the tactic `unfold_references`. -/
theorem P14827251430168324982.correct : P14827251430168324982.Spec := by
  intro n
  simp only [A276086, Nat.add_sub_cancel, A276086.P14827251430168324982.a, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A351225, A351225.P10708990294611385540.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276086

/-! ## A276086.P6467955569596968547

`A373849(n)+A003415(n)`
-/

namespace A276086.P6467955569596968547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373849 n + A003415 n

end

end A276086.P6467955569596968547

namespace A276086

/-- `A373849(n)+A003415(n)` -/
def P6467955569596968547.Spec : Prop :=
  ∀ n, P6467955569596968547.a n = A276086 n

/-- Found by the tactic `unfold_references`. -/
theorem P6467955569596968547.correct : P6467955569596968547.Spec := by
  intro n
  simp only [A276086, Nat.add_sub_cancel, A276086.P6467955569596968547.a, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A373849, A373849.P17528066615720663613.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A349394, A349394.P210516795435731064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276086

/-! ## A276086.P3773204090533008239

`A358764(n)+A324895(n)`
-/

namespace A276086.P3773204090533008239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358764 n + A324895 n

end

end A276086.P3773204090533008239

namespace A276086

/-- `A358764(n)+A324895(n)` -/
def P3773204090533008239.Spec : Prop :=
  ∀ n, P3773204090533008239.a n = A276086 n

/-- Found by the tactic `unfold_references`. -/
theorem P3773204090533008239.correct : P3773204090533008239.Spec := by
  intro n
  simp only [A276086, Nat.add_sub_cancel, A276086.P3773204090533008239.a, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A324895, A324895.P9303604441609195856.a, A358764, A358764.P15713081182403681202.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032742, A032742.P14489579072839730134.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276086

/-! ## A276086.P1377426238133839884

`A327860(n)-A342016(n)`
-/

namespace A276086.P1377426238133839884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A342016 n

end

end A276086.P1377426238133839884

namespace A276086

/-- `A327860(n)-A342016(n)` -/
def P1377426238133839884.Spec : Prop :=
  ∀ n, P1377426238133839884.a n = A276086 n

/-- Found by the tactic `unfold_references`. -/
theorem P1377426238133839884.correct : P1377426238133839884.Spec := by
  intro n
  simp only [A276086, Nat.add_sub_cancel, A276086.P1377426238133839884.a, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A327860, A327860.P17353592019895401045.a, A342016, A342016.P8270086867659533894.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276086

/-! ## A276086.P12144631302559027135

`A348949(n)-A348950(n)`
-/

namespace A276086.P12144631302559027135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348949 n - A348950 n

end

end A276086.P12144631302559027135

namespace A276086

/-- `A348949(n)-A348950(n)` -/
def P12144631302559027135.Spec : Prop :=
  ∀ n, P12144631302559027135.a n = A276086 n

end A276086

/-! ## A276086.P9845571659365266817

`A324198(n)*A351251(n)`
-/

namespace A276086.P9845571659365266817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 n * A351251 n

end

end A276086.P9845571659365266817

namespace A276086

/-- `A324198(n)*A351251(n)` -/
def P9845571659365266817.Spec : Prop :=
  ∀ n, P9845571659365266817.a n = A276086 n

end A276086

/-! ## A276086.P9433627748273641439

`A327858(n)*A351231(n)`
-/

namespace A276086.P9433627748273641439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327858 n * A351231 n

end

end A276086.P9433627748273641439

namespace A276086

/-- `A327858(n)*A351231(n)` -/
def P9433627748273641439.Spec : Prop :=
  ∀ n, P9433627748273641439.a n = A276086 n

end A276086

/-! ## A276086.P8905364677855622302

`lcm(A324895(n), A351251(n))`
-/

namespace A276086.P8905364677855622302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A324895 n) (A351251 n)

end

end A276086.P8905364677855622302

namespace A276086

/-- `lcm(A324895(n), A351251(n))` -/
def P8905364677855622302.Spec : Prop :=
  ∀ n, (P8905364677855622302.a n : ℤ) = A276086 n

end A276086

/-! ## A276086.P17015243229486495085

`A168036(n)+A373849(n)+n`
-/

namespace A276086.P17015243229486495085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n + (A373849 n + (n : ℤ))

end

end A276086.P17015243229486495085

namespace A276086

/-- `A168036(n)+A373849(n)+n` -/
def P17015243229486495085.Spec : Prop :=
  ∀ n, P17015243229486495085.a n = A276086 n

/-- Found by the tactic `unfold_references`. -/
theorem P17015243229486495085.correct : P17015243229486495085.Spec := by
  intro n
  simp only [A276086, Nat.add_sub_cancel, A276086.P17015243229486495085.a, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A168036, A168036.P2098310487666722677.a, A276084, A276084.P15799807898370521007.a, A373849, A373849.P17528066615720663613.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276086

/-! ## A276086.P3504723319822667474

`A328572(n)*A342002(n)-A342016(n)`
-/

namespace A276086.P3504723319822667474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n * A342002 n - A342016 n

end

end A276086.P3504723319822667474

namespace A276086

/-- `A328572(n)*A342002(n)-A342016(n)` -/
def P3504723319822667474.Spec : Prop :=
  ∀ n, P3504723319822667474.a n = A276086 n

end A276086

/-! ## A276086.P17885128002292595555

`A328572(n)*A328573(n)*A328580(n)`
-/

namespace A276086.P17885128002292595555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n * A328573 n * A328580 n

end

end A276086.P17885128002292595555

namespace A276086

/-- `A328572(n)*A328573(n)*A328580(n)` -/
def P17885128002292595555.Spec : Prop :=
  ∀ n, P17885128002292595555.a n = A276086 n

end A276086

/-! ## A276086.P18092080321071865508

`A346101(A289234(n))`
-/

namespace A276086.P18092080321071865508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 (A289234 n).toNat

end

end A276086.P18092080321071865508

namespace A276086

/-- `A346101(A289234(n))` -/
def P18092080321071865508.Spec : Prop :=
  ∀ n, P18092080321071865508.a n = A276086 n

end A276086

/-! ## A276086.P13285992606302457011

`A328624(A328626(n))`
-/

namespace A276086.P13285992606302457011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328624 (A328626 n).toNat

end

end A276086.P13285992606302457011

namespace A276086

/-- `A328624(A328626(n))` -/
def P13285992606302457011.Spec : Prop :=
  ∀ n, P13285992606302457011.a n = A276086 n

end A276086

/-!
# A276087: a(n) = A276086(A276086(n)), where A276086 is the primorial base exp-function.

The programs for A276087, the canonical program `A276087.P17592427309525219855` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276087 has offset 0).

The definition of A276087 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A276086(A276086(n))` (program `A276087.P17592427309525219855`, by `A276087.P17592427309525219855.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A276087.P17592427309525219855

`A276086(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A276087

/-- `A276086(A276086(n))` -/
def P17592427309525219855.Spec : Prop :=
  ∀ n, P17592427309525219855.a n = A276087 n

theorem P17592427309525219855.correct : P17592427309525219855.Spec := by
  intro n
  simp only [A276087]

end A276087

/-! ## A276087.P50787749694187532

`A346101(A289234(A346101(A289234(n))))`
-/

namespace A276087.P50787749694187532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 (A289234 (A346101 (A289234 n).toNat).toNat).toNat

end

end A276087.P50787749694187532

namespace A276087

/-- `A346101(A289234(A346101(A289234(n))))` -/
def P50787749694187532.Spec : Prop :=
  ∀ n, P50787749694187532.a n = A276087 n

end A276087

/-! ## A276087.P3310082233099250776

`A328475(A328844(n))*A328571(A328843(n))`
-/

namespace A276087.P3310082233099250776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 (A328844 n).toNat * A328571 (A328843 n).toNat

end

end A276087.P3310082233099250776

namespace A276087

/-- `A328475(A328844(n))*A328571(A328843(n))` -/
def P3310082233099250776.Spec : Prop :=
  ∀ n, P3310082233099250776.a n = A276087 n

end A276087

/-! ## A276087.P4562894191005210903

`A326810(n)*A328475(A328476(n))`
-/

namespace A276087.P4562894191005210903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326810 n * A328475 (A328476 n).toNat

end

end A276087.P4562894191005210903

namespace A276087

/-- `A326810(n)*A328475(A328476(n))` -/
def P4562894191005210903.Spec : Prop :=
  ∀ n, P4562894191005210903.a n = A276087 n

end A276087

/-! ## A276087.P17053017878791298599

`A328624(A328626(A328624(A328626(n))))`
-/

namespace A276087.P17053017878791298599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328624 (A328626 (A328624 (A328626 n).toNat).toNat).toNat

end

end A276087.P17053017878791298599

namespace A276087

/-- `A328624(A328626(A328624(A328626(n))))` -/
def P17053017878791298599.Spec : Prop :=
  ∀ n, P17053017878791298599.a n = A276087 n

end A276087

/-!
# A276088: The least significant nonzero digit in primorial base representation of n: a(n) = A276094(n) / A002110(A276084(n)) (with a(0) = 0).

The programs for A276088, the canonical program `A276088.P8594442091125071337` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276088 has offset 0).

The definition of A276088 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276088.P8594442091125071337

`A067029(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A276088

/-- `A067029(A276086(n))` -/
def P8594442091125071337.Spec : Prop :=
  ∀ n, P8594442091125071337.a n = A276088 n

theorem P8594442091125071337.correct : P8594442091125071337.Spec := by
  intro n
  simp only [A276088]

end A276088

/-! ## A276088.P8856343366404835018

`gcd(n%2, A351567((n+1)/2^val(n+1, 2)))`
-/

namespace A276088.P8856343366404835018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A351567 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat)

end

end A276088.P8856343366404835018

namespace A276088

/-- `gcd(n%2, A351567((n+1)/2^val(n+1, 2)))` -/
def P8856343366404835018.Spec : Prop :=
  ∀ n, (P8856343366404835018.a n : ℤ) = A276088 n

end A276088

/-! ## A276088.P9051829029977129327

`A276150(A276094(n))`
-/

namespace A276088.P9051829029977129327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276150 (A276094 n).toNat

end

end A276088.P9051829029977129327

namespace A276088

/-- `A276150(A276094(n))` -/
def P9051829029977129327.Spec : Prop :=
  ∀ n, P9051829029977129327.a n = A276088 n

end A276088

/-! ## A276088.P11989569996169005336

`A351567(A294178(n))`
-/

namespace A276088.P11989569996169005336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351567 (A294178 n).toNat

end

end A276088.P11989569996169005336

namespace A276088

/-- `A351567(A294178(n))` -/
def P11989569996169005336.Spec : Prop :=
  ∀ n, P11989569996169005336.a n = A276088 n

end A276088

/-! ## A276088.P4034388050580072244

`A328114(lcm(2, A276094(n)))`
-/

namespace A276088.P4034388050580072244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 (Int.lcm 2 (A276094 n))

end

end A276088.P4034388050580072244

namespace A276088

/-- `A328114(lcm(2, A276094(n)))` -/
def P4034388050580072244.Spec : Prop :=
  ∀ n, P4034388050580072244.a n = A276088 n

end A276088

/-! ## A276088.P9672666801681262920

`A255326(n-A276093(n))`
-/

namespace A276088.P9672666801681262920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255326 ((n : ℤ) - A276093 n).toNat

end

end A276088.P9672666801681262920

namespace A276088

/-- `A255326(n-A276093(n))` -/
def P9672666801681262920.Spec : Prop :=
  ∀ n, P9672666801681262920.a n = A276088 n

end A276088

/-! ## A276088.P14462202775551316540

`∑{d}[A278226(A276094(n)), A276084(#)]`
-/

namespace A276088.P14462202775551316540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 (A276094 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A276084 d

end

end A276088.P14462202775551316540

namespace A276088

/-- `∑{d}[A278226(A276094(n)), A276084(#)]` -/
def P14462202775551316540.Spec : Prop :=
  ∀ n, P14462202775551316540.a n = A276088 n

end A276088

/-! ## A276088.P15254543702057596432

`val(A276086(n), A053669(A328613(n)))`
-/

namespace A276088.P15254543702057596432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276086 n).toNat (A053669 (A328613 n).toNat).toNat

end

end A276088.P15254543702057596432

namespace A276088

/-- `val(A276086(n), A053669(A328613(n)))` -/
def P15254543702057596432.Spec : Prop :=
  ∀ n, (P15254543702057596432.a n : ℤ) = A276088 n

end A276088

/-! ## A276088.P6403816263525409507

`A089309(A277022(n))`
-/

namespace A276088.P6403816263525409507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (A277022 n).toNat

end

end A276088.P6403816263525409507

namespace A276088

/-- `A089309(A277022(n))` -/
def P6403816263525409507.Spec : Prop :=
  ∀ n, P6403816263525409507.a n = A276088 n

end A276088

/-!
# A276089: Factorial base representation of n is aerated (and then converted back to decimal): for n = sum_{i=1..} digit(i)*i! (with each digit(i) <= i), a(n) = sum_{i=1..} digit(i)*(2i-1)!.

The programs for A276089, the canonical program `A276089.P15125924825312826793` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276089 has offset 0).

The definition of A276089 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276089.P15125924825312826793

`eq[A275735(n), A275735(A276090(n))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A276089

/-- `eq[A275735(n), A275735(A276090(n))]` -/
def P15125924825312826793.Spec : Prop :=
  ∀ n, (P15125924825312826793.a n : ℤ) = A276089 n

theorem P15125924825312826793.correct : P15125924825312826793.Spec := by
  intro n
  simp only [A276089]

end A276089

/-! ## A276089.P17850404840509935436

`eq[A034968(n), A034968(A276090(n))]`
-/

namespace A276089.P17850404840509935436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034968 (A276090 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276089.P17850404840509935436

namespace A276089

/-- `eq[A034968(n), A034968(A276090(n))]` -/
def P17850404840509935436.Spec : Prop :=
  ∀ n, (P17850404840509935436.a n : ℤ) = A276089 n

end A276089

/-! ## A276089.P7495255180379567114

`A225901(n)+A008616(A287742(n))`
-/

namespace A276089.P7495255180379567114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 n + A008616 (A287742 n).toNat

end

end A276089.P7495255180379567114

namespace A276089

/-- `A225901(n)+A008616(A287742(n))` -/
def P7495255180379567114.Spec : Prop :=
  ∀ n, P7495255180379567114.a n = A276089 n

end A276089

/-!
# A276090: Left inverse of A276089: For n = sum_{i=1..} d(i)*i! (with each d(i) <= i), a(n) = sum_{j=1..} d(2j-1)*j!.

The programs for A276090, the canonical program `A276090.P6791826420892158713` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276090 has offset 0).

The definition of A276090 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276090.P6791826420892158713

`A133872(n*(n-2)+2)+and(6, A002264(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276090

/-- `A133872(n*(n-2)+2)+and(6, A002264(n))` -/
def P6791826420892158713.Spec : Prop :=
  ∀ n, P6791826420892158713.a n = A276090 n

theorem P6791826420892158713.correct : P6791826420892158713.Spec := by
  intro n
  simp only [A276090]

end A276090

/-! ## A276090.P10661126397919716246

`val(A064553(A276076(n)), 2)`
-/

namespace A276090.P10661126397919716246
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A064553 (A276076 n).toNat).toNat 2

end

end A276090.P10661126397919716246

namespace A276090

/-- `val(A064553(A276076(n)), 2)` -/
def P10661126397919716246.Spec : Prop :=
  ∀ n, (P10661126397919716246.a n : ℤ) = A276090 n

end A276090

/-! ## A276090.P18418202685518698902

`xor(floor(n/3), A022003(round(2/3*(n+1)^3)))`
-/

namespace A276090.P18418202685518698902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊(n : ℚ) / 3⌋ (A022003 (SequenceMachineLib.roundAway ((2 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ))).toNat)

end

end A276090.P18418202685518698902

namespace A276090

/-- `xor(floor(n/3), A022003(round(2/3*(n+1)^3)))` -/
def P18418202685518698902.Spec : Prop :=
  ∀ n, P18418202685518698902.a n = A276090 n

end A276090

/-! ## A276090.P8955312852626769043

`∑[A033999(Δ[A004695(n)])]-1`
-/

namespace A276090.P8955312852626769043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A276090.P8955312852626769043

namespace A276090

/-- `∑[A033999(Δ[A004695(n)])]-1` -/
def P8955312852626769043.Spec : Prop :=
  ∀ n, P8955312852626769043.a n = A276090 n

end A276090

/-! ## A276090.P17421963113183595318

`A252736(Δ[record[A331788(n+1)]])`
-/

namespace A276090.P17421963113183595318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331788 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (f1 (n + 1) - f1 n).toNat

end

end A276090.P17421963113183595318

namespace A276090

/-- `A252736(Δ[record[A331788(n+1)]])` -/
def P17421963113183595318.Spec : Prop :=
  ∀ n, P17421963113183595318.a n = A276090 n

end A276090

/-!
# A276091: Numbers obtained by reinterpreting base-2 representation of n in A001563-base (A276326): a(n) = Sum_{k>=0} A030308(n,k)*A001563(k+1).

The programs for A276091, there is no canonical definition to state claims against.
-/

/-! ## A276091.P14866349880898578552

`A225901(A059590(n))`
-/

namespace A276091.P14866349880898578552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A059590 n).toNat

end

end A276091.P14866349880898578552

/-! ## A276091.P7958812688676094112

`A276090(A275959(n))`
-/

namespace A276091.P7958812688676094112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276090 (A275959 n).toNat

end

end A276091.P7958812688676094112

/-! ## A276091.P1026714810223137060

`A276082(n)+A276083(n)-A059590(n)`
-/

namespace A276091.P1026714810223137060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276082 n + (A276083 n - A059590 n)

end

end A276091.P1026714810223137060

/-! ## A276091.P15901378325674090375

`A059590(2*n)-A059590(n)`
-/

namespace A276091.P15901378325674090375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (2 * n) - A059590 n

end

end A276091.P15901378325674090375

/-! ## A276091.P5620679375824861619

`record[A059590(n)-A059590(A110654(n))]`
-/

namespace A276091.P5620679375824861619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n - A059590 (A110654 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276091.P5620679375824861619

/-! ## A276091.P11930989129929743582

`record[A059590(A153733(n))]-A059590(n)`
-/

namespace A276091.P11930989129929743582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 (A153733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A059590 n

end

end A276091.P11930989129929743582

/-! ## A276091.P8653476717891940787

`record[A059590(n)-A059590(A001281(n))]`
-/

namespace A276091.P8653476717891940787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059590 n - A059590 (A001281 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A276091.P8653476717891940787

/-! ## A276091.P8082307756891508729

`A276083(n)+A276009(A276082(n))`
-/

namespace A276091.P8082307756891508729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276083 n + A276009 (A276082 n).toNat

end

end A276091.P8082307756891508729

/-! ## A276091.P7338443751706807163

`lt[A276010(n), 2]`
-/

namespace A276091.P7338443751706807163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276010 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A276091.P7338443751706807163

/-! ## A276091.P9167474633989611054

`eq[A060130(n), A275728(n)]`
-/

namespace A276091.P9167474633989611054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P9167474633989611054

/-! ## A276091.P13519902322866266389

`eq[A060128(n), A276010(n)]`
-/

namespace A276091.P13519902322866266389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P13519902322866266389

/-! ## A276091.P14201082728783364510

`eq[A060500(n), A275728(n)]`
-/

namespace A276091.P14201082728783364510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P14201082728783364510

/-! ## A276091.P3720067274078394472

`eq[A060130(n), A276146(n)]`
-/

namespace A276091.P3720067274078394472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276146 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P3720067274078394472

/-! ## A276091.P452678072916090547

`eq[A060502(n), A276010(n)]`
-/

namespace A276091.P452678072916090547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P452678072916090547

/-! ## A276091.P9094172253930199309

`eq[A060500(n), A276146(n)]`
-/

namespace A276091.P9094172253930199309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060500 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276146 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P9094172253930199309

/-! ## A276091.P3108869357389101469

`eq[A275806(n), A276146(n)]`
-/

namespace A276091.P3108869357389101469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276146 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A276091.P3108869357389101469

/-! ## A276091.P393653986667231101

`eq[2, A014430(A276010(n)+1)]`
-/

namespace A276091.P393653986667231101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014430 (A276010 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A276091.P393653986667231101

/-!
# A276092: a(n) = Product_{i=1..n} prime(i)^(prime(i)-1), a(0)=1.

The programs for A276092, the canonical program `A276092.P18415584103762021999` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276092 has offset 0).

The definition of A276092 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276092.P18415584103762021999

`a(n-1)*A000040(n)^(A000040(n)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276092

/-- `a(n-1)*A000040(n)^(A000040(n)-1)` -/
def P18415584103762021999.Spec : Prop :=
  ∀ n, P18415584103762021999.a n = (A276092 n : ℚ)

end A276092

/-! ## A276092.P7817842246287188744

`∏[record[∏{d}[n+1, #^(#-n)]^n]]`
-/

namespace A276092.P7817842246287188744
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f3 n), (d : ℚ) ^ ((d : ℤ) - (n : ℤ) : ℤ)) ^ n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A276092.P7817842246287188744

namespace A276092

/-- `∏[record[∏{d}[n+1, #^(#-n)]^n]]` -/
def P7817842246287188744.Spec : Prop :=
  ∀ n, P7817842246287188744.a n = (A276092 n : ℚ)

end A276092

/-! ## A276092.P3032078070814858414

`∏[record[ceil((n+1)/∏{p}[n+1, (n+1)/#])^n]]`
-/

namespace A276092.P3032078070814858414
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / (∏ p ∈ Nat.primeFactors (f3 n), (n + 1 : ℚ) / (p : ℚ))⌉ ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A276092.P3032078070814858414

namespace A276092

/-- `∏[record[ceil((n+1)/∏{p}[n+1, (n+1)/#])^n]]` -/
def P3032078070814858414.Spec : Prop :=
  ∀ n, P3032078070814858414.a n = A276092 n

end A276092

/-! ## A276092.P12551409729087064231

`∏[record[A036879(n+1)]]`
-/

namespace A276092.P12551409729087064231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036879 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A276092.P12551409729087064231

namespace A276092

/-- `∏[record[A036879(n+1)]]` -/
def P12551409729087064231.Spec : Prop :=
  ∀ n, P12551409729087064231.a n = A276092 n

end A276092

/-! ## A276092.P7295374574527624976

`∏[record[A073904(n+1)]]`
-/

namespace A276092.P7295374574527624976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073904 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A276092.P7295374574527624976

namespace A276092

/-- `∏[record[A073904(n+1)]]` -/
def P7295374574527624976.Spec : Prop :=
  ∀ n, P7295374574527624976.a n = A276092 n

end A276092

/-!
# A276093: The least significant nonzero digit in primorial base is replaced with zero: a(n) = n - A276094(n), a(0) = 0.

The programs for A276093, the canonical program `A276093.P4864177378374669288` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276093 has offset 0).

The definition of A276093 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A276093.P10515150108157822473

`n-A276094(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276093.P10515150108157822473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A276094 n

end

end A276093.P10515150108157822473

namespace A276093

/-- `n-A276094(n)` -/
def P10515150108157822473.Spec : Prop :=
  ∀ n, P10515150108157822473.a n = A276093 n

/-- Found by the tactic `unfold_references`. -/
theorem P10515150108157822473.correct : P10515150108157822473.Spec := by
  intro n
  simp only [A276093, Nat.add_sub_cancel, A276093.P10515150108157822473.a, A276093.P4864177378374669288.a, A028310, A028310.P18130301328277559831.a, A276094, A276094.P1592037271509669162.a, A276152, A276152.P14487659999332578979.a, A053589, A053589.P322801697897240214.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A002110, A002110.P13704446489392701398.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276093

/-! ## A276093.P14698520178816960093

`abs(A276094(n)+A001489(n))`
-/

namespace A276093.P14698520178816960093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A276094 n + A001489 n|

end

end A276093.P14698520178816960093

namespace A276093

/-- `abs(A276094(n)+A001489(n))` -/
def P14698520178816960093.Spec : Prop :=
  ∀ n, P14698520178816960093.a n = A276093 n

end A276093

/-! ## A276093.P8461623499158179988

`A057428(n)*A276094(n)+n`
-/

namespace A276093.P8461623499158179988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A276094 n + (n : ℤ)

end

end A276093.P8461623499158179988

namespace A276093

/-- `A057428(n)*A276094(n)+n` -/
def P8461623499158179988.Spec : Prop :=
  ∀ n, P8461623499158179988.a n = A276093 n

end A276093

/-! ## A276093.P4864177378374669288

`n-n%A276152(A028310(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A276093

/-- `n-n%A276152(A028310(n))` -/
def P4864177378374669288.Spec : Prop :=
  ∀ n, P4864177378374669288.a n = A276093 n

theorem P4864177378374669288.correct : P4864177378374669288.Spec := by
  intro n
  simp only [A276093]

end A276093

/-! ## A276093.P9439528793171585549

`(n*(A276094(n)+1))%A000027(n+1)`
-/

namespace A276093.P9439528793171585549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * (A276094 n + 1)) (A000027 (n + 1))

end

end A276093.P9439528793171585549

namespace A276093

/-- `(n*(A276094(n)+1))%A000027(n+1)` -/
def P9439528793171585549.Spec : Prop :=
  ∀ n, P9439528793171585549.a n = A276093 n

end A276093

/-! ## A276093.P6538742610249814082

`(A007204(n)+n)%(A276094(n)+A007204(n))`
-/

namespace A276093.P6538742610249814082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007204 n + (n : ℤ)) (A276094 n + A007204 n)

end

end A276093.P6538742610249814082

namespace A276093

/-- `(A007204(n)+n)%(A276094(n)+A007204(n))` -/
def P6538742610249814082.Spec : Prop :=
  ∀ n, P6538742610249814082.a n = A276093 n

end A276093

/-! ## A276093.P7884298652221160868

`(A000040(n+1)+n)%(A276094(n)+A000040(n+1))`
-/

namespace A276093.P7884298652221160868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1) + (n : ℤ)) (A276094 n + A000040 (n + 1))

end

end A276093.P7884298652221160868

namespace A276093

/-- `(A000040(n+1)+n)%(A276094(n)+A000040(n+1))` -/
def P7884298652221160868.Spec : Prop :=
  ∀ n, P7884298652221160868.a n = A276093 n

end A276093

/-! ## A276093.P3996050547809328434

`(A204651(n+1)+n)%(A276094(n)+A204651(n+1))`
-/

namespace A276093.P3996050547809328434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A204651 (n + 1) + (n : ℤ)) (A276094 n + A204651 (n + 1))

end

end A276093.P3996050547809328434

namespace A276093

/-- `(A204651(n+1)+n)%(A276094(n)+A204651(n+1))` -/
def P3996050547809328434.Spec : Prop :=
  ∀ n, P3996050547809328434.a n = A276093 n

end A276093

/-! ## A276093.P2530583869528432761

`A025581(A276094(n)+∑[n])`
-/

namespace A276093.P2530583869528432761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A276094 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A276093.P2530583869528432761

namespace A276093

/-- `A025581(A276094(n)+∑[n])` -/
def P2530583869528432761.Spec : Prop :=
  ∀ n, P2530583869528432761.a n = A276093 n

end A276093

/-! ## A276093.P16061586660218233149

`A196199(A276094(n)²)+n`
-/

namespace A276093.P16061586660218233149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196199 (A276094 n ^ 2).toNat + (n : ℤ)

end

end A276093.P16061586660218233149

namespace A276093

/-- `A196199(A276094(n)²)+n` -/
def P16061586660218233149.Spec : Prop :=
  ∀ n, P16061586660218233149.a n = A276093 n

end A276093

/-!
# A276094: a(n) = n modulo A002110(A257993(n)), a(0) = 0.

The programs for A276094, the canonical program `A276094.P1592037271509669162` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276094 has offset 0).

The definition of A276094 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276093, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A276094.P1592037271509669162

`n-A276093(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A276094

/-- `n-A276093(n)` -/
def P1592037271509669162.Spec : Prop :=
  ∀ n, P1592037271509669162.a n = A276094 n

theorem P1592037271509669162.correct : P1592037271509669162.Spec := by
  intro n
  simp only [A276094]

end A276094

/-! ## A276094.P15591208654835177633

`n%A276152((n-1)%(n+1)+1)`
-/

namespace A276094.P15591208654835177633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A276152 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ) + 1).toNat)

end

end A276094.P15591208654835177633

namespace A276094

/-- `n%A276152((n-1)%(n+1)+1)` -/
def P15591208654835177633.Spec : Prop :=
  ∀ n, P15591208654835177633.a n = A276094 n

end A276094

/-! ## A276094.P15123198022765284907

`n%A276152(A028310(n))`
-/

namespace A276094.P15123198022765284907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A276152 (A028310 n).toNat)

end

end A276094.P15123198022765284907

namespace A276094

/-- `n%A276152(A028310(n))` -/
def P15123198022765284907.Spec : Prop :=
  ∀ n, P15123198022765284907.a n = A276094 n

/-- Found by the tactic `unfold_references`. -/
theorem P15123198022765284907.correct : P15123198022765284907.Spec := by
  intro n
  simp only [A276094, Nat.add_sub_cancel, A276094.P15123198022765284907.a, A276094.P1592037271509669162.a, A028310, A028310.P18130301328277559831.a, A276093, A276093.P4864177378374669288.a, A276152, A276152.P14487659999332578979.a, A053589, A053589.P322801697897240214.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A002110, A002110.P13704446489392701398.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276094

/-! ## A276094.P622551957649786375

`-(A276093(n)+A001489(n))`
-/

namespace A276094.P622551957649786375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A276093 n + A001489 n)

end

end A276094.P622551957649786375

namespace A276094

/-- `-(A276093(n)+A001489(n))` -/
def P622551957649786375.Spec : Prop :=
  ∀ n, P622551957649786375.a n = A276094 n

/-- Found by the tactic `unfold_references`. -/
theorem P622551957649786375.correct : P622551957649786375.Spec := by
  intro n
  simp only [A276094, Nat.add_sub_cancel, A276094.P622551957649786375.a, A276094.P1592037271509669162.a, A001489, A001489.P15233530513763566776.a, A276093, A276093.P4864177378374669288.a, A028310, A028310.P18130301328277559831.a, A276152, A276152.P14487659999332578979.a, A053589, A053589.P322801697897240214.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A002110, A002110.P13704446489392701398.a, A276084, A276084.P15799807898370521007.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A276094

/-! ## A276094.P11812229225147939496

`(n*(A276093(n)+A178334(A178334(n))))%(n+1)`
-/

namespace A276094.P11812229225147939496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * (A276093 n + A178334 (A178334 n).toNat)) (n + 1 : ℤ)

end

end A276094.P11812229225147939496

namespace A276094

/-- `(n*(A276093(n)+A178334(A178334(n))))%(n+1)` -/
def P11812229225147939496.Spec : Prop :=
  ∀ n, P11812229225147939496.a n = A276094 n

end A276094

/-! ## A276094.P7633073218158778063

`Δ[A276093(n)]^(A277330(n)%2)`
-/

namespace A276094.P7633073218158778063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276093 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (Int.tmod (A277330 n) 2 : ℤ)

end

end A276094.P7633073218158778063

namespace A276094

/-- `Δ[A276093(n)]^(A277330(n)%2)` -/
def P7633073218158778063.Spec : Prop :=
  ∀ n, P7633073218158778063.a n = (A276094 n : ℚ)

end A276094

/-! ## A276094.P17173755724520040038

`Δ[A276093(n)]^Δ[A123108(n+1)]`
-/

namespace A276094.P17173755724520040038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276093 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

end

end A276094.P17173755724520040038

namespace A276094

/-- `Δ[A276093(n)]^Δ[A123108(n+1)]` -/
def P17173755724520040038.Spec : Prop :=
  ∀ n, P17173755724520040038.a n = (A276094 n : ℚ)

end A276094

/-!
# A276095: A nonlinear recurrence of order 4: a(1)=a(2)=a(3)=a(4)=1; a(n)=(a(n-1)+a(n-2)+a(n-3))^2/a(n-4).

The programs for A276095, the canonical program `A276095.P7997153681006801748` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276095 has offset 1).

The definition of A276095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276095.P4931063163503381108

`(a(n-1)+a(n-2)+a(n-3))²/a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276095.P4931063163503381108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  (a (n - 1) + a (n - 2) + a (n - 3)) ^ 2 / a (n - 4)

end

end A276095.P4931063163503381108

namespace A276095

/-- `(a(n-1)+a(n-2)+a(n-3))²/a(n-4)` -/
def P4931063163503381108.Spec : Prop :=
  ∀ n, P4931063163503381108.a n = (A276095 (n + 1) : ℚ)

end A276095

/-! ## A276095.P7997153681006801748

`A072878(n+1)²`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276095

/-- `A072878(n+1)²` -/
def P7997153681006801748.Spec : Prop :=
  ∀ n, P7997153681006801748.a n = A276095 (n + 1)

theorem P7997153681006801748.correct : P7997153681006801748.Spec := by
  intro n
  simp only [A276095, Nat.add_sub_cancel]

end A276095

/-! ## A276095.P14284433716880502047

`(A061292(n)/2)²`
-/

namespace A276095.P14284433716880502047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A061292 n : ℚ) / 2) ^ 2

end

end A276095.P14284433716880502047

namespace A276095

/-- `(A061292(n)/2)²` -/
def P14284433716880502047.Spec : Prop :=
  ∀ n, P14284433716880502047.a n = (A276095 (n + 1) : ℚ)

end A276095

/-! ## A276095.P643935610536852238

`A072878(A000027(n+1))^2`
-/

namespace A276095.P643935610536852238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072878 (A000027 (n + 1)).toNat ^ 2

end

end A276095.P643935610536852238

namespace A276095

/-- `A072878(A000027(n+1))^2` -/
def P643935610536852238.Spec : Prop :=
  ∀ n, P643935610536852238.a n = A276095 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P643935610536852238.correct : P643935610536852238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A276095] [A276095.P643935610536852238.a, A276095.P7997153681006801748.a] [A000027, A000027.P10331202704469894836.a, A072878, A072878.P3974231100752503524.a]

end A276095

/-! ## A276095.P16768446487584632666

`A072878(A008620(3*n))^2`
-/

namespace A276095.P16768446487584632666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072878 (A008620 (3 * n)).toNat ^ 2

end

end A276095.P16768446487584632666

namespace A276095

/-- `A072878(A008620(3*n))^2` -/
def P16768446487584632666.Spec : Prop :=
  ∀ n, P16768446487584632666.a n = A276095 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16768446487584632666.correct : P16768446487584632666.Spec := by
  sequence_tactic Tactics.window7_closers_references [A276095] [A276095.P16768446487584632666.a, A276095.P7997153681006801748.a] [A008620, A008620.P16090772857505074278.a, A072878, A072878.P3974231100752503524.a]

end A276095

/-!
# A276097: A nonlinear recurrence of order 5: a(1)=a(2)=a(3)=a(4)=a(5)=1; a(n)=(a(n-1)+a(n-2)+a(n-3)+a(n-4))^2/a(n-5).

The programs for A276097, the canonical program `A276097.P18322687685694777596` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A276097 has offset 1).

The definition of A276097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A276097.P17511827826648633008

`(a(n-1)+a(n-2)+a(n-3)+a(n-4))²/a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A276097.P17511827826648633008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1, 1, 1] fun n a =>
  (a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4)) ^ 2 / a (n - 5)

end

end A276097.P17511827826648633008

namespace A276097

/-- `(a(n-1)+a(n-2)+a(n-3)+a(n-4))²/a(n-5)` -/
def P17511827826648633008.Spec : Prop :=
  ∀ n, P17511827826648633008.a n = (A276097 (n + 1) : ℚ)

end A276097

/-! ## A276097.P18322687685694777596

`A072879(n+1)²`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A276097

/-- `A072879(n+1)²` -/
def P18322687685694777596.Spec : Prop :=
  ∀ n, P18322687685694777596.a n = A276097 (n + 1)

theorem P18322687685694777596.correct : P18322687685694777596.Spec := by
  intro n
  simp only [A276097, Nat.add_sub_cancel]

end A276097

/-! ## A276097.P12764357074552288262

`A072879(Δ[n²]-n)^2`
-/

namespace A276097.P12764357074552288262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072879 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2

end

end A276097.P12764357074552288262

namespace A276097

/-- `A072879(Δ[n²]-n)^2` -/
def P12764357074552288262.Spec : Prop :=
  ∀ n, P12764357074552288262.a n = A276097 (n + 1)

end A276097

/-! ## A276097.P11649393169315732416

`A072879(n+1)*A072879(A000027(n+1))`
-/

namespace A276097.P11649393169315732416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072879 (n + 1) * A072879 (A000027 (n + 1)).toNat

end

end A276097.P11649393169315732416

namespace A276097

/-- `A072879(n+1)*A072879(A000027(n+1))` -/
def P11649393169315732416.Spec : Prop :=
  ∀ n, P11649393169315732416.a n = A276097 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11649393169315732416.correct : P11649393169315732416.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A276097] [A276097.P11649393169315732416.a, A276097.P18322687685694777596.a] [A000027, A000027.P10331202704469894836.a, A072879, A072879.P18026687431420521070.a]

end A276097

/-! ## A276097.P11754529696910249153

`A072879(n+1)*A072879(A080682(n+1))`
-/

namespace A276097.P11754529696910249153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072879 (n + 1) * A072879 (A080682 (n + 1)).toNat

end

end A276097.P11754529696910249153

namespace A276097

/-- `A072879(n+1)*A072879(A080682(n+1))` -/
def P11754529696910249153.Spec : Prop :=
  ∀ n, P11754529696910249153.a n = A276097 (n + 1)

end A276097

/-!
# A276098: a(n) = (7*n)!*(3/2*n)!/((7*n/2)!*(3*n)!*(2*n)!).

The programs for A276098, there is no canonical definition to state claims against.
-/

/-! ## A276098.P3152726517826201887

`A091496(n)/A091527(n)*A262733(n)`
-/

namespace A276098.P3152726517826201887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091496 n : ℚ) / (A091527 n : ℚ) * (A262733 n : ℚ)

end

end A276098.P3152726517826201887

/-! ## A276098.P2284817346066270014

`A262732(n)/A000984(n)*A262733(n)`
-/

namespace A276098.P2284817346066270014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262732 n : ℚ) / (A000984 n : ℚ) * (A262733 n : ℚ)

end

end A276098.P2284817346066270014

/-! ## A276098.P6357954657189365068

`A091496(n)/A275652(n)*A352652(n)`
-/

namespace A276098.P6357954657189365068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091496 n : ℚ) / (A275652 n : ℚ) * (A352652 n : ℚ)

end

end A276098.P6357954657189365068

/-! ## A276098.P13514966265737755701

`A054335(A139276(n)+A062725(n))`
-/

namespace A276098.P13514966265737755701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054335 (A139276 n + A062725 n).toNat

end

end A276098.P13514966265737755701

/-!
# A276099: a(n) = (9*n)!*(5/2*n)!/((9*n/2)!*(5*n)!*(2*n)!).

The programs for A276099, there is no canonical definition to state claims against.
-/

/-! ## A276099.P7559114987038767049

`A005809(n)/A091496(n)*A347858(n)`
-/

namespace A276099.P7559114987038767049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005809 n : ℚ) / (A091496 n : ℚ) * (A347858 n : ℚ)

end

end A276099.P7559114987038767049

