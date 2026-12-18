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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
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
import Seq.B007.C001
import Seq.B008.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A060700: "Anomalous" numbers k such that for even numbers 2k, gcd(2k, lcm(dd(2k)))=2k and not k, where dd(2k) is the first difference set of divisors of 2k.

The programs for A060700, there is no canonical definition to state claims against.
-/

/-! ## A060700.P4683417733243660322

`lt[n+1, A060695(n+1)]+1`
-/

namespace A060700.P4683417733243660322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060695 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A060700.P4683417733243660322

/-! ## A060700.P127382427470753326

`lt[n+1, A060695(A028310(n))]`
-/

namespace A060700.P127382427470753326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060695 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060700.P127382427470753326

/-! ## A060700.P10850372312057841495

`lt[n+1, A060654(2*(n+1))]+1`
-/

namespace A060700.P10850372312057841495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060654 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A060700.P10850372312057841495

/-!
# A060701: Table by antidiagonals of Mahonian numbers T(n,k): permutations of n letters with k inversions.

The programs for A060701, there is no canonical definition to state claims against.
-/

/-! ## A060701.P15020837037434048920

`A177517(1+comp[∑[n]])`
-/

namespace A060701.P15020837037434048920
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A060701.P15020837037434048920

/-! ## A060701.P17945163071258252698

`A177517(A080036(1-char[1]+n))-char[1]`
-/

namespace A060701.P17945163071258252698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A080036 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat).toNat - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A060701.P17945163071258252698

/-! ## A060701.P846441509056889077

`A400198(A389255(n+1))`
-/

namespace A060701.P846441509056889077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400198 (A389255 (n + 1)).toNat

end

end A060701.P846441509056889077

/-! ## A060701.P13189186166158664811

`A342595(A209760(n+2))`
-/

namespace A060701.P13189186166158664811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342595 (A209760 (n + 2)).toNat

end

end A060701.P13189186166158664811

/-!
# A060702: Orders of finite groups that have trivial center.

The programs for A060702, there is no canonical definition to state claims against.
-/

/-! ## A060702.P5945187274159003410

`eq[1, A059806(1+n)]+1`
-/

namespace A060702.P5945187274159003410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060702.P5945187274159003410

/-! ## A060702.P15290234782054484857

`lt[A059806(n+1), 2]+1`
-/

namespace A060702.P15290234782054484857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059806 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A060702.P15290234782054484857

/-! ## A060702.P15288174781720026530

`eq[2, A002262(a(A059806(n)-1))]` with `a(0)=5`
-/

namespace A060702.P15288174781720026530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f2 =>
  A002262 (f2 (A059806 n - 1).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060702.P15288174781720026530

/-! ## A060702.P12830810850382955820

`record[A000027(n+1)/A059806(n+1)]`
-/

namespace A060702.P12830810850382955820
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A059806 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P12830810850382955820

/-! ## A060702.P13849631959484685730

`record[A014684(n+1)/A059806(n+1)]`
-/

namespace A060702.P13849631959484685730
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014684 (n + 1) : ℚ) / (A059806 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P13849631959484685730

/-! ## A060702.P4418655814288485867

`record[(A002264(3*n)+1)/A059806(n+1)]`
-/

namespace A060702.P4418655814288485867
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002264 (3 * n) + 1 : ℚ) / (A059806 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P4418655814288485867

/-! ## A060702.P725572024968001016

`record[A008619(n)/A059806(A008619(n))]`
-/

namespace A060702.P725572024968001016
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008619 n : ℚ) / (A059806 (A008619 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P725572024968001016

/-! ## A060702.P11977210580606712168

`record[A008620(n)/A059806(A008620(n))]`
-/

namespace A060702.P11977210580606712168
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008620 n : ℚ) / (A059806 (A008620 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P11977210580606712168

/-! ## A060702.P7519811480500475422

`record[A008621(n)/A059806(A008621(n))]`
-/

namespace A060702.P7519811480500475422
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008621 n : ℚ) / (A059806 (A008621 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P7519811480500475422

/-! ## A060702.P17078068339295440509

`eq[n, A028310(n)*A059806(A028310(n))]`
-/

namespace A060702.P17078068339295440509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A059806 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060702.P17078068339295440509

/-! ## A060702.P16580515146722605787

`record[A003602(n+1)/A059806(A003602(n+1))]`
-/

namespace A060702.P16580515146722605787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003602 (n + 1) : ℚ) / (A059806 (A003602 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P16580515146722605787

/-! ## A060702.P11114624083198369466

`record[A062298(n+1)/A059806(A062298(n+1))]`
-/

namespace A060702.P11114624083198369466
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062298 (n + 1) : ℚ) / (A059806 (A062298 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P11114624083198369466

/-! ## A060702.P10802493578815908094

`record[(A233583(n+3)-1)/A059806(n+1)]`
-/

namespace A060702.P10802493578815908094
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A233583 (n + 3) - 1 : ℚ) / (A059806 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060702.P10802493578815908094

/-!
# A060704: Singular n X n matrices over GF(2).

The programs for A060704, the canonical program `A060704.P15838284810732561717` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060704 has offset 1).

The definition of A060704 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060704.P15838284810732561717

`2^(n+1)²-A002884(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060704

/-- `2^(n+1)²-A002884(n+1)` -/
def P15838284810732561717.Spec : Prop :=
  ∀ n, P15838284810732561717.a n = A060704 (n + 1)

theorem P15838284810732561717.correct : P15838284810732561717.Spec := by
  intro n
  simp only [A060704, Nat.add_sub_cancel]

end A060704

/-! ## A060704.P11682921486516684085

`∏[A000079(n)]*A114604(n)`
-/

namespace A060704.P11682921486516684085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A114604 n

end

end A060704.P11682921486516684085

namespace A060704

/-- `∏[A000079(n)]*A114604(n)` -/
def P11682921486516684085.Spec : Prop :=
  ∀ n, P11682921486516684085.a n = A060704 (n + 1)

end A060704

/-! ## A060704.P7374667664774698441

`A006125(n+1)*A114604(n)`
-/

namespace A060704.P7374667664774698441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006125 (n + 1) * A114604 n

end

end A060704.P7374667664774698441

namespace A060704

/-- `A006125(n+1)*A114604(n)` -/
def P7374667664774698441.Spec : Prop :=
  ∀ n, P7374667664774698441.a n = A060704 (n + 1)

end A060704

/-! ## A060704.P233664173995391703

`(A126884(n)-1)*A114604(n)`
-/

namespace A060704.P233664173995391703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A126884 n - 1) * A114604 n

end

end A060704.P233664173995391703

namespace A060704

/-- `(A126884(n)-1)*A114604(n)` -/
def P233664173995391703.Spec : Prop :=
  ∀ n, P233664173995391703.a n = A060704 (n + 1)

end A060704

/-! ## A060704.P4476556721933064018

`A000079(A000217(n))*A114604(n)`
-/

namespace A060704.P4476556721933064018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A000217 n).toNat * A114604 n

end

end A060704.P4476556721933064018

namespace A060704

/-- `A000079(A000217(n))*A114604(n)` -/
def P4476556721933064018.Spec : Prop :=
  ∀ n, P4476556721933064018.a n = A060704 (n + 1)

end A060704

/-!
# A060705: Singular n X n matrices over GF(3).

The programs for A060705, there is no canonical definition to state claims against.
-/

/-! ## A060705.P10005310971461313617

`3^(n+1)²-A053290(n+1)`
-/

namespace A060705.P10005310971461313617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) ^ 2 : ℤ) - A053290 (n + 1)

end

end A060705.P10005310971461313617

/-!
# A060706: For n >= 1 a(n) is the size of the conjugacy class in the symmetric group S_(4n) consisting of permutations whose cycle decomposition is a product of n disjoint 4-cycles.

The programs for A060706, the canonical program `A060706.P13181574498493673248` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060706 has offset 0).

The definition of A060706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060706.P13181574498493673248

`(4*n)!/(n!*4^n)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060706

/-- `(4*n)!/(n!*4^n)` -/
def P13181574498493673248.Spec : Prop :=
  ∀ n, P13181574498493673248.a n = (A060706 n : ℚ)

end A060706

/-! ## A060706.P12338926255452909147

`(4*n-1)*(4*n-3)*(4*n-2)*a(n-1)` with `a(0)=1`
-/

namespace A060706.P12338926255452909147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((4 * n : ℤ) - 1) * (((4 * n : ℤ) - 3) * (((4 * n : ℤ) - 2) * a (n - 1)))

end

end A060706.P12338926255452909147

namespace A060706

/-- `(4*n-1)*(4*n-3)*(4*n-2)*a(n-1)` -/
def P12338926255452909147.Spec : Prop :=
  ∀ n, P12338926255452909147.a n = A060706 n

end A060706

/-! ## A060706.P8750432243962570732

`lcm(A002867(n), A139541(n))`
-/

namespace A060706.P8750432243962570732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002867 n) (A139541 n)

end

end A060706.P8750432243962570732

namespace A060706

/-- `lcm(A002867(n), A139541(n))` -/
def P8750432243962570732.Spec : Prop :=
  ∀ n, (P8750432243962570732.a n : ℤ) = A060706 n

end A060706

/-! ## A060706.P9730257025441014337

`Δ[A000225(n)]*A139541(n)`
-/

namespace A060706.P9730257025441014337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A139541 n

end

end A060706.P9730257025441014337

namespace A060706

/-- `Δ[A000225(n)]*A139541(n)` -/
def P9730257025441014337.Spec : Prop :=
  ∀ n, P9730257025441014337.a n = A060706 n

end A060706

/-! ## A060706.P3618901033028080927

`A001147(2*n)*A001813(n)`
-/

namespace A060706.P3618901033028080927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (2 * n) * A001813 n

end

end A060706.P3618901033028080927

namespace A060706

/-- `A001147(2*n)*A001813(n)` -/
def P3618901033028080927.Spec : Prop :=
  ∀ n, P3618901033028080927.a n = A060706 n

end A060706

/-!
# A060710: Number of subgroups of dihedral group with 2n elements, counting conjugate subgroups only once, i.e., conjugacy classes of subgroups of the dihedral group.

The programs for A060710, the canonical program `A060710.P6435748960884258882` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060710 has offset 1).

The definition of A060710 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060710.P6435748960884258882

`∑{d}[n+1, 3-#%2]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060710

/-- `∑{d}[n+1, 3-#%2]` -/
def P6435748960884258882.Spec : Prop :=
  ∀ n, P6435748960884258882.a n = A060710 (n + 1)

theorem P6435748960884258882.correct : P6435748960884258882.Spec := by
  intro n
  simp only [A060710, Nat.add_sub_cancel]

end A060710

/-! ## A060710.P8149363751537340833

`4*A000005(n+1)-A000005(2*(n+1))`
-/

namespace A060710.P8149363751537340833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000005 (n + 1) - A000005 (2 * (n + 1))

end

end A060710.P8149363751537340833

namespace A060710

/-- `4*A000005(n+1)-A000005(2*(n+1))` -/
def P8149363751537340833.Spec : Prop :=
  ∀ n, P8149363751537340833.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P1684807478659057822

`∑{d}[1+n, gcd(2, #)+1]`
-/

namespace A060710.P1684807478659057822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (Nat.gcd 2 d + 1)

end

end A060710.P1684807478659057822

namespace A060710

/-- `∑{d}[1+n, gcd(2, #)+1]` -/
def P1684807478659057822.Spec : Prop :=
  ∀ n, (P1684807478659057822.a n : ℤ) = A060710 (n + 1)

end A060710

/-! ## A060710.P1271752296311582313

`∑{d}[n+1, 3-and(1, #)]`
-/

namespace A060710.P1271752296311582313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (3 - (Nat.land 1 d : ℤ))

end

end A060710.P1271752296311582313

namespace A060710

/-- `∑{d}[n+1, 3-and(1, #)]` -/
def P1271752296311582313.Spec : Prop :=
  ∀ n, P1271752296311582313.a n = A060710 (n + 1)

/-- Found by the tactic `unfold_simp`. -/
theorem P1271752296311582313.correct : P1271752296311582313.Spec := by
  intro n
  simp only [A060710, Nat.add_sub_cancel, A060710.P1271752296311582313.f1, A060710.P1271752296311582313.a, A060710.P6435748960884258882.f1, A060710.P6435748960884258882.a, SequenceMachineLib.memo_apply]
  try simp

end A060710

/-! ## A060710.P14470514535370844947

`∑{d}[n+1, 1-or(#, -2)]`
-/

namespace A060710.P14470514535370844947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - Int.lor (d : ℤ) (-2))

end

end A060710.P14470514535370844947

namespace A060710

/-- `∑{d}[n+1, 1-or(#, -2)]` -/
def P14470514535370844947.Spec : Prop :=
  ∀ n, P14470514535370844947.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P8817489197309006480

`∑{d}[n+1, (#+1)%2+2]`
-/

namespace A060710.P8817489197309006480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d + 1) % 2 + 2)

end

end A060710.P8817489197309006480

namespace A060710

/-- `∑{d}[n+1, (#+1)%2+2]` -/
def P8817489197309006480.Spec : Prop :=
  ∀ n, (P8817489197309006480.a n : ℤ) = A060710 (n + 1)

end A060710

/-! ## A060710.P13264404928179495644

`∑{d}[n+1, A010693(#-1)]`
-/

namespace A060710.P13264404928179495644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010693 (d - 1)

end

end A060710.P13264404928179495644

namespace A060710

/-- `∑{d}[n+1, A010693(#-1)]` -/
def P13264404928179495644.Spec : Prop :=
  ∀ n, P13264404928179495644.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P18151775416097001189

`A069735(n+1)+A000005(n+1)`
-/

namespace A060710.P18151775416097001189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069735 (n + 1) + A000005 (n + 1)

end

end A060710.P18151775416097001189

namespace A060710

/-- `A069735(n+1)+A000005(n+1)` -/
def P18151775416097001189.Spec : Prop :=
  ∀ n, P18151775416097001189.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P12184269166450287259

`A183063(n+1)+A062011(n+1)`
-/

namespace A060710.P12184269166450287259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (n + 1) + A062011 (n + 1)

end

end A060710.P12184269166450287259

namespace A060710

/-- `A183063(n+1)+A062011(n+1)` -/
def P12184269166450287259.Spec : Prop :=
  ∀ n, P12184269166450287259.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P16895864609182042859

`∑{d}[n+1, A020639(A020639(#)+1)]`
-/

namespace A060710.P16895864609182042859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A020639 (A020639 d + 1).toNat

end

end A060710.P16895864609182042859

namespace A060710

/-- `∑{d}[n+1, A020639(A020639(#)+1)]` -/
def P16895864609182042859.Spec : Prop :=
  ∀ n, P16895864609182042859.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P12189914384206787486

`A114003(n+1)+A183063(n+1)+1`
-/

namespace A060710.P12189914384206787486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114003 (n + 1) + (A183063 (n + 1) + 1)

end

end A060710.P12189914384206787486

namespace A060710

/-- `A114003(n+1)+A183063(n+1)+1` -/
def P12189914384206787486.Spec : Prop :=
  ∀ n, P12189914384206787486.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P15052312402661377862

`A183063(n+1)+2*A000005(n+1)`
-/

namespace A060710.P15052312402661377862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (n + 1) + 2 * A000005 (n + 1)

end

end A060710.P15052312402661377862

namespace A060710

/-- `A183063(n+1)+2*A000005(n+1)` -/
def P15052312402661377862.Spec : Prop :=
  ∀ n, P15052312402661377862.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P6784611627978218713

`A320111(2*(n+1))+A069735(n+1)`
-/

namespace A060710.P6784611627978218713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * (n + 1)) + A069735 (n + 1)

end

end A060710.P6784611627978218713

namespace A060710

/-- `A320111(2*(n+1))+A069735(n+1)` -/
def P6784611627978218713.Spec : Prop :=
  ∀ n, P6784611627978218713.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P15938693556702520637

`A145154(n+1)-A000005(2*(n+1))`
-/

namespace A060710.P15938693556702520637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145154 (n + 1) - A000005 (2 * (n + 1))

end

end A060710.P15938693556702520637

namespace A060710

/-- `A145154(n+1)-A000005(2*(n+1))` -/
def P15938693556702520637.Spec : Prop :=
  ∀ n, P15938693556702520637.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P6007606284686220394

`2*A069735(n+1)-A183063(n+1)`
-/

namespace A060710.P6007606284686220394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A069735 (n + 1) - A183063 (n + 1)

end

end A060710.P6007606284686220394

namespace A060710

/-- `2*A069735(n+1)-A183063(n+1)` -/
def P6007606284686220394.Spec : Prop :=
  ∀ n, P6007606284686220394.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P15396037799989381122

`∑{d}[n+1, A000005(#)*A033322((n+1)/#)]`
-/

namespace A060710.P15396037799989381122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A033322 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060710.P15396037799989381122

namespace A060710

/-- `∑{d}[n+1, A000005(#)*A033322((n+1)/#)]` -/
def P15396037799989381122.Spec : Prop :=
  ∀ n, P15396037799989381122.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P1624791702252228113

`∑{d}[n+1, A176059(#)]`
-/

namespace A060710.P1624791702252228113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A176059 d

end

end A060710.P1624791702252228113

namespace A060710

/-- `∑{d}[n+1, A176059(#)]` -/
def P1624791702252228113.Spec : Prop :=
  ∀ n, P1624791702252228113.a n = A060710 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1624791702252228113.correct : P1624791702252228113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060710] [A060710.P1624791702252228113.f1, A060710.P1624791702252228113.a, A060710.P6435748960884258882.f1, A060710.P6435748960884258882.a] [A176059, A176059.P3242393250982034900.a]

end A060710

/-! ## A060710.P1253242263194964517

`A145390(2*(n+1))+A000005(n+1)`
-/

namespace A060710.P1253242263194964517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145390 (2 * (n + 1)) + A000005 (n + 1)

end

end A060710.P1253242263194964517

namespace A060710

/-- `A145390(2*(n+1))+A000005(n+1)` -/
def P1253242263194964517.Spec : Prop :=
  ∀ n, P1253242263194964517.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P15354322231465433026

`A094572(2*(n+1))+A000005(2*(n+1))`
-/

namespace A060710.P15354322231465433026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094572 (2 * (n + 1)) + A000005 (2 * (n + 1))

end

end A060710.P15354322231465433026

namespace A060710

/-- `A094572(2*(n+1))+A000005(2*(n+1))` -/
def P15354322231465433026.Spec : Prop :=
  ∀ n, P15354322231465433026.a n = A060710 (n + 1)

end A060710

/-! ## A060710.P6489887810875064786

`A183063(2*(n+1))+A145390(2*(n+1))`
-/

namespace A060710.P6489887810875064786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * (n + 1)) + A145390 (2 * (n + 1))

end

end A060710.P6489887810875064786

namespace A060710

/-- `A183063(2*(n+1))+A145390(2*(n+1))` -/
def P6489887810875064786.Spec : Prop :=
  ∀ n, P6489887810875064786.a n = A060710 (n + 1)

end A060710

/-!
# A060711: Smallest number whose sum of digits is n^4.

The programs for A060711, there is no canonical definition to state claims against.
-/

/-! ## A060711.P2799826517671665250

`A061104((n+1)²)`
-/

namespace A060711.P2799826517671665250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061104 ((n + 1) ^ 2)

end

end A060711.P2799826517671665250

/-!
# A060712: Smallest number whose sum of digits is 3^n.

The programs for A060712, there is no canonical definition to state claims against.
-/

/-! ## A060712.P12798451718721759791

`A002998(3^n)`
-/

namespace A060712.P12798451718721759791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002998 (3 ^ n)

end

end A060712.P12798451718721759791

/-! ## A060712.P18429546728353017407

`A010785(3^n)`
-/

namespace A060712.P18429546728353017407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 (3 ^ n)

end

end A060712.P18429546728353017407

/-! ## A060712.P7694068462905985096

`A051885(3^n)`
-/

namespace A060712.P7694068462905985096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051885 (3 ^ n)

end

end A060712.P7694068462905985096

/-!
# A060713: Smallest number whose sum of digits is 5^n.

The programs for A060713, there is no canonical definition to state claims against.
-/

/-! ## A060713.P11438452613908133075

`A051885(5^n)`
-/

namespace A060713.P11438452613908133075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051885 (5 ^ n)

end

end A060713.P11438452613908133075

/-!
# A060714: a(n) = a(n-1) + a(n-1 minus the number of terms of the same parity as n so far).

The programs for A060714, there is no canonical definition to state claims against.
-/

/-! ## A060714.P3609546968137896685

`A276611(A026563(n+1)*A051038(n+1))`
-/

namespace A060714.P3609546968137896685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276611 (A026563 (n + 1) * A051038 (n + 1)).toNat

end

end A060714.P3609546968137896685

/-!
# A060715: Number of primes between n and 2n exclusive.

The programs for A060715, the canonical program `A060715.P10531387244247681265` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060715 has offset 1).

The definition of A060715 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060715.P10531387244247681265

`A000720(2*(n+1)-1)-A000720(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060715

/-- `A000720(2*(n+1)-1)-A000720(n+1)` -/
def P10531387244247681265.Spec : Prop :=
  ∀ n, P10531387244247681265.a n = A060715 (n + 1)

theorem P10531387244247681265.correct : P10531387244247681265.Spec := by
  intro n
  simp only [A060715, Nat.add_sub_cancel]

end A060715

/-! ## A060715.P15575164228435355581

`∑{#}[((n+1)²+n+1-2)/2-((n+1)²-(n+1)+2)/2, A010051(A128076(#+((n+1)²-(n+1)+2)/2))]`
-/

namespace A060715.P15575164228435355581
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 + (n + 1) : ℤ) - 2 : ℚ) / 2 - (((n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (SequenceMachineLib.roundAway (f1 n) + 1).toNat, A010051 (A128076 (SequenceMachineLib.roundAway ((k : ℚ) + (((n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 2 : ℚ) / 2)).toNat).toNat

end

end A060715.P15575164228435355581

namespace A060715

/-- `∑{#}[((n+1)²+n+1-2)/2-((n+1)²-(n+1)+2)/2, A010051(A128076(#+((n+1)²-(n+1)+2)/2))]` -/
def P15575164228435355581.Spec : Prop :=
  ∀ n, P15575164228435355581.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P525964874887166956

`n-A307912(1+n)`
-/

namespace A060715.P525964874887166956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A307912 (1 + n)

end

end A060715.P525964874887166956

namespace A060715

/-- `n-A307912(1+n)` -/
def P525964874887166956.Spec : Prop :=
  ∀ n, P525964874887166956.a n = A060715 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P525964874887166956.correct : P525964874887166956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060715] [A060715.P525964874887166956.a, A060715.P10531387244247681265.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A307912, A307912.P16465390736337672115.a]

end A060715

/-! ## A060715.P15986016113118168360

`min(A108954(n+1), n)`
-/

namespace A060715.P15986016113118168360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A108954 (n + 1)) (n : ℤ)

end

end A060715.P15986016113118168360

namespace A060715

/-- `min(A108954(n+1), n)` -/
def P15986016113118168360.Spec : Prop :=
  ∀ n, P15986016113118168360.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P4161531478642699054

`(n+2)%(A376759(n+1)+1)`
-/

namespace A060715.P4161531478642699054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 2 : ℤ) (A376759 (n + 1) + 1)

end

end A060715.P4161531478642699054

namespace A060715

/-- `(n+2)%(A376759(n+1)+1)` -/
def P4161531478642699054.Spec : Prop :=
  ∀ n, P4161531478642699054.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P977027479014206642

`A056171(2*(n+1))%(1+n)`
-/

namespace A060715.P977027479014206642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056171 (2 * (n + 1))) (1 + n : ℤ)

end

end A060715.P977027479014206642

namespace A060715

/-- `A056171(2*(n+1))%(1+n)` -/
def P977027479014206642.Spec : Prop :=
  ∀ n, P977027479014206642.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P10852086713453862697

`A056171(A103517(n))`
-/

namespace A060715.P10852086713453862697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (A103517 n).toNat

end

end A060715.P10852086713453862697

namespace A060715

/-- `A056171(A103517(n))` -/
def P10852086713453862697.Spec : Prop :=
  ∀ n, P10852086713453862697.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P14765342362286880401

`A101264(n)+A077463(n+1)`
-/

namespace A060715.P14765342362286880401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 n + A077463 (n + 1)

end

end A060715.P14765342362286880401

namespace A060715

/-- `A101264(n)+A077463(n+1)` -/
def P14765342362286880401.Spec : Prop :=
  ∀ n, P14765342362286880401.a n = A060715 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14765342362286880401.correct : P14765342362286880401.Spec := by
  intro n
  simp only [A060715, Nat.add_sub_cancel, A060715.P14765342362286880401.a, A060715.P10531387244247681265.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A077463, A077463.P3404474754757640182.a, A101264, A101264.P9977125953316836564.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060715

/-! ## A060715.P13933426487689209876

`A099801(n)-A000720(n+1)`
-/

namespace A060715.P13933426487689209876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 n - A000720 (n + 1)

end

end A060715.P13933426487689209876

namespace A060715

/-- `A099801(n)-A000720(n+1)` -/
def P13933426487689209876.Spec : Prop :=
  ∀ n, P13933426487689209876.a n = A060715 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13933426487689209876.correct : P13933426487689209876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060715] [A060715.P13933426487689209876.a, A060715.P10531387244247681265.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A099801, A099801.P5122847261811021280.a]

end A060715

/-! ## A060715.P16261913295634645643

`A108954(n+1)-A000007(n)`
-/

namespace A060715.P16261913295634645643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (n + 1) - A000007 n

end

end A060715.P16261913295634645643

namespace A060715

/-- `A108954(n+1)-A000007(n)` -/
def P16261913295634645643.Spec : Prop :=
  ∀ n, P16261913295634645643.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P8626340754736997378

`A057427(n)*A108954(n+1)`
-/

namespace A060715.P8626340754736997378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A108954 (n + 1)

end

end A060715.P8626340754736997378

namespace A060715

/-- `A057427(n)*A108954(n+1)` -/
def P8626340754736997378.Spec : Prop :=
  ∀ n, P8626340754736997378.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P9099865099406675777

`A108954(n+1)%A000156(n)`
-/

namespace A060715.P9099865099406675777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108954 (n + 1)) (A000156 n)

end

end A060715.P9099865099406675777

namespace A060715

/-- `A108954(n+1)%A000156(n)` -/
def P9099865099406675777.Spec : Prop :=
  ∀ n, P9099865099406675777.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P13317733339873936681

`and(A003817(n), A108954(n+1))`
-/

namespace A060715.P13317733339873936681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003817 n) (A108954 (n + 1))

end

end A060715.P13317733339873936681

namespace A060715

/-- `and(A003817(n), A108954(n+1))` -/
def P13317733339873936681.Spec : Prop :=
  ∀ n, P13317733339873936681.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P13842908511999052783

`and(A057428(n), A108954(n+1))`
-/

namespace A060715.P13842908511999052783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A108954 (n + 1))

end

end A060715.P13842908511999052783

namespace A060715

/-- `and(A057428(n), A108954(n+1))` -/
def P13842908511999052783.Spec : Prop :=
  ∀ n, P13842908511999052783.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P10229881698578109211

`and(A108954(n+1), A134824(n))`
-/

namespace A060715.P10229881698578109211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108954 (n + 1)) (A134824 n)

end

end A060715.P10229881698578109211

namespace A060715

/-- `and(A108954(n+1), A134824(n))` -/
def P10229881698578109211.Spec : Prop :=
  ∀ n, P10229881698578109211.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P10581007485109841961

`A099801(n)-∑[A010051(n+1)]`
-/

namespace A060715.P10581007485109841961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060715.P10581007485109841961

namespace A060715

/-- `A099801(n)-∑[A010051(n+1)]` -/
def P10581007485109841961.Spec : Prop :=
  ∀ n, P10581007485109841961.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P3817994759512179865

`A035250(n+1)-A080339(n+1)`
-/

namespace A060715.P3817994759512179865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035250 (n + 1) - A080339 (n + 1)

end

end A060715.P3817994759512179865

namespace A060715

/-- `A035250(n+1)-A080339(n+1)` -/
def P3817994759512179865.Spec : Prop :=
  ∀ n, P3817994759512179865.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P14066291894559302423

`A014085(n+1)-A143223(n+1)`
-/

namespace A060715.P14066291894559302423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 (n + 1) - A143223 (n + 1)

end

end A060715.P14066291894559302423

namespace A060715

/-- `A014085(n+1)-A143223(n+1)` -/
def P14066291894559302423.Spec : Prop :=
  ∀ n, P14066291894559302423.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P6265552848989868836

`A263995(n+1)%A027424(n+1)`
-/

namespace A060715.P6265552848989868836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A263995 (n + 1)) (A027424 (n + 1))

end

end A060715.P6265552848989868836

namespace A060715

/-- `A263995(n+1)%A027424(n+1)` -/
def P6265552848989868836.Spec : Prop :=
  ∀ n, P6265552848989868836.a n = A060715 (n + 1)

end A060715

/-! ## A060715.P8092346239471413770

`A108954(n+1)-A010051(2*(n+1))`
-/

namespace A060715.P8092346239471413770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (n + 1) - A010051 (2 * (n + 1))

end

end A060715.P8092346239471413770

namespace A060715

/-- `A108954(n+1)-A010051(2*(n+1))` -/
def P8092346239471413770.Spec : Prop :=
  ∀ n, P8092346239471413770.a n = A060715 (n + 1)

end A060715

/-!
# A060716: Singular n X n matrices over GF(4).

The programs for A060716, there is no canonical definition to state claims against.
-/

/-! ## A060716.P14456992230897571176

`4^(n+1)²-A053291(n+1)`
-/

namespace A060716.P14456992230897571176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) ^ 2 : ℤ) - A053291 (n + 1)

end

end A060716.P14456992230897571176

/-!
# A060717: Degrees of irreducible representations of alternating group A_14.

The programs for A060717, there is no canonical definition to state claims against.
-/

/-! ## A060717.P13830352586160096641

`A059796(2*A077342(n+1))`
-/

namespace A060717.P13830352586160096641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059796 (2 * A077342 (n + 1)).toNat

end

end A060717.P13830352586160096641

/-! ## A060717.P2627033459588654877

`A059796(A322131(n+1))`
-/

namespace A060717.P2627033459588654877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059796 (A322131 (n + 1)).toNat

end

end A060717.P2627033459588654877

/-! ## A060717.P10722970401223020323

`A059796(A137507(n))`
-/

namespace A060717.P10722970401223020323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059796 (A137507 n).toNat

end

end A060717.P10722970401223020323

/-!
# A060719: a(0) = 1; a(n+1) = a(n) + Sum_{i=0..n} binomial(n,i)*(a(i)+1).

The programs for A060719, the canonical program `A060719.P11085370016026004915` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060719 has offset 0).

The definition of A060719 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060719.P12682142624806883971

`A186021(n+1)-1`
-/

namespace A060719.P12682142624806883971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186021 (n + 1) - 1

end

end A060719.P12682142624806883971

namespace A060719

/-- `A186021(n+1)-1` -/
def P12682142624806883971.Spec : Prop :=
  ∀ n, P12682142624806883971.a n = A060719 n

/-- Found by the tactic `unfold_references`. -/
theorem P12682142624806883971.correct : P12682142624806883971.Spec := by
  intro n
  simp only [A060719, Nat.add_sub_cancel, A060719.P12682142624806883971.a, A060719.P11085370016026004915.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A186021, A186021.P5430988731024433933.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060719

/-! ## A060719.P11085370016026004915

`2*A000110(n+1)-1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060719

/-- `2*A000110(n+1)-1` -/
def P11085370016026004915.Spec : Prop :=
  ∀ n, P11085370016026004915.a n = A060719 n

theorem P11085370016026004915.correct : P11085370016026004915.Spec := by
  intro n
  simp only [A060719]

end A060719

/-! ## A060719.P5392404543539219929

`A136791(∑[n+1])`
-/

namespace A060719.P5392404543539219929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136791 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060719.P5392404543539219929

namespace A060719

/-- `A136791(∑[n+1])` -/
def P5392404543539219929.Spec : Prop :=
  ∀ n, P5392404543539219929.a n = A060719 n

end A060719

/-! ## A060719.P6116275063898213920

`∑[abs(Δ[A186021(n)])]`
-/

namespace A060719.P6116275063898213920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186021 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060719.P6116275063898213920

namespace A060719

/-- `∑[abs(Δ[A186021(n)])]` -/
def P6116275063898213920.Spec : Prop :=
  ∀ n, P6116275063898213920.a n = A060719 n

end A060719

/-! ## A060719.P4965801761988436170

`2*A011972(∑[n])-1`
-/

namespace A060719.P4965801761988436170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011972 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A060719.P4965801761988436170

namespace A060719

/-- `2*A011972(∑[n])-1` -/
def P4965801761988436170.Spec : Prop :=
  ∀ n, P4965801761988436170.a n = A060719 n

end A060719

/-! ## A060719.P16073852443068194448

`2*A123346(∑[n])-1`
-/

namespace A060719.P16073852443068194448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123346 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A060719.P16073852443068194448

namespace A060719

/-- `2*A123346(∑[n])-1` -/
def P16073852443068194448.Spec : Prop :=
  ∀ n, P16073852443068194448.a n = A060719 n

end A060719

/-! ## A060719.P6197203956106171489

`record[2*A095149(n)-1]`
-/

namespace A060719.P6197203956106171489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095149 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060719.P6197203956106171489

namespace A060719

/-- `record[2*A095149(n)-1]` -/
def P6197203956106171489.Spec : Prop :=
  ∀ n, P6197203956106171489.a n = A060719 n

end A060719

/-! ## A060719.P11105253756480962982

`record[2*A108087(n)-1]`
-/

namespace A060719.P11105253756480962982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108087 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060719.P11105253756480962982

namespace A060719

/-- `record[2*A108087(n)-1]` -/
def P11105253756480962982.Spec : Prop :=
  ∀ n, P11105253756480962982.a n = A060719 n

end A060719

/-! ## A060719.P8104397300358236674

`record[2*A123346(n)-1]`
-/

namespace A060719.P8104397300358236674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123346 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060719.P8104397300358236674

namespace A060719

/-- `record[2*A123346(n)-1]` -/
def P8104397300358236674.Spec : Prop :=
  ∀ n, P8104397300358236674.a n = A060719 n

end A060719

/-! ## A060719.P8868733748605783145

`record[2*A186020(n)-1]`
-/

namespace A060719.P8868733748605783145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A186020 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060719.P8868733748605783145

namespace A060719

/-- `record[2*A186020(n)-1]` -/
def P8868733748605783145.Spec : Prop :=
  ∀ n, P8868733748605783145.a n = A060719 n

end A060719

/-!
# A060722: a(n) = 3^(n^2).

The programs for A060722, the canonical program `A060722.P2589213307438030463` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060722 has offset 0).

The definition of A060722 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n²` (program `A060722.P2589213307438030463`, by `A060722.P2589213307438030463.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060722.P2589213307438030463

`3^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060722

/-- `3^n²` -/
def P2589213307438030463.Spec : Prop :=
  ∀ n, (P2589213307438030463.a n : ℤ) = A060722 n

theorem P2589213307438030463.correct : P2589213307438030463.Spec := by
  intro n
  simp only [A060722]

end A060722

/-!
# A060723: a(n) is the denominator of r(n) where r(n) is the sequence of rational numbers defined by the recursion: r(0) = 0, r(1) = 1 and for n>1 r(n) = r(n-1) + r(n-2)/2. From this definition it is clear that a(n) is always a power of 2 (see A060755).

The programs for A060723, the canonical program `A060723.P17724226130501470945` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060723 has offset 0).

The definition of A060723 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 666 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060723.P14718883463402650122

`2^A060755(n)`
-/

namespace A060723.P14718883463402650122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A060755 n : ℤ)

end

end A060723.P14718883463402650122

namespace A060723

/-- `2^A060755(n)` -/
def P14718883463402650122.Spec : Prop :=
  ∀ n, P14718883463402650122.a n = (A060723 n : ℚ)

end A060723

/-! ## A060723.P2900454580228377306

`A000079(A060755(n))`
-/

namespace A060723.P2900454580228377306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A060755 n).toNat

end

end A060723.P2900454580228377306

namespace A060723

/-- `A000079(A060755(n))` -/
def P2900454580228377306.Spec : Prop :=
  ∀ n, P2900454580228377306.a n = A060723 n

end A060723

/-! ## A060723.P8254270071815917514

`A011782(A060755(n)+1)`
-/

namespace A060723.P8254270071815917514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A060755 n + 1).toNat

end

end A060723.P8254270071815917514

namespace A060723

/-- `A011782(A060755(n)+1)` -/
def P8254270071815917514.Spec : Prop :=
  ∀ n, P8254270071815917514.a n = A060723 n

end A060723

/-! ## A060723.P8058668585438343255

`A131577(A060755(n)+1)`
-/

namespace A060723.P8058668585438343255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A060755 n + 1).toNat

end

end A060723.P8058668585438343255

namespace A060723

/-- `A131577(A060755(n)+1)` -/
def P8058668585438343255.Spec : Prop :=
  ∀ n, P8058668585438343255.a n = A060723 n

end A060723

/-! ## A060723.P17724226130501470945

`2^floor(n/2)/gcd(2^floor(n/2), or(2*n, n%4))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060723

/-- `2^floor(n/2)/gcd(2^floor(n/2), or(2*n, n%4))` -/
def P17724226130501470945.Spec : Prop :=
  ∀ n, P17724226130501470945.a n = (A060723 n : ℚ)

end A060723

/-! ## A060723.P10031630102465645042

`A016116(n)/gcd(A016116(n), A048788(n))`
-/

namespace A060723.P10031630102465645042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016116 n : ℚ) / (Int.gcd (A016116 n) (A048788 n) : ℚ)

end

end A060723.P10031630102465645042

namespace A060723

/-- `A016116(n)/gcd(A016116(n), A048788(n))` -/
def P10031630102465645042.Spec : Prop :=
  ∀ n, P10031630102465645042.a n = (A060723 n : ℚ)

end A060723

/-! ## A060723.P14424275701892756433

`A011782(n)/A011782(n-A060755(n))`
-/

namespace A060723.P14424275701892756433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 n : ℚ) / (A011782 ((n : ℤ) - A060755 n).toNat : ℚ)

end

end A060723.P14424275701892756433

namespace A060723

/-- `A011782(n)/A011782(n-A060755(n))` -/
def P14424275701892756433.Spec : Prop :=
  ∀ n, P14424275701892756433.a n = (A060723 n : ℚ)

end A060723

/-! ## A060723.P12582752921296205880

`A011782(n)/gcd(A002605(n), A011782(n))`
-/

namespace A060723.P12582752921296205880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 n : ℚ) / (Int.gcd (A002605 n) (A011782 n) : ℚ)

end

end A060723.P12582752921296205880

namespace A060723

/-- `A011782(n)/gcd(A002605(n), A011782(n))` -/
def P12582752921296205880.Spec : Prop :=
  ∀ n, P12582752921296205880.a n = (A060723 n : ℚ)

end A060723

/-! ## A060723.P15921961323047734290

`A026150(n)/gcd(A001353(n), A026150(n))`
-/

namespace A060723.P15921961323047734290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026150 n : ℚ) / (Int.gcd (A001353 n) (A026150 n) : ℚ)

end

end A060723.P15921961323047734290

namespace A060723

/-- `A026150(n)/gcd(A001353(n), A026150(n))` -/
def P15921961323047734290.Spec : Prop :=
  ∀ n, P15921961323047734290.a n = (A060723 n : ℚ)

end A060723

/-!
# A060724: Number of subgroups of the group C_n X C_n (where C_n is the cyclic group of order n).

The programs for A060724, the canonical program `A060724.P14364815665599411484` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060724 has offset 1).

The definition of A060724 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060724.P14364815665599411484

`∑{#}[n, A000005(gcd(#+1, n+1))²]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060724

/-- `∑{#}[n, A000005(gcd(#+1, n+1))²]` -/
def P14364815665599411484.Spec : Prop :=
  ∀ n, P14364815665599411484.a n = A060724 (n + 1)

theorem P14364815665599411484.correct : P14364815665599411484.Spec := by
  intro n
  simp only [A060724, Nat.add_sub_cancel]

end A060724

/-! ## A060724.P6010232735697834377

`∑{d}[n+1, #*A000005(((n+1)/#)²)]`
-/

namespace A060724.P6010232735697834377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A000005 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (d : ℚ)) ^ 2)).toNat

end

end A060724.P6010232735697834377

namespace A060724

/-- `∑{d}[n+1, #*A000005(((n+1)/#)²)]` -/
def P6010232735697834377.Spec : Prop :=
  ∀ n, P6010232735697834377.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P2813302109927184993

`∑{d}[1+n, A060648(#)]`
-/

namespace A060724.P2813302109927184993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A060648 d

end

end A060724.P2813302109927184993

namespace A060724

/-- `∑{d}[1+n, A060648(#)]` -/
def P2813302109927184993.Spec : Prop :=
  ∀ n, P2813302109927184993.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P16586548068804157416

`∑{d}[n+1, #*A048691((n+1)/#)]`
-/

namespace A060724.P16586548068804157416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A048691 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P16586548068804157416

namespace A060724

/-- `∑{d}[n+1, #*A048691((n+1)/#)]` -/
def P16586548068804157416.Spec : Prop :=
  ∀ n, P16586548068804157416.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P7407738318178413675

`∑{d}[n+1, A000005(#)*A001615((n+1)/#)]`
-/

namespace A060724.P7407738318178413675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A001615 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P7407738318178413675

namespace A060724

/-- `∑{d}[n+1, A000005(#)*A001615((n+1)/#)]` -/
def P7407738318178413675.Spec : Prop :=
  ∀ n, P7407738318178413675.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P11847915357985518401

`∑{d}[n+1, A007429(#)*A008966((n+1)/#)]`
-/

namespace A060724.P11847915357985518401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007429 d * A008966 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P11847915357985518401

namespace A060724

/-- `∑{d}[n+1, A007429(#)*A008966((n+1)/#)]` -/
def P11847915357985518401.Spec : Prop :=
  ∀ n, P11847915357985518401.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P6086128040684299010

`∑{d}[n+1, A000203(#)*A034444((n+1)/#)]`
-/

namespace A060724.P6086128040684299010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A034444 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P6086128040684299010

namespace A060724

/-- `∑{d}[n+1, A000203(#)*A034444((n+1)/#)]` -/
def P6086128040684299010.Spec : Prop :=
  ∀ n, P6086128040684299010.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P13707047566610149795

`∑{d}[n+1, A000010(#)*A035116((n+1)/#)]`
-/

namespace A060724.P13707047566610149795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A035116 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P13707047566610149795

namespace A060724

/-- `∑{d}[n+1, A000010(#)*A035116((n+1)/#)]` -/
def P13707047566610149795.Spec : Prop :=
  ∀ n, P13707047566610149795.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P4655918756712349788

`∑{d}[n+1, A007431(#)*A062367((n+1)/#)]`
-/

namespace A060724.P4655918756712349788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A062367 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P4655918756712349788

namespace A060724

/-- `∑{d}[n+1, A007431(#)*A062367((n+1)/#)]` -/
def P4655918756712349788.Spec : Prop :=
  ∀ n, P4655918756712349788.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P783752541141022763

`∑{d}[n+1, A008683(#)*A062369((n+1)/#)]`
-/

namespace A060724.P783752541141022763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A062369 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P783752541141022763

namespace A060724

/-- `∑{d}[n+1, A008683(#)*A062369((n+1)/#)]` -/
def P783752541141022763.Spec : Prop :=
  ∀ n, P783752541141022763.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P10003055848142239904

`∑{d}[n+1, A007425(#)*A063659((n+1)/#)]`
-/

namespace A060724.P10003055848142239904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007425 d * A063659 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P10003055848142239904

namespace A060724

/-- `∑{d}[n+1, A007425(#)*A063659((n+1)/#)]` -/
def P10003055848142239904.Spec : Prop :=
  ∀ n, P10003055848142239904.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P5206894337691447989

`∑{d}[n+1, A034448(#)*A055155((n+1)/#)]`
-/

namespace A060724.P5206894337691447989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034448 d * A055155 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P5206894337691447989

namespace A060724

/-- `∑{d}[n+1, A034448(#)*A055155((n+1)/#)]` -/
def P5206894337691447989.Spec : Prop :=
  ∀ n, P5206894337691447989.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P10402610247328588291

`∑{d}[n+1, A048250(#)*A068976((n+1)/#)]`
-/

namespace A060724.P10402610247328588291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048250 d * A068976 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P10402610247328588291

namespace A060724

/-- `∑{d}[n+1, A048250(#)*A068976((n+1)/#)]` -/
def P10402610247328588291.Spec : Prop :=
  ∀ n, P10402610247328588291.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P4864503378509620263

`∑{d}[n+1, A007426(#)*A130107((n+1)/#)]`
-/

namespace A060724.P4864503378509620263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007426 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P4864503378509620263

namespace A060724

/-- `∑{d}[n+1, A007426(#)*A130107((n+1)/#)]` -/
def P4864503378509620263.Spec : Prop :=
  ∀ n, P4864503378509620263.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P17187604419629632137

`∑{d}[n+1, A078644(#)*A080512((n+1)/#)]`
-/

namespace A060724.P17187604419629632137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A078644 d * A080512 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P17187604419629632137

namespace A060724

/-- `∑{d}[n+1, A078644(#)*A080512((n+1)/#)]` -/
def P17187604419629632137.Spec : Prop :=
  ∀ n, P17187604419629632137.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P9464831701433588234

`∑{d}[n+1, A069735(#)*A159634((n+1)/#)]`
-/

namespace A060724.P9464831701433588234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A069735 d * A159634 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P9464831701433588234

namespace A060724

/-- `∑{d}[n+1, A069735(#)*A159634((n+1)/#)]` -/
def P9464831701433588234.Spec : Prop :=
  ∀ n, P9464831701433588234.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P3572709533872970552

`∑{d}[n+1, A007430(#)*A271102((n+1)/#)]`
-/

namespace A060724.P3572709533872970552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007430 d * A271102 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P3572709533872970552

namespace A060724

/-- `∑{d}[n+1, A007430(#)*A271102((n+1)/#)]` -/
def P3572709533872970552.Spec : Prop :=
  ∀ n, P3572709533872970552.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P17588079950136914392

`∑{d}[n+1, A008833(#)*A319132((n+1)/#)]`
-/

namespace A060724.P17588079950136914392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008833 d * A319132 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060724.P17588079950136914392

namespace A060724

/-- `∑{d}[n+1, A008833(#)*A319132((n+1)/#)]` -/
def P17588079950136914392.Spec : Prop :=
  ∀ n, P17588079950136914392.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P17193168178899056451

`A216625(∑[n+1])`
-/

namespace A060724.P17193168178899056451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216625 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060724.P17193168178899056451

namespace A060724

/-- `A216625(∑[n+1])` -/
def P17193168178899056451.Spec : Prop :=
  ∀ n, P17193168178899056451.a n = A060724 (n + 1)

end A060724

/-! ## A060724.P16249364457599970442

`A124316((n+1)²)`
-/

namespace A060724.P16249364457599970442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124316 ((n + 1) ^ 2)

end

end A060724.P16249364457599970442

namespace A060724

/-- `A124316((n+1)²)` -/
def P16249364457599970442.Spec : Prop :=
  ∀ n, P16249364457599970442.a n = A060724 (n + 1)

end A060724

/-!
# A060725: E.g.f.: exp(-(x^5/5))/(1-x).

The programs for A060725, there is no canonical definition to state claims against.
-/

/-! ## A060725.P6359596889738289030

`n!-A029572(n)`
-/

namespace A060725.P6359596889738289030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A029572 n

end

end A060725.P6359596889738289030

/-! ## A060725.P11317872345155688050

`A000142(n)-A029572(n)`
-/

namespace A060725.P11317872345155688050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A029572 n

end

end A060725.P11317872345155688050

/-! ## A060725.P6814768219419200755

`Δ[A003422(n)]-A029572(n)`
-/

namespace A060725.P6814768219419200755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A029572 n

end

end A060725.P6814768219419200755

/-!
# A060726: For n >= 1, a(n) is the number of permutations in the symmetric group S_n such that their cycle decomposition contains no 6-cycle.

The programs for A060726, there is no canonical definition to state claims against.
-/

/-! ## A060726.P2309708692168112118

`n!*∑{#}[floor(n/6), (-1)^#/(#!*6^#)]`
-/

namespace A060726.P2309708692168112118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((-1) ^ k : ℚ) / (Nat.factorial k * 6 ^ k : ℚ))

end

end A060726.P2309708692168112118

/-! ## A060726.P4184246511258273480

`n!-A029573(n)`
-/

namespace A060726.P4184246511258273480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A029573 n

end

end A060726.P4184246511258273480

/-! ## A060726.P14969882980854381605

`A000142(n)-A029573(n)`
-/

namespace A060726.P14969882980854381605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A029573 n

end

end A060726.P14969882980854381605

/-! ## A060726.P8375916445038076379

`abs(A133942(n))-A029573(n)`
-/

namespace A060726.P8375916445038076379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A133942 n| - A029573 n

end

end A060726.P8375916445038076379

/-! ## A060726.P11022870794828093706

`Δ[A003422(n)]-A029573(n)`
-/

namespace A060726.P11022870794828093706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A029573 n

end

end A060726.P11022870794828093706

/-!
# A060727: For n >= 1 a(n) is the number of permutations in the symmetric group S_n such that their cycle decomposition contains no 7-cycle.

The programs for A060727, there is no canonical definition to state claims against.
-/

/-! ## A060727.P4789647435523472789

`n!-A029574(n)`
-/

namespace A060727.P4789647435523472789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A029574 n

end

end A060727.P4789647435523472789

/-! ## A060727.P456150017492008044

`A000142(n)-A029574(n)`
-/

namespace A060727.P456150017492008044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A029574 n

end

end A060727.P456150017492008044

/-! ## A060727.P10879073665350716208

`abs(A133942(n))-A029574(n)`
-/

namespace A060727.P10879073665350716208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A133942 n| - A029574 n

end

end A060727.P10879073665350716208

/-! ## A060727.P6289824982043423723

`Δ[A003422(n)]-A029574(n)`
-/

namespace A060727.P6289824982043423723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A029574 n

end

end A060727.P6289824982043423723

/-! ## A060727.P9477718118695465787

`A000166(n)+A002467(n)-A029574(n)`
-/

namespace A060727.P9477718118695465787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 n + (A002467 n - A029574 n)

end

end A060727.P9477718118695465787

/-! ## A060727.P15703216298003445595

`A000138(n)+A029571(n)-A029574(n)`
-/

namespace A060727.P15703216298003445595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000138 n + (A029571 n - A029574 n)

end

end A060727.P15703216298003445595

/-!
# A060729: a(n+1) = a(n) + a(n minus the number of terms of the same parity as n so far).

The programs for A060729, there is no canonical definition to state claims against.
-/

/-! ## A060729.P14592140684722550401

`∑[A262611(∑[A193734(n)])]`
-/

namespace A060729.P14592140684722550401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193734 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262611 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060729.P14592140684722550401

/-! ## A060729.P3397728923248651108

`∑[A043556(∏[A077581(n+1)])]`
-/

namespace A060729.P3397728923248651108
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077581 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060729.P3397728923248651108

/-! ## A060729.P8918643724135728957

`∑[A333224(A227375(n))]`
-/

namespace A060729.P8918643724135728957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333224 (A227375 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060729.P8918643724135728957

/-! ## A060729.P8539497902134587800

`A113512(A000064(n+1))`
-/

namespace A060729.P8539497902134587800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113512 (A000064 (n + 1)).toNat

end

end A060729.P8539497902134587800

/-!
# A060730: a(n) = a(n-1) + a(n - 1 minus the number of terms of a(k) == n (mod 3) so far).

The programs for A060730, there is no canonical definition to state claims against.
-/

/-! ## A060730.P10727578011464690101

`∑[A305301(A193344(∑[n])-1)]`
-/

namespace A060730.P10727578011464690101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305301 (A193344 (∑ j ∈ Finset.range (n + 1), f2 j) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060730.P10727578011464690101

/-! ## A060730.P709244274258434084

`A299886(n+1)+A071295(A000108(n))`
-/

namespace A060730.P709244274258434084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299886 (n + 1) + A071295 (A000108 n).toNat

end

end A060730.P709244274258434084

/-! ## A060730.P11936363490333864731

`floor(sqrt(A316313(∑[n+2]+4)))`
-/

namespace A060730.P11936363490333864731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A316313 (∑ j ∈ Finset.range (n + 1), f1 j + 4))

end

end A060730.P11936363490333864731

/-! ## A060730.P3949297655096256438

`∑[A053735(A202705(n))]`
-/

namespace A060730.P3949297655096256438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (A202705 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060730.P3949297655096256438

/-! ## A060730.P8918561223999860044

`∑[A329198(A101500(n))]`
-/

namespace A060730.P8918561223999860044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329198 (A101500 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060730.P8918561223999860044

/-!
# A060731: a(n) = a(n-1) + a(n - 1 minus the number of terms of a(k) == (mod 4) so far).

The programs for A060731, there is no canonical definition to state claims against.
-/

/-! ## A060731.P8894289362328987404

`A056556(∑{d}[A058818(n), #])`
-/

namespace A060731.P8894289362328987404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058818 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A060731.P8894289362328987404

/-! ## A060731.P4728425652276302907

`Δ[Δ[A000006(A051439(n))]]`
-/

namespace A060731.P4728425652276302907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A051439 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060731.P4728425652276302907

/-! ## A060731.P9014147704168185293

`record[A116675(record[A122282(n)])]`
-/

namespace A060731.P9014147704168185293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122282 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116675 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060731.P9014147704168185293

/-! ## A060731.P907150079892319322

`A106442(∑[A072713(n+1)])`
-/

namespace A060731.P907150079892319322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106442 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A060731.P907150079892319322

/-! ## A060731.P8330061548409758018

`∑[A286334(A084696(n+1))]`
-/

namespace A060731.P8330061548409758018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286334 (A084696 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060731.P8330061548409758018

/-!
# A060733: a(n) = a(n-1) + a(n - 1 minus the number of terms of a(k) == (mod 6) so far).

The programs for A060733, there is no canonical definition to state claims against.
-/

/-! ## A060733.P7841891854452940866

`lt[A111633(2*n), 3]+1`
-/

namespace A060733.P7841891854452940866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111633 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A060733.P7841891854452940866

/-! ## A060733.P5741193770617807513

`record[gcd(n+1, A113602(2*(n+1)))]`
-/

namespace A060733.P5741193770617807513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A113602 (2 * (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060733.P5741193770617807513

/-! ## A060733.P18340764212155297683

`∑[A244232(A001736(n)+1)]`
-/

namespace A060733.P18340764212155297683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244232 (A001736 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060733.P18340764212155297683

/-! ## A060733.P3877364323793638329

`∑[A069897(A149965(n))%15]`
-/

namespace A060733.P3877364323793638329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069897 (A149965 n).toNat) 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060733.P3877364323793638329

/-! ## A060733.P2856265520353393173

`∑[A119989(∏[A120019(n+2)])]`
-/

namespace A060733.P2856265520353393173
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120019 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119989 (∏ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060733.P2856265520353393173

/-!
# A060734: Natural numbers written as a square array ending in last row from left to right and rightmost column from bottom to top are read by antidiagonals downwards.

The programs for A060734, the canonical program `A060734.P8616229989639901220` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060734 has offset 1).

The definition of A060734 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060734.P8616229989639901220

`A114327(n)+A002061(A051125(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060734

/-- `A114327(n)+A002061(A051125(n+1))` -/
def P8616229989639901220.Spec : Prop :=
  ∀ n, P8616229989639901220.a n = A060734 (n + 1)

theorem P8616229989639901220.correct : P8616229989639901220.Spec := by
  intro n
  simp only [A060734, Nat.add_sub_cancel]

end A060734

/-! ## A060734.P5812972881349554070

`A114327(n)+A033638(A204022(n+1))`
-/

namespace A060734.P5812972881349554070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 n + A033638 (A204022 (n + 1)).toNat

end

end A060734.P5812972881349554070

namespace A060734

/-- `A114327(n)+A033638(A204022(n+1))` -/
def P5812972881349554070.Spec : Prop :=
  ∀ n, P5812972881349554070.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P3812414331141869302

`A002061(A051125(n+1))+A061579(n)-n`
-/

namespace A060734.P3812414331141869302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A051125 (n + 1)).toNat + (A061579 n - (n : ℤ))

end

end A060734.P3812414331141869302

namespace A060734

/-- `A002061(A051125(n+1))+A061579(n)-n` -/
def P3812414331141869302.Spec : Prop :=
  ∀ n, P3812414331141869302.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P12235515314891429135

`A060736(∑[char[∑[n]]]²-n)`
-/

namespace A060734.P12235515314891429135
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060736 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A060734.P12235515314891429135

namespace A060734

/-- `A060736(∑[char[∑[n]]]²-n)` -/
def P12235515314891429135.Spec : Prop :=
  ∀ n, P12235515314891429135.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P4855624995936030248

`A220508(∑[2*n]%comp[∑[n]])+1`
-/

namespace A060734.P4855624995936030248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220508 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) + 1

end

end A060734.P4855624995936030248

namespace A060734

/-- `A220508(∑[2*n]%comp[∑[n]])+1` -/
def P4855624995936030248.Spec : Prop :=
  ∀ n, P4855624995936030248.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P11535296602185690232

`A220508(row(n)*(row(n)+3)/2-col(n))+1`
-/

namespace A060734.P11535296602185690232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220508 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat + 1

end

end A060734.P11535296602185690232

namespace A060734

/-- `A220508(row(n)*(row(n)+3)/2-col(n))+1` -/
def P11535296602185690232.Spec : Prop :=
  ∀ n, P11535296602185690232.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P2307020269511674988

`A220508(A061579(n))+1`
-/

namespace A060734.P2307020269511674988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220508 (A061579 n).toNat + 1

end

end A060734.P2307020269511674988

namespace A060734

/-- `A220508(A061579(n))+1` -/
def P2307020269511674988.Spec : Prop :=
  ∀ n, P2307020269511674988.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P15131190782030164324

`A081344(A208234(n+1)+A057944(n))`
-/

namespace A060734.P15131190782030164324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081344 (A208234 (n + 1) + A057944 n).toNat

end

end A060734.P15131190782030164324

namespace A060734

/-- `A081344(A208234(n+1)+A057944(n))` -/
def P15131190782030164324.Spec : Prop :=
  ∀ n, P15131190782030164324.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P7868627024318233453

`A020703(A060736(n+1))`
-/

namespace A060734.P7868627024318233453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (A060736 (n + 1)).toNat

end

end A060734.P7868627024318233453

namespace A060734

/-- `A020703(A060736(n+1))` -/
def P7868627024318233453.Spec : Prop :=
  ∀ n, P7868627024318233453.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P6661694458721630217

`fo[A064790(n+1)-1]+1`
-/

namespace A060734.P6661694458721630217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064790 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A060734.P6661694458721630217

namespace A060734

/-- `fo[A064790(n+1)-1]+1` -/
def P6661694458721630217.Spec : Prop :=
  ∀ n, (P6661694458721630217.a n : ℤ) = A060734 (n + 1)

end A060734

/-! ## A060734.P7107443612114500725

`A045901(A213922(1+n))`
-/

namespace A060734.P7107443612114500725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045901 (A213922 (1 + n)).toNat

end

end A060734.P7107443612114500725

namespace A060734

/-- `A045901(A213922(1+n))` -/
def P7107443612114500725.Spec : Prop :=
  ∀ n, P7107443612114500725.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P4165125107044316159

`A081344(A064790(A081344(n+1)))`
-/

namespace A060734.P4165125107044316159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081344 (A064790 (A081344 (n + 1)).toNat).toNat

end

end A060734.P4165125107044316159

namespace A060734

/-- `A081344(A064790(A081344(n+1)))` -/
def P4165125107044316159.Spec : Prop :=
  ∀ n, P4165125107044316159.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P1036142147724583863

`A213928(A064790(A213928(n+1)))`
-/

namespace A060734.P1036142147724583863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213928 (A064790 (A213928 (n + 1)).toNat).toNat

end

end A060734.P1036142147724583863

namespace A060734

/-- `A213928(A064790(A213928(n+1)))` -/
def P1036142147724583863.Spec : Prop :=
  ∀ n, P1036142147724583863.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P15679948556658481360

`A214870(A064790(A213922(n+1)))`
-/

namespace A060734.P15679948556658481360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214870 (A064790 (A213922 (n + 1)).toNat).toNat

end

end A060734.P15679948556658481360

namespace A060734

/-- `A214870(A064790(A213922(n+1)))` -/
def P15679948556658481360.Spec : Prop :=
  ∀ n, P15679948556658481360.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P9688711860517658223

`A219159(A064790(A219159(n+1)))`
-/

namespace A060734.P9688711860517658223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219159 (A064790 (A219159 (n + 1)).toNat).toNat

end

end A060734.P9688711860517658223

namespace A060734

/-- `A219159(A064790(A219159(n+1)))` -/
def P9688711860517658223.Spec : Prop :=
  ∀ n, P9688711860517658223.a n = A060734 (n + 1)

end A060734

/-! ## A060734.P9006260058388478121

`A170950(A213922(n+1)-A068344(n))`
-/

namespace A060734.P9006260058388478121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170950 (A213922 (n + 1) - A068344 n).toNat

end

end A060734.P9006260058388478121

namespace A060734

/-- `A170950(A213922(n+1)-A068344(n))` -/
def P9006260058388478121.Spec : Prop :=
  ∀ n, P9006260058388478121.a n = A060734 (n + 1)

end A060734

/-!
# A060735: a(1)=1, a(2)=2; thereafter, a(n) is the smallest number m not yet in the sequence such that every prime that divides a(n-1) also divides m.

The programs for A060735, the canonical program `A060735.P9884779237618471215` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060735 has offset 1).

The definition of A060735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060735.P3547205502496322573

`1+A343048(n)`
-/

namespace A060735.P3547205502496322573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A343048 n

end

end A060735.P3547205502496322573

namespace A060735

/-- `1+A343048(n)` -/
def P3547205502496322573.Spec : Prop :=
  ∀ n, P3547205502496322573.a n = A060735 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3547205502496322573.correct : P3547205502496322573.Spec := by
  intro n
  simp only [A060735, Nat.add_sub_cancel, A060735.P3547205502496322573.a, A060735.P9884779237618471215.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A343048, A343048.P14684247122874373269.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060735

/-! ## A060735.P9884779237618471215

`a(n-1)+A007947(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060735

/-- `a(n-1)+A007947(a(n-1))` -/
def P9884779237618471215.Spec : Prop :=
  ∀ n, P9884779237618471215.a n = A060735 (n + 1)

theorem P9884779237618471215.correct : P9884779237618471215.Spec := by
  intro n
  simp only [A060735, Nat.add_sub_cancel]

end A060735

/-! ## A060735.P16918484282448979204

`1-A057428(n)*A343048(n)`
-/

namespace A060735.P16918484282448979204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057428 n * A343048 n

end

end A060735.P16918484282448979204

namespace A060735

/-- `1-A057428(n)*A343048(n)` -/
def P16918484282448979204.Spec : Prop :=
  ∀ n, P16918484282448979204.a n = A060735 (n + 1)

end A060735

/-! ## A060735.P11647161631596094158

`A000124(n)-(∑[n]-A343048(n))`
-/

namespace A060735.P11647161631596094158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A343048 n)

end

end A060735.P11647161631596094158

namespace A060735

/-- `A000124(n)-(∑[n]-A343048(n))` -/
def P11647161631596094158.Spec : Prop :=
  ∀ n, P11647161631596094158.a n = A060735 (n + 1)

end A060735

/-! ## A060735.P14836221096670855556

`Δ[A000125(n)]-(∑[n]-A343048(n))`
-/

namespace A060735.P14836221096670855556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A343048 n)

end

end A060735.P14836221096670855556

namespace A060735

/-- `Δ[A000125(n)]-(∑[n]-A343048(n))` -/
def P14836221096670855556.Spec : Prop :=
  ∀ n, P14836221096670855556.a n = A060735 (n + 1)

end A060735

/-! ## A060735.P17172644205723673999

`∪[A369540(n+1), A378133(n)]`
-/

namespace A060735.P17172644205723673999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378133 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P17172644205723673999

namespace A060735

/-- `∪[A369540(n+1), A378133(n)]` -/
def P17172644205723673999.Spec : Prop :=
  ∀ n, (P17172644205723673999.a n : ℤ) = A060735 (n + 1)

end A060735

/-! ## A060735.P16542026181679293405

`∩[A055932(n+1), A288784(n)]`
-/

namespace A060735.P16542026181679293405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288784 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P16542026181679293405

namespace A060735

/-- `∩[A055932(n+1), A288784(n)]` -/
def P16542026181679293405.Spec : Prop :=
  ∀ n, (P16542026181679293405.a n : ℤ) = A060735 (n + 1)

end A060735

/-! ## A060735.P9361790951469013673

`∩[A055932(n+1), A244052(n+1)]`
-/

namespace A060735.P9361790951469013673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244052 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P9361790951469013673

namespace A060735

/-- `∩[A055932(n+1), A244052(n+1)]` -/
def P9361790951469013673.Spec : Prop :=
  ∀ n, (P9361790951469013673.a n : ℤ) = A060735 (n + 1)

end A060735

/-! ## A060735.P14801994713223298935

`∩[A055932(n+1), A392612(n+1)]`
-/

namespace A060735.P14801994713223298935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P14801994713223298935

namespace A060735

/-- `∩[A055932(n+1), A392612(n+1)]` -/
def P14801994713223298935.Spec : Prop :=
  ∀ n, (P14801994713223298935.a n : ℤ) = A060735 (n + 1)

end A060735

/-! ## A060735.P17116376797963251813

`∩[A055932(n+1), A392613(n+1)]`
-/

namespace A060735.P17116376797963251813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P17116376797963251813

namespace A060735

/-- `∩[A055932(n+1), A392613(n+1)]` -/
def P17116376797963251813.Spec : Prop :=
  ∀ n, (P17116376797963251813.a n : ℤ) = A060735 (n + 1)

end A060735

/-! ## A060735.P245395257612802725

`∩[A055932(n+1), A116998(n+1)]`
-/

namespace A060735.P245395257612802725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060735.P245395257612802725

namespace A060735

/-- `∩[A055932(n+1), A116998(n+1)]` -/
def P245395257612802725.Spec : Prop :=
  ∀ n, (P245395257612802725.a n : ℤ) = A060735 (n + 1)

end A060735

/-!
# A060736: Array of square numbers read by antidiagonals in up direction.

The programs for A060736, the canonical program `A060736.P900922812008928419` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060736 has offset 1).

The definition of A060736 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060736.P900922812008928419

`A220508(n)+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060736

/-- `A220508(n)+1` -/
def P900922812008928419.Spec : Prop :=
  ∀ n, P900922812008928419.a n = A060736 (n + 1)

theorem P900922812008928419.correct : P900922812008928419.Spec := by
  intro n
  simp only [A060736, Nat.add_sub_cancel]

end A060736

/-! ## A060736.P2960193466215140470

`A060734(∑[char[∑[n]]]²-n)`
-/

namespace A060736.P2960193466215140470
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060734 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A060736.P2960193466215140470

namespace A060736

/-- `A060734(∑[char[∑[n]]]²-n)` -/
def P2960193466215140470.Spec : Prop :=
  ∀ n, P2960193466215140470.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P14536539359682775635

`A002061(A051125(n+1))-A114327(n)`
-/

namespace A060736.P14536539359682775635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A051125 (n + 1)).toNat - A114327 n

end

end A060736.P14536539359682775635

namespace A060736

/-- `A002061(A051125(n+1))-A114327(n)` -/
def P14536539359682775635.Spec : Prop :=
  ∀ n, P14536539359682775635.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P890973389327673813

`A033638(A204022(n+1))-A114327(n)`
-/

namespace A060736.P890973389327673813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 (A204022 (n + 1)).toNat - A114327 n

end

end A060736.P890973389327673813

namespace A060736

/-- `A033638(A204022(n+1))-A114327(n)` -/
def P890973389327673813.Spec : Prop :=
  ∀ n, P890973389327673813.a n = A060736 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P890973389327673813.correct : P890973389327673813.Spec := by
  intro n
  simp only [A060736, Nat.add_sub_cancel, A060736.P890973389327673813.a, A060736.P900922812008928419.a, A033638, A033638.P14460038369392948833.a, A114327, A114327.P12930942860764139837.a, A204022, A204022.P15682473610144895025.a, A220508, A220508.P6866650714193173536.a, A002620, A002620.P9002536657626793813.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060736

/-! ## A060736.P12370321148236644278

`A081344(A188568(n+1))`
-/

namespace A060736.P12370321148236644278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081344 (A188568 (n + 1)).toNat

end

end A060736.P12370321148236644278

namespace A060736

/-- `A081344(A188568(n+1))` -/
def P12370321148236644278.Spec : Prop :=
  ∀ n, P12370321148236644278.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P16111332348936505

`A020703(A060734(n+1))`
-/

namespace A060736.P16111332348936505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (A060734 (n + 1)).toNat

end

end A060736.P16111332348936505

namespace A060736

/-- `A020703(A060734(n+1))` -/
def P16111332348936505.Spec : Prop :=
  ∀ n, P16111332348936505.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P7801232751875561374

`fo[A064788(n+1)-1]+1`
-/

namespace A060736.P7801232751875561374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064788 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A060736.P7801232751875561374

namespace A060736

/-- `fo[A064788(n+1)-1]+1` -/
def P7801232751875561374.Spec : Prop :=
  ∀ n, (P7801232751875561374.a n : ℤ) = A060736 (n + 1)

end A060736

/-! ## A060736.P4765261490465043057

`A170950(A213922(n+1))`
-/

namespace A060736.P4765261490465043057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170950 (A213922 (n + 1)).toNat

end

end A060736.P4765261490465043057

namespace A060736

/-- `A170950(A213922(n+1))` -/
def P4765261490465043057.Spec : Prop :=
  ∀ n, P4765261490465043057.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P9211183899359862288

`A213928(A064788(A213928(n+1)))`
-/

namespace A060736.P9211183899359862288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213928 (A064788 (A213928 (n + 1)).toNat).toNat

end

end A060736.P9211183899359862288

namespace A060736

/-- `A213928(A064788(A213928(n+1)))` -/
def P9211183899359862288.Spec : Prop :=
  ∀ n, P9211183899359862288.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P13979924883189029188

`A219159(A064788(A219159(n+1)))`
-/

namespace A060736.P13979924883189029188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219159 (A064788 (A219159 (n + 1)).toNat).toNat

end

end A060736.P13979924883189029188

namespace A060736

/-- `A219159(A064788(A219159(n+1)))` -/
def P13979924883189029188.Spec : Prop :=
  ∀ n, P13979924883189029188.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P16547356114382811088

`A028242(2*A220508(n))`
-/

namespace A060736.P16547356114382811088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A220508 n).toNat

end

end A060736.P16547356114382811088

namespace A060736

/-- `A028242(2*A220508(n))` -/
def P16547356114382811088.Spec : Prop :=
  ∀ n, P16547356114382811088.a n = A060736 (n + 1)

end A060736

/-! ## A060736.P13273970900708484393

`A004442(2*A220508(n))-A220508(n)`
-/

namespace A060736.P13273970900708484393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * A220508 n).toNat - A220508 n

end

end A060736.P13273970900708484393

namespace A060736

/-- `A004442(2*A220508(n))-A220508(n)` -/
def P13273970900708484393.Spec : Prop :=
  ∀ n, P13273970900708484393.a n = A060736 (n + 1)

end A060736

/-!
# A060737: Number of distinct differences between consecutive divisors of n! (ordered by size).

The programs for A060737, there is no canonical definition to state claims against.
-/

/-! ## A060737.P13513496363044786568

`A060742(n)+A060738(n)`
-/

namespace A060737.P13513496363044786568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060742 n + A060738 n

end

end A060737.P13513496363044786568

/-! ## A060737.P5834445732863304215

`A135661(2*A118041(n))`
-/

namespace A060737.P5834445732863304215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (2 * A118041 n).toNat

end

end A060737.P5834445732863304215

/-! ## A060737.P7323189479048490683

`eq[1, A107260(n+2)]-A107286(n)`
-/

namespace A060737.P7323189479048490683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107260 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - A107286 n

end

end A060737.P7323189479048490683

/-! ## A060737.P2135446619383917419

`A342528(n)-A006530(A273696(n))`
-/

namespace A060737.P2135446619383917419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342528 n - A006530 (A273696 n).toNat

end

end A060737.P2135446619383917419

/-! ## A060737.P18378565211655096654

`A109401(A061257(n))`
-/

namespace A060737.P18378565211655096654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109401 (A061257 n).toNat

end

end A060737.P18378565211655096654

/-!
# A060738: Number of distinct differences between consecutive divisors (ordered by increasing magnitude) of n! which are not also divisors of n!.

The programs for A060738, there is no canonical definition to state claims against.
-/

/-! ## A060738.P5652078552210022964

`A060737(n)-A060742(n)`
-/

namespace A060738.P5652078552210022964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060737 n - A060742 n

end

end A060738.P5652078552210022964

/-!
# A060739: a(n) = (-1)^(n*(n-1)/2) * Product_{k=0..n-1} (n+k-1)!/((k!)^2 * (n-1-k)!).

The programs for A060739, there is no canonical definition to state claims against.
-/

/-! ## A060739.P168981222088691651

`A349442(and(A002426(3*n+1), A349458(2*n)))`
-/

namespace A060739.P168981222088691651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349442 (Int.land (A002426 (3 * n + 1)) (A349458 (2 * n))).toNat

end

end A060739.P168981222088691651

/-!
# A060741: Number of divisors of 2n which are also differences between consecutive divisors of 2n (ordered by size).

The programs for A060741, there is no canonical definition to state claims against.
-/

/-! ## A060741.P7828146881858240906

`A000005(2*(n+1))-A060764(2*(n+1))`
-/

namespace A060741.P7828146881858240906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * (n + 1)) - A060764 (2 * (n + 1))

end

end A060741.P7828146881858240906

/-! ## A060741.P13848119473455878384

`A099777(n+1)-A060764(2*(n+1))`
-/

namespace A060741.P13848119473455878384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099777 (n + 1) - A060764 (2 * (n + 1))

end

end A060741.P13848119473455878384

/-! ## A060741.P2978880524670121307

`A060682(2*(n+1))-A060763(2*(n+1))`
-/

namespace A060741.P2978880524670121307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060682 (2 * (n + 1)) - A060763 (2 * (n + 1))

end

end A060741.P2978880524670121307

/-! ## A060741.P7562215813747049436

`A289849(n+1)-A210455(n+1)`
-/

namespace A060741.P7562215813747049436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289849 (n + 1) - A210455 (n + 1)

end

end A060741.P7562215813747049436

/-! ## A060741.P13671009968472159634

`A289849(n+1)-A294936(n+1)`
-/

namespace A060741.P13671009968472159634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289849 (n + 1) - A294936 (n + 1)

end

end A060741.P13671009968472159634

/-!
# A060742: Number of divisors of n! which are also differences between consecutive divisors of n! (ordered by size).

The programs for A060742, there is no canonical definition to state claims against.
-/

/-! ## A060742.P17092117352574585639

`A060737(n)-A060738(n)`
-/

namespace A060742.P17092117352574585639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060737 n - A060738 n

end

end A060742.P17092117352574585639

/-! ## A060742.P8249420079291073268

`eq[1, A107260(n+2)]-A107286(n)-A060738(n)`
-/

namespace A060742.P8249420079291073268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107260 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - A107286 n - A060738 n

end

end A060742.P8249420079291073268

/-! ## A060742.P12632602272400741103

`A342528(n)-(A060738(n)+A006530(A273696(n)))`
-/

namespace A060742.P12632602272400741103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342528 n - (A060738 n + A006530 (A273696 n).toNat)

end

end A060742.P12632602272400741103

/-! ## A060742.P17973214796896057752

`A347697(A275605(n))`
-/

namespace A060742.P17973214796896057752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 (A275605 n).toNat

end

end A060742.P17973214796896057752

/-! ## A060742.P13456994335422644624

`A371625(A347760(n))`
-/

namespace A060742.P13456994335422644624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371625 (A347760 n).toNat

end

end A060742.P13456994335422644624

/-!
# A060744: Numbers n such that n | p(n)*q(n), where p() is the unrestricted partition function (A000041) and q is the distinct partition function (A000009).

The programs for A060744, there is no canonical definition to state claims against.
-/

/-! ## A060744.P7088776784530407542

`eq[n, gcd(n, A304991(n))]`
-/

namespace A060744.P7088776784530407542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A304991 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060744.P7088776784530407542

/-!
# A060745: When gcd( p(n), q(n) ) increases, where p() is the unrestricted partition function (A000041) and q is the distinct partition function (A000009).

The programs for A060745, there is no canonical definition to state claims against.
-/

/-! ## A060745.P1920047194765777891

`A191917(A160677(n+1))`
-/

namespace A060745.P1920047194765777891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191917 (A160677 (n + 1)).toNat

end

end A060745.P1920047194765777891

/-!
# A060746: Absolute value of numerator of non-Euler-constant term of Laurent expansion of Gamma function at s = -n.

The programs for A060746, there is no canonical definition to state claims against.
-/

/-! ## A060746.P1947199672012558078

`A124078(n)/gcd(A000142(n), A124078(n))`
-/

namespace A060746.P1947199672012558078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124078 n : ℚ) / (Int.gcd (A000142 n) (A124078 n) : ℚ)

end

end A060746.P1947199672012558078

/-! ## A060746.P4341679351631952670

`lcm(A000254(n), A334958(2*n+1))/A334958(2*n+1)`
-/

namespace A060746.P4341679351631952670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000254 n) (A334958 (2 * n + 1)) : ℚ) / (A334958 (2 * n + 1) : ℚ)

end

end A060746.P4341679351631952670

/-! ## A060746.P8067719246754037923

`abs(A103879(∑[n+1]+1))`
-/

namespace A060746.P8067719246754037923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103879 (∑ j ∈ Finset.range (n + 1), f1 j + 1)|

end

end A060746.P8067719246754037923

/-! ## A060746.P7710546024207957577

`C(2, n+2)-A103879(A134869(n+1))`
-/

namespace A060746.P7710546024207957577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) - A103879 (A134869 (n + 1)).toNat

end

end A060746.P7710546024207957577

/-! ## A060746.P2305082764081887792

`A093411(A000254(n)/A008279(n))`
-/

namespace A060746.P2305082764081887792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093411 (SequenceMachineLib.roundAway ((A000254 n : ℚ) / (A008279 n : ℚ))).toNat

end

end A060746.P2305082764081887792

/-!
# A060747: a(n) = 2*n - 1.

The programs for A060747, the canonical program `A060747.P16920431360270313306` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060747 has offset 0).

The definition of A060747 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n-1` (program `A060747.P16920431360270313306`, by `A060747.P16920431360270313306.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060747.P16920431360270313306

`2*n-1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060747

/-- `2*n-1` -/
def P16920431360270313306.Spec : Prop :=
  ∀ n, P16920431360270313306.a n = A060747 n

theorem P16920431360270313306.correct : P16920431360270313306.Spec := by
  intro n
  simp only [A060747]

end A060747

/-!
# A060749: Triangle in which n-th row lists all primitive roots modulo the n-th prime.

The programs for A060749, there is no canonical definition to state claims against.
-/

/-! ## A060749.P16308019839002742418

`A000193(2^val(n+1, 2)*A195248(n+1))`
-/

namespace A060749.P16308019839002742418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000193 ((2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) * A195248 (n + 1)).toNat

end

end A060749.P16308019839002742418

/-! ## A060749.P13570038180701568424

`A358372(A371767(n))+A001222(n+1)`
-/

namespace A060749.P13570038180701568424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358372 (A371767 n).toNat + A001222 (n + 1)

end

end A060749.P13570038180701568424

/-!
# A060750: Step at which card n appears on top of deck for first time in Guy's shuffling problem A035485.

The programs for A060750, there is no canonical definition to state claims against.
-/

/-! ## A060750.P15824576949112170022

`A063667(∑[n])+A035490(n+1)`
-/

namespace A060750.P15824576949112170022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063667 (∑ j ∈ Finset.range (n + 1), f1 j) + A035490 (n + 1)

end

end A060750.P15824576949112170022

/-! ## A060750.P1391581697141049146

`A169585(n+1)+A035490(n+1)`
-/

namespace A060750.P1391581697141049146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 (n + 1) + A035490 (n + 1)

end

end A060750.P1391581697141049146

/-! ## A060750.P17861142415515501736

`A035490(n+1)+3*A000007(n)`
-/

namespace A060750.P17861142415515501736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + 3 * A000007 n

end

end A060750.P17861142415515501736

/-! ## A060750.P9622928498641908366

`A035490(n+1)+3*A151909(n)`
-/

namespace A060750.P9622928498641908366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + 3 * A151909 n

end

end A060750.P9622928498641908366

/-! ## A060750.P15206988550879084583

`A035490(n+1)+C(3, A055788(n))`
-/

namespace A060750.P15206988550879084583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + (Nat.choose 3 (A055788 n).toNat : ℤ)

end

end A060750.P15206988550879084583

/-! ## A060750.P4479627798040127873

`A061397(3*(n+1))+A035490(n+1)`
-/

namespace A060750.P4479627798040127873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (3 * (n + 1)) + A035490 (n + 1)

end

end A060750.P4479627798040127873

/-! ## A060750.P6920273689960559037

`A035490(n+1)+A131991(n+1)%4`
-/

namespace A060750.P6920273689960559037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + Int.tmod (A131991 (n + 1)) 4

end

end A060750.P6920273689960559037

/-! ## A060750.P16014259152356220601

`A035490(n+1)+3*val(record[A014963(n+2)], 2)`
-/

namespace A060750.P16014259152356220601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + (3 * SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 2 : ℤ)

end

end A060750.P16014259152356220601

/-! ## A060750.P15136281083624316832

`A035490(n+1)+A010104(A000120(n))`
-/

namespace A060750.P15136281083624316832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + A010104 (A000120 n).toNat

end

end A060750.P15136281083624316832

/-! ## A060750.P6079144421578276159

`A035490(n+1)+A010104(A000196(n))`
-/

namespace A060750.P6079144421578276159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035490 (n + 1) + A010104 (A000196 n).toNat

end

end A060750.P6079144421578276159

/-!
# A060751: These numbers take a record number of steps to reach the top of the deck in Guy's shuffle (see A060750).

The programs for A060751, there is no canonical definition to state claims against.
-/

/-! ## A060751.P5302390298945919896

`A057983(comp[comp[3*n]!])`
-/

namespace A060751.P5302390298945919896
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057983 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A060751.P5302390298945919896

/-! ## A060751.P15278326833170724623

`A057983(n+2)%(n+2)!`
-/

namespace A060751.P15278326833170724623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057983 (n + 2)) (Nat.factorial (n + 2) : ℤ)

end

end A060751.P15278326833170724623

/-! ## A060751.P3441520100567471626

`filter[A057983(n), A267683(#)]`
-/

namespace A060751.P3441520100567471626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057983 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (f1 j).toNat = 1) n)

end

end A060751.P3441520100567471626

/-!
# A060752: These numbers are the record number of steps for the numbers in A060751 to reach the top of the deck in Guy's shuffle (see A060750).

The programs for A060752, there is no canonical definition to state claims against.
-/

/-! ## A060752.P225459716641874900

`floor(A057984(n+2)+acot(n))`
-/

namespace A060752.P225459716641874900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057984 (n + 2) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A060752.P225459716641874900

/-! ## A060752.P1531925223523874740

`record[or(A057984(n), A063667(n))]`
-/

namespace A060752.P1531925223523874740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A057984 n) (A063667 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060752.P1531925223523874740

/-! ## A060752.P14612272237596438757

`A057984(n+2)+A000007(n)`
-/

namespace A060752.P14612272237596438757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057984 (n + 2) + A000007 n

end

end A060752.P14612272237596438757

/-! ## A060752.P561221800720674471

`record[A057984(n+1)+A000038(n)]`
-/

namespace A060752.P561221800720674471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057984 (n + 1) + A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060752.P561221800720674471

/-! ## A060752.P17272454362790592769

`A057984(n+2)+char[A098848(n)]`
-/

namespace A060752.P17272454362790592769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098848 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057984 (n + 2) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A060752.P17272454362790592769

/-!
# A060753: Denominator of 1*2*4*6*...*(prime(n-1)-1) / (2*3*5*7*...*prime(n-1)).

The programs for A060753, the canonical program `A060753.P10668017178475688467` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060753 has offset 1).

The definition of A060753 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060753.P5872872844794010977

`A038111(n+1)/A000040(n+1)`
-/

namespace A060753.P5872872844794010977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038111 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A060753.P5872872844794010977

namespace A060753

/-- `A038111(n+1)/A000040(n+1)` -/
def P5872872844794010977.Spec : Prop :=
  ∀ n, P5872872844794010977.a n = (A060753 (n + 1) : ℚ)

end A060753

/-! ## A060753.P10668017178475688467

`A002110(n)/gcd(A005867(n), A002110(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060753

/-- `A002110(n)/gcd(A005867(n), A002110(n))` -/
def P10668017178475688467.Spec : Prop :=
  ∀ n, P10668017178475688467.a n = (A060753 (n + 1) : ℚ)

end A060753

/-! ## A060753.P2970116182077061632

`record[A076358(A029579(n))]`
-/

namespace A060753.P2970116182077061632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076358 (A029579 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060753.P2970116182077061632

namespace A060753

/-- `record[A076358(A029579(n))]` -/
def P2970116182077061632.Spec : Prop :=
  ∀ n, P2970116182077061632.a n = A060753 (n + 1)

end A060753

/-! ## A060753.P13110267469699611439

`record[A076358(A375277(n))]`
-/

namespace A060753.P13110267469699611439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076358 (A375277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060753.P13110267469699611439

namespace A060753

/-- `record[A076358(A375277(n))]` -/
def P13110267469699611439.Spec : Prop :=
  ∀ n, P13110267469699611439.a n = A060753 (n + 1)

end A060753

/-! ## A060753.P1343324721173161400

`A076358(A006093(n+1))`
-/

namespace A060753.P1343324721173161400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076358 (A006093 (n + 1)).toNat

end

end A060753.P1343324721173161400

namespace A060753

/-- `A076358(A006093(n+1))` -/
def P1343324721173161400.Spec : Prop :=
  ∀ n, P1343324721173161400.a n = A060753 (n + 1)

end A060753

/-! ## A060753.P9544328990923199673

`A002110(n)/A058250(n)`
-/

namespace A060753.P9544328990923199673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 n : ℚ) / (A058250 n : ℚ)

end

end A060753.P9544328990923199673

namespace A060753

/-- `A002110(n)/A058250(n)` -/
def P9544328990923199673.Spec : Prop :=
  ∀ n, P9544328990923199673.a n = (A060753 (n + 1) : ℚ)

end A060753

/-!
# A060755: a(n) = log_2(A060723(n)).

The programs for A060755, the canonical program `A060755.P8092056796497788820` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060755 has offset 0).

The definition of A060755 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060723, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060755.P8092056796497788820

`log2(A060723(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060755

/-- `log2(A060723(n))` -/
def P8092056796497788820.Spec : Prop :=
  ∀ n, P8092056796497788820.a n = (A060755 n : ℝ)

end A060755

/-! ## A060755.P2430611013586214468

`A254667(A093049(n))-A004524(n)`
-/

namespace A060755.P2430611013586214468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (A093049 n).toNat - A004524 n

end

end A060755.P2430611013586214468

namespace A060755

/-- `A254667(A093049(n))-A004524(n)` -/
def P2430611013586214468.Spec : Prop :=
  ∀ n, P2430611013586214468.a n = A060755 n

end A060755

/-! ## A060755.P14524622751853005

`A028310(A093048(n)-A004524(n))-1`
-/

namespace A060755.P14524622751853005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A093048 n - A004524 n).toNat - 1

end

end A060755.P14524622751853005

namespace A060755

/-- `A028310(A093048(n)-A004524(n))-1` -/
def P14524622751853005.Spec : Prop :=
  ∀ n, P14524622751853005.a n = A060755 n

end A060755

/-! ## A060755.P2957479169176041369

`floor(A004273(A093048(n)-A004524(n))/2)`
-/

namespace A060755.P2957479169176041369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004273 (A093048 n - A004524 n).toNat : ℚ) / 2⌋

end

end A060755.P2957479169176041369

namespace A060755

/-- `floor(A004273(A093048(n)-A004524(n))/2)` -/
def P2957479169176041369.Spec : Prop :=
  ∀ n, P2957479169176041369.a n = A060755 n

end A060755

/-! ## A060755.P15249926647719210057

`A004524(A004273(A093048(n)-A004524(n)))`
-/

namespace A060755.P15249926647719210057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A004273 (A093048 n - A004524 n).toNat).toNat

end

end A060755.P15249926647719210057

namespace A060755

/-- `A004524(A004273(A093048(n)-A004524(n)))` -/
def P15249926647719210057.Spec : Prop :=
  ∀ n, P15249926647719210057.a n = A060755 n

end A060755

/-! ## A060755.P12320589358420058137

`log2(2^floor(n/2)/gcd(2^floor(n/2), or(2*n, n%4)))`
-/

namespace A060755.P12320589358420058137
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) / (Int.gcd (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) (Nat.lor (2 * n) (n % 4) : ℤ) : ℚ) : ℝ)

end

end A060755.P12320589358420058137

namespace A060755

/-- `log2(2^floor(n/2)/gcd(2^floor(n/2), or(2*n, n%4)))` -/
def P12320589358420058137.Spec : Prop :=
  ∀ n, P12320589358420058137.a n = (A060755 n : ℝ)

end A060755

/-!
# A060756: a(n) is the smallest number for which exactly n primes are bounded between a(n) and 2a(n) exclusively.

The programs for A060756, the canonical program `A060756.P11510902172715851838` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060756 has offset 0).

The definition of A060756 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1943 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060756.P11510902172715851838

`fo[A060715(n+1)]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060756

/-- `fo[A060715(n+1)]+1` -/
def P11510902172715851838.Spec : Prop :=
  ∀ n, (P11510902172715851838.a n : ℤ) = A060756 n

theorem P11510902172715851838.correct : P11510902172715851838.Spec := by
  intro n
  simp only [A060756]

end A060756

/-! ## A060756.P1335963761461173137

`eq[A061670(n+1), A279848(n+3)]`
-/

namespace A060756.P1335963761461173137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279848 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060756.P1335963761461173137

namespace A060756

/-- `eq[A061670(n+1), A279848(n+3)]` -/
def P1335963761461173137.Spec : Prop :=
  ∀ n, (P1335963761461173137.a n : ℤ) = A060756 n

end A060756

/-! ## A060756.P12011625165556121666

`A323622(n)+A293429(A373576(n+1))`
-/

namespace A060756.P12011625165556121666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323622 n + A293429 (A373576 (n + 1)).toNat

end

end A060756.P12011625165556121666

namespace A060756

/-- `A323622(n)+A293429(A373576(n+1))` -/
def P12011625165556121666.Spec : Prop :=
  ∀ n, P12011625165556121666.a n = A060756 n

end A060756

/-! ## A060756.P13179243536773540456

`record[A137847(A054712(2*n+1))-A193592(n)]`
-/

namespace A060756.P13179243536773540456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137847 (A054712 (2 * n + 1)).toNat - A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060756.P13179243536773540456

namespace A060756

/-- `record[A137847(A054712(2*n+1))-A193592(n)]` -/
def P13179243536773540456.Spec : Prop :=
  ∀ n, P13179243536773540456.a n = A060756 n

end A060756

/-! ## A060756.P2517293729025173345

`A359682(2*n+1)-A128428(A125135(n+5))`
-/

namespace A060756.P2517293729025173345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359682 (2 * n + 1) - A128428 (A125135 (n + 5)).toNat

end

end A060756.P2517293729025173345

namespace A060756

/-- `A359682(2*n+1)-A128428(A125135(n+5))` -/
def P2517293729025173345.Spec : Prop :=
  ∀ n, P2517293729025173345.a n = A060756 n

end A060756

/-!
# A060757: a(n) = 4^(n^2).

The programs for A060757, the canonical program `A060757.P7635649960497566426` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060757 has offset 0).

The definition of A060757 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n²` (program `A060757.P7635649960497566426`, by `A060757.P7635649960497566426.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060757.P7635649960497566426

`4^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060757

/-- `4^n²` -/
def P7635649960497566426.Spec : Prop :=
  ∀ n, (P7635649960497566426.a n : ℤ) = A060757 n

theorem P7635649960497566426.correct : P7635649960497566426.Spec := by
  intro n
  simp only [A060757]

end A060757

/-!
# A060758: a(n) = 5^(n^2).

The programs for A060758, the canonical program `A060758.P7256117949719674031` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060758 has offset 0).

The definition of A060758 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n²` (program `A060758.P7256117949719674031`, by `A060758.P7256117949719674031.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060758.P7256117949719674031

`5^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060758

/-- `5^n²` -/
def P7256117949719674031.Spec : Prop :=
  ∀ n, (P7256117949719674031.a n : ℤ) = A060758 n

theorem P7256117949719674031.correct : P7256117949719674031.Spec := by
  intro n
  simp only [A060758]

end A060758

/-!
# A060759: a(n) = 7^(n^2).

The programs for A060759, the canonical program `A060759.P8100451158984530122` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060759 has offset 0).

The definition of A060759 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n²` (program `A060759.P8100451158984530122`, by `A060759.P8100451158984530122.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060759.P8100451158984530122

`7^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060759

/-- `7^n²` -/
def P8100451158984530122.Spec : Prop :=
  ∀ n, (P8100451158984530122.a n : ℤ) = A060759 n

theorem P8100451158984530122.correct : P8100451158984530122.Spec := by
  intro n
  simp only [A060759]

end A060759

/-!
# A060760: a(n) = 8^(n^2).

The programs for A060760, the canonical program `A060760.P5847382103380211972` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060760 has offset 0).

The definition of A060760 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n²` (program `A060760.P5847382103380211972`, by `A060760.P5847382103380211972.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060760.P5847382103380211972

`8^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060760

/-- `8^n²` -/
def P5847382103380211972.Spec : Prop :=
  ∀ n, (P5847382103380211972.a n : ℤ) = A060760 n

theorem P5847382103380211972.correct : P5847382103380211972.Spec := by
  intro n
  simp only [A060760]

end A060760

/-!
# A060761: a(n) = 9^(n^2).

The programs for A060761, the canonical program `A060761.P8195413406555080930` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060761 has offset 0).

The definition of A060761 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9^n²` (program `A060761.P8195413406555080930`, by `A060761.P8195413406555080930.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060761.P8195413406555080930

`9^n²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060761

/-- `9^n²` -/
def P8195413406555080930.Spec : Prop :=
  ∀ n, (P8195413406555080930.a n : ℤ) = A060761 n

theorem P8195413406555080930.correct : P8195413406555080930.Spec := by
  intro n
  simp only [A060761]

end A060761

/-!
# A060762: Number of conjugacy classes (the same as the number of irreducible representations) in the dihedral group with 2n elements.

The programs for A060762, the canonical program `A060762.P1628905812398900479` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060762 has offset 1).

The definition of A060762 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060762.P17601405008380021951

`ogf((2+2x-3x^2)/(1-x-x^2+x^3))`
-/

namespace A060762.P17601405008380021951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -3] [1, -1, -1, 1] n

end

end A060762.P17601405008380021951

namespace A060762

/-- `ogf((2+2x-3x^2)/(1-x-x^2+x^3))` -/
def P17601405008380021951.Spec : Prop :=
  ∀ n, P17601405008380021951.a n = A060762 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17601405008380021951.correct : P17601405008380021951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060762, Nat.add_sub_cancel, A060762.P17601405008380021951.a, A060762.P1628905812398900479.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060762

/-! ## A060762.P1628905812398900479

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=4, a(2)=3`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060762

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P1628905812398900479.Spec : Prop :=
  ∀ n, P1628905812398900479.a n = A060762 (n + 1)

theorem P1628905812398900479.correct : P1628905812398900479.Spec := by
  intro n
  simp only [A060762, Nat.add_sub_cancel]

end A060762

/-! ## A060762.P16621104550162929784

`1+a(n-2)` with `a(0)=2, a(1)=4`
-/

namespace A060762.P16621104550162929784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  1 + a (n - 2)

end

end A060762.P16621104550162929784

namespace A060762

/-- `1+a(n-2)` -/
def P16621104550162929784.Spec : Prop :=
  ∀ n, (P16621104550162929784.a n : ℤ) = A060762 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16621104550162929784.correct : P16621104550162929784.Spec := by
  sequence_tactic Tactics.keepers_merged [A060762] [A060762.P16621104550162929784.a, A060762.P1628905812398900479.a] []

end A060762

/-! ## A060762.P13716843000587593801

`ceil(xor(1, 5+n)/2)`
-/

namespace A060762.P13716843000587593801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (5 + n) : ℚ) / 2⌉

end

end A060762.P13716843000587593801

namespace A060762

/-- `ceil(xor(1, 5+n)/2)` -/
def P13716843000587593801.Spec : Prop :=
  ∀ n, P13716843000587593801.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P4679233934989925538

`round(xor(1, 5+n)/2)`
-/

namespace A060762.P4679233934989925538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (5 + n) : ℚ) / 2)

end

end A060762.P4679233934989925538

namespace A060762

/-- `round(xor(1, 5+n)/2)` -/
def P4679233934989925538.Spec : Prop :=
  ∀ n, P4679233934989925538.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P15334266039248826978

`Δ[ceil(((n+5)/2)²)]`
-/

namespace A060762.P15334266039248826978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 5 : ℚ) / 2) ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060762.P15334266039248826978

namespace A060762

/-- `Δ[ceil(((n+5)/2)²)]` -/
def P15334266039248826978.Spec : Prop :=
  ∀ n, P15334266039248826978.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P281004014418984879

`3-∑[(-2)^(n%2)]`
-/

namespace A060762.P281004014418984879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060762.P281004014418984879

namespace A060762

/-- `3-∑[(-2)^(n%2)]` -/
def P281004014418984879.Spec : Prop :=
  ∀ n, P281004014418984879.a n = A060762 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P281004014418984879.correct : P281004014418984879.Spec := by
  sequence_tactic Tactics.keepers_merged [A060762] [A060762.P281004014418984879.f1, A060762.P281004014418984879.a, A060762.P1628905812398900479.a] []

end A060762

/-! ## A060762.P14210573173599684637

`∑[1-a(n-1)]` with `a(0)=2, a(1)=2`
-/

namespace A060762.P14210573173599684637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060762.P14210573173599684637

namespace A060762

/-- `∑[1-a(n-1)]` -/
def P14210573173599684637.Spec : Prop :=
  ∀ n, P14210573173599684637.a n = A060762 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14210573173599684637.correct : P14210573173599684637.Spec := by
  sequence_tactic Tactics.keepers_merged [A060762] [A060762.P14210573173599684637.f1, A060762.P14210573173599684637.a, A060762.P1628905812398900479.a] []

end A060762

/-! ## A060762.P1240228418830145744

`5-(a(n-1)-n)` with `a(0)=2`
-/

namespace A060762.P1240228418830145744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  5 - (a (n - 1) - (n : ℤ))

end

end A060762.P1240228418830145744

namespace A060762

/-- `5-(a(n-1)-n)` -/
def P1240228418830145744.Spec : Prop :=
  ∀ n, P1240228418830145744.a n = A060762 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1240228418830145744.correct : P1240228418830145744.Spec := by
  sequence_tactic Tactics.keepers_merged [A060762] [A060762.P1240228418830145744.a, A060762.P1628905812398900479.a] []

end A060762

/-! ## A060762.P1933841098235737522

`(xor(6, gcd(2, n))+n)/2`
-/

namespace A060762.P1933841098235737522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 6 (Nat.gcd 2 n) + n : ℚ) / 2

end

end A060762.P1933841098235737522

namespace A060762

/-- `(xor(6, gcd(2, n))+n)/2` -/
def P1933841098235737522.Spec : Prop :=
  ∀ n, P1933841098235737522.a n = (A060762 (n + 1) : ℚ)

end A060762

/-! ## A060762.P11868258349142884558

`∑[∑[ogf((2+2x-3x^2)/(1+x))]]`
-/

namespace A060762.P11868258349142884558
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -3] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060762.P11868258349142884558

namespace A060762

/-- `∑[∑[ogf((2+2x-3x^2)/(1+x))]]` -/
def P11868258349142884558.Spec : Prop :=
  ∀ n, P11868258349142884558.a n = A060762 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11868258349142884558.correct : P11868258349142884558.Spec := by
  sequence_tactic Tactics.keepers_merged [A060762] [A060762.P11868258349142884558.f2, A060762.P11868258349142884558.f1, A060762.P11868258349142884558.a, A060762.P1628905812398900479.a] []

end A060762

/-! ## A060762.P10271901933613761358

`floor((xor(1, n+1)+5)/2)`
-/

namespace A060762.P10271901933613761358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (n + 1) + 5 : ℚ) / 2⌋

end

end A060762.P10271901933613761358

namespace A060762

/-- `floor((xor(1, n+1)+5)/2)` -/
def P10271901933613761358.Spec : Prop :=
  ∀ n, P10271901933613761358.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P298880537153726794

`∑[3*and(1, n)]-(n-2)`
-/

namespace A060762.P298880537153726794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 2)

end

end A060762.P298880537153726794

namespace A060762

/-- `∑[3*and(1, n)]-(n-2)` -/
def P298880537153726794.Spec : Prop :=
  ∀ n, P298880537153726794.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P14441532061790984407

`∑[and(3, -n²)]-(n-2)`
-/

namespace A060762.P14441532061790984407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (-(n ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n : ℤ) - 2)

end

end A060762.P14441532061790984407

namespace A060762

/-- `∑[and(3, -n²)]-(n-2)` -/
def P14441532061790984407.Spec : Prop :=
  ∀ n, P14441532061790984407.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P14748481920968403888

`(n-gcd(4, n*n))/2+4`
-/

namespace A060762.P14748481920968403888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.gcd 4 (n * n) : ℤ) : ℚ) / 2 + 4

end

end A060762.P14748481920968403888

namespace A060762

/-- `(n-gcd(4, n*n))/2+4` -/
def P14748481920968403888.Spec : Prop :=
  ∀ n, P14748481920968403888.a n = (A060762 (n + 1) : ℚ)

end A060762

/-! ## A060762.P1820542055034332892

`((and(1, n)+1)²+n+3)/2`
-/

namespace A060762.P1820542055034332892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 n + 1) ^ 2 + (n + 3) : ℚ) / 2

end

end A060762.P1820542055034332892

namespace A060762

/-- `((and(1, n)+1)²+n+3)/2` -/
def P1820542055034332892.Spec : Prop :=
  ∀ n, P1820542055034332892.a n = (A060762 (n + 1) : ℚ)

end A060762

/-! ## A060762.P14864932026708327813

`floor(or(1, n+3)-(n+1)/2)`
-/

namespace A060762.P14864932026708327813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 (n + 3) : ℚ) - (n + 1 : ℚ) / 2⌋

end

end A060762.P14864932026708327813

namespace A060762

/-- `floor(or(1, n+3)-(n+1)/2)` -/
def P14864932026708327813.Spec : Prop :=
  ∀ n, P14864932026708327813.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P2768780919024408631

`ceil(or(1, n+1)-(n-2)/2)`
-/

namespace A060762.P2768780919024408631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor 1 (n + 1) : ℚ) - ((n : ℤ) - 2 : ℚ) / 2⌉

end

end A060762.P2768780919024408631

namespace A060762

/-- `ceil(or(1, n+1)-(n-2)/2)` -/
def P2768780919024408631.Spec : Prop :=
  ∀ n, P2768780919024408631.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P2512063081110066340

`round(or(1, n+1)-(n-2)/2)`
-/

namespace A060762.P2512063081110066340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 1 (n + 1) : ℚ) - ((n : ℤ) - 2 : ℚ) / 2)

end

end A060762.P2512063081110066340

namespace A060762

/-- `round(or(1, n+1)-(n-2)/2)` -/
def P2512063081110066340.Spec : Prop :=
  ∀ n, P2512063081110066340.a n = A060762 (n + 1)

end A060762

/-! ## A060762.P6840440703610206477

`ceil(2*and(1, n)+(n+3)/2)`
-/

namespace A060762.P6840440703610206477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * Nat.land 1 n : ℚ) + (n + 3 : ℚ) / 2⌉

end

end A060762.P6840440703610206477

namespace A060762

/-- `ceil(2*and(1, n)+(n+3)/2)` -/
def P6840440703610206477.Spec : Prop :=
  ∀ n, P6840440703610206477.a n = A060762 (n + 1)

end A060762

/-!
# A060763: Number of distinct differences between consecutive divisors (ordered by increasing magnitude) of n which are not also divisors of n.

The programs for A060763, there is no canonical definition to state claims against.
-/

/-! ## A060763.P3910481641373372438

`A360118(n+1)-A010052(A033551(3*n+2))`
-/

namespace A060763.P3910481641373372438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360118 (n + 1) - A010052 (A033551 (3 * n + 2)).toNat

end

end A060763.P3910481641373372438

/-! ## A060763.P9040206431322951776

`A360118(n+1)-A360109(A131686(n+1))`
-/

namespace A060763.P9040206431322951776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360118 (n + 1) - A360109 (A131686 (n + 1)).toNat

end

end A060763.P9040206431322951776

/-! ## A060763.P3401123032296776183

`A001222(A295657(A052552(n)+1)*A300330(n+1))`
-/

namespace A060763.P3401123032296776183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A295657 (A052552 n + 1).toNat * A300330 (n + 1)).toNat

end

end A060763.P3401123032296776183

/-! ## A060763.P16708930395163460408

`A237271(n+1)-A213729(A130561(n+1))`
-/

namespace A060763.P16708930395163460408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1) - A213729 (A130561 (n + 1)).toNat

end

end A060763.P16708930395163460408

/-! ## A060763.P13976749697025051335

`A237271(n+1)-A023532(A367301(n+1))`
-/

namespace A060763.P13976749697025051335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237271 (n + 1) - A023532 (A367301 (n + 1)).toNat

end

end A060763.P13976749697025051335

/-!
# A060764: Number of divisors of n which are not also differences between consecutive divisors (ordered by increasing magnitude) of n.

The programs for A060764, there is no canonical definition to state claims against.
-/

/-! ## A060764.P2265777757955752164

`A360119(n+1)+A360118(n+1)`
-/

namespace A060764.P2265777757955752164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360119 (n + 1) + A360118 (n + 1)

end

end A060764.P2265777757955752164

/-! ## A060764.P10190189989363694929

`∑{d}[n+1, A336040(A335665(#)*A336041(#))]`
-/

namespace A060764.P10190189989363694929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A336040 (A335665 d * A336041 d).toNat

end

end A060764.P10190189989363694929

/-! ## A060764.P9715605634013740310

`A360118(n+1)+A211111(A064771(3*n+5)*A065205(n+1))`
-/

namespace A060764.P9715605634013740310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360118 (n + 1) + A211111 (A064771 (3 * n + 5) * A065205 (n + 1)).toNat

end

end A060764.P9715605634013740310

/-! ## A060764.P12396131375453698651

`A325801(A153679(n+1))+∑{d}[n+1, #%2]`
-/

namespace A060764.P12396131375453698651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325801 (A153679 (n + 1)).toNat + ((∑ d ∈ Nat.divisors (f1 n), d % 2 : ℕ) : ℤ)

end

end A060764.P12396131375453698651

/-! ## A060764.P10579910091814265577

`gcd(A328859(n+1)+A000005(n+1), A319696(n+1))`
-/

namespace A060764.P10579910091814265577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328859 (n + 1) + A000005 (n + 1)) (A319696 (n + 1))

end

end A060764.P10579910091814265577

/-!
# A060765: Numbers n such that every difference between consecutive divisors (ordered by increasing magnitude) of n is also a divisor of n.

The programs for A060765, there is no canonical definition to state claims against.
-/

/-! ## A060765.P5407866149492208896

`eq[0, A060763(n+1)]+1`
-/

namespace A060765.P5407866149492208896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060763 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060765.P5407866149492208896

/-! ## A060765.P15736588807269302868

`eq[3, A003961(a(A060763(n)))]` with `a(0)=2`
-/

namespace A060765.P15736588807269302868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A003961 (f2 (A060763 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060765.P15736588807269302868

/-! ## A060765.P7379860465909390312

`record[gcd(A000027(n+1), A060763(n+1))]`
-/

namespace A060765.P7379860465909390312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A060763 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060765.P7379860465909390312

/-! ## A060765.P9624431454061486080

`record[n+1-A004396(n)*A060763(n+1)]`
-/

namespace A060765.P9624431454061486080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A004396 n * A060763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060765.P9624431454061486080

/-! ## A060765.P16605863758914591860

`record[n+1-A060763(n+1)*A108773(n)]`
-/

namespace A060765.P16605863758914591860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A060763 (n + 1) * A108773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060765.P16605863758914591860

/-! ## A060765.P6725781451824548902

`A060654(record[n*(2-A060763(n+1))]+2)`
-/

namespace A060765.P6725781451824548902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (2 - A060763 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060654 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2).toNat

end

end A060765.P6725781451824548902

/-!
# A060766: Least common multiple of differences between consecutive divisors of n (ordered by size).

The programs for A060766, there is no canonical definition to state claims against.
-/

/-! ## A060766.P10588134172055352381

`A290103(A328023(n+2))`
-/

namespace A060766.P10588134172055352381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (A328023 (n + 2)).toNat

end

end A060766.P10588134172055352381

/-! ## A060766.P10199702415322426353

`lcm(A008480(A154117(n)), A060681(n+2))`
-/

namespace A060766.P10199702415322426353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008480 (A154117 n).toNat) (A060681 (n + 2))

end

end A060766.P10199702415322426353

/-! ## A060766.P6759002296335341632

`A060681(n+2)*A118914(A345170(2*(n+2)))`
-/

namespace A060766.P6759002296335341632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (n + 2) * A118914 (A345170 (2 * (n + 2))).toNat

end

end A060766.P6759002296335341632

/-!
# A060769: "Overdue" primes: upper ends of prime gaps that are larger than the prime number theorem predicts.

The programs for A060769, there is no canonical definition to state claims against.
-/

/-! ## A060769.P8695060651099702126

`p?[A175076(n+1)+A107393(A007921(n+1))]`
-/

namespace A060769.P8695060651099702126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175076 (n + 1) + A107393 (A007921 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060769.P8695060651099702126

/-! ## A060769.P1724310650935832524

`A134100(∑[A306860(n)!])`
-/

namespace A060769.P1724310650935832524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A306860 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134100 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060769.P1724310650935832524

/-! ## A060769.P12065902961542692207

`filter[A102791(n+5), A174275(#)]`
-/

namespace A060769.P12065902961542692207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102791 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174275 (f1 j).toNat = 1) n)

end

end A060769.P12065902961542692207

/-!
# A060770: "Early" primes: upper ends of prime gaps that are smaller than the prime number theorem predicts.

The programs for A060770, there is no canonical definition to state claims against.
-/

/-! ## A060770.P15870795294277587281

`A006530(A337544(A124589(n+1)²))`
-/

namespace A060770.P15870795294277587281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A337544 (A124589 (n + 1) ^ 2).toNat).toNat

end

end A060770.P15870795294277587281

/-! ## A060770.P3478401411465716550

`A117366(A002095(n)*A124589(n+1))`
-/

namespace A060770.P3478401411465716550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117366 (A002095 n * A124589 (n + 1)).toNat

end

end A060770.P3478401411465716550

/-! ## A060770.P2836895223243850069

`A123318(A061771(n+1))`
-/

namespace A060770.P2836895223243850069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A061771 (n + 1)).toNat

end

end A060770.P2836895223243850069

/-! ## A060770.P8650611873465151225

`A094548(A061771(n+1))`
-/

namespace A060770.P8650611873465151225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094548 (A061771 (n + 1)).toNat

end

end A060770.P8650611873465151225

/-!
# A060771: Upper ends of record prime gaps under consideration of the prime number theorem.

The programs for A060771, there is no canonical definition to state claims against.
-/

/-! ## A060771.P6422600042384809308

`∪[A000101(n+1), A130284(A016754(2*n))]`
-/

namespace A060771.P6422600042384809308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000101 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130284 (A016754 (2 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060771.P6422600042384809308

/-! ## A060771.P18388980063768312656

`p?[∪[A000101(n+1), A018776(n+1)]]`
-/

namespace A060771.P18388980063768312656
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000101 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018776 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A060771.P18388980063768312656

/-! ## A060771.P14106268870602471850

`or(A178334(A102726(2*(n+2))), A253049(n+1))`
-/

namespace A060771.P14106268870602471850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A178334 (A102726 (2 * (n + 2))).toNat) (A253049 (n + 1))

end

end A060771.P14106268870602471850

/-!
# A060772: Minimal Thompson primes: a(n) is the smallest prime expressible as p1*p2*...*pk-q1*q2*...*qj, where k+j=n and {p1,...,qj} are the first n primes.

The programs for A060772, there is no canonical definition to state claims against.
-/

/-! ## A060772.P658675651223809792

`A003967(A246463(n+3))`
-/

namespace A060772.P658675651223809792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003967 (A246463 (n + 3)).toNat

end

end A060772.P658675651223809792

/-! ## A060772.P15721322582487616011

`A246463(A039723(n)+3)`
-/

namespace A060772.P15721322582487616011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246463 (A039723 n + 3).toNat

end

end A060772.P15721322582487616011

/-! ## A060772.P13786211932940494658

`A006530(2*A246463(n+3))`
-/

namespace A060772.P13786211932940494658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A246463 (n + 3)).toNat

end

end A060772.P13786211932940494658

/-!
# A060773: Numbers having a unique partition into three nonnegative triangular numbers.

The programs for A060773, there is no canonical definition to state claims against.
-/

/-! ## A060773.P14408120615448018894

`eq[1, A002636(n)]`
-/

namespace A060773.P14408120615448018894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002636 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060773.P14408120615448018894

/-! ## A060773.P9969655390216712984

`floor(A085616(n+1)/8)`
-/

namespace A060773.P9969655390216712984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A085616 (n + 1) : ℚ) / 8⌋

end

end A060773.P9969655390216712984

/-! ## A060773.P15379482279326295404

`eq[1, A000164(8*n+3)]`
-/

namespace A060773.P15379482279326295404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 (8 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060773.P15379482279326295404

/-! ## A060773.P1945889075639904525

`lt[A025427(8*n+3), 2]`
-/

namespace A060773.P1945889075639904525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 (8 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A060773.P1945889075639904525

/-! ## A060773.P9903499802780142305

`A025480(A085616(n+1))`
-/

namespace A060773.P9903499802780142305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A085616 (n + 1)).toNat

end

end A060773.P9903499802780142305

/-!
# A060774: a(n) = number of lattice paths from (0,0,0) to (n,n,n) along the cracks on the surface of a Rubik-ized n X n X n cube so that no step increases distance from goal.

The programs for A060774, there is no canonical definition to state claims against.
-/

/-! ## A060774.P15453921249407714639

`A225094(∑[n+3]+n+3)`
-/

namespace A060774.P15453921249407714639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225094 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A060774.P15453921249407714639

/-! ## A060774.P3355780746164429748

`record[A225094(eq[1, A210472(n+2)])]`
-/

namespace A060774.P3355780746164429748
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210472 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225094 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060774.P3355780746164429748

/-! ## A060774.P3910668029893636507

`record[A225094(A046691(A020986(n)))]`
-/

namespace A060774.P3910668029893636507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225094 (A046691 (A020986 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060774.P3910668029893636507

/-! ## A060774.P11939232935166169889

`record[A225094(A046691(A328577(n)))]`
-/

namespace A060774.P11939232935166169889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225094 (A046691 (A328577 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060774.P11939232935166169889

/-!
# A060775: The greatest divisor d|n such that d < n/d, with a(1) = 1.

The programs for A060775, there is no canonical definition to state claims against.
-/

/-! ## A060775.P17458650158935896008

`(1+n)/A140271(1+n)`
-/

namespace A060775.P17458650158935896008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A140271 (1 + n) : ℚ)

end

end A060775.P17458650158935896008

/-! ## A060775.P6099924861129238932

`floor(acot(A140271(n+1))*A000037(n+1))`
-/

namespace A060775.P6099924861129238932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A140271 (n + 1) : ℝ) * (A000037 (n + 1) : ℝ)⌋

end

end A060775.P6099924861129238932

/-! ## A060775.P7010170864805064289

`round(acot(A140271(n+1))*A000027(n+1))`
-/

namespace A060775.P7010170864805064289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A140271 (n + 1) : ℝ) * (A000027 (n + 1) : ℝ))

end

end A060775.P7010170864805064289

/-! ## A060775.P7793706918023427968

`A056538(A054519(n)+Δ[A091627(n)])`
-/

namespace A060775.P7793706918023427968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091627 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (A054519 n + (f1 (n + 1) - f1 n)).toNat

end

end A060775.P7793706918023427968

/-! ## A060775.P11105071939046925503

`(n+1)/A027750(A054519(n)+A038548(n+1))`
-/

namespace A060775.P11105071939046925503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A027750 (A054519 n + A038548 (n + 1)).toNat : ℚ)

end

end A060775.P11105071939046925503

/-! ## A060775.P18349427976211239169

`(n+1)/A027750(A038548(n+1)+A006218(n)+1)`
-/

namespace A060775.P18349427976211239169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A027750 (A038548 (n + 1) + (A006218 n + 1)).toNat : ℚ)

end

end A060775.P18349427976211239169

/-! ## A060775.P13390561797957262232

`A219158(A140271(n+1)+∑[n])`
-/

namespace A060775.P13390561797957262232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219158 (A140271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060775.P13390561797957262232

/-! ## A060775.P15745688180487284084

`A234575(A140271(n+1)+∑[n])`
-/

namespace A060775.P15745688180487284084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A140271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060775.P15745688180487284084

/-! ## A060775.P6962838951116391068

`A051537(A140271(n+1)+∑[n])`
-/

namespace A060775.P6962838951116391068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051537 (A140271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060775.P6962838951116391068

/-! ## A060775.P2498137540878218357

`A126988(A140271(n+1)+∑[n])`
-/

namespace A060775.P2498137540878218357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126988 (A140271 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A060775.P2498137540878218357

/-! ## A060775.P7602000586497247397

`A054531(A140271(n+1)+A000217(n))`
-/

namespace A060775.P7602000586497247397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054531 (A140271 (n + 1) + A000217 n).toNat

end

end A060775.P7602000586497247397

/-! ## A060775.P13316428448778893074

`A002034(A363520(n+1))`
-/

namespace A060775.P13316428448778893074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A363520 (n + 1)).toNat

end

end A060775.P13316428448778893074

/-! ## A060775.P16084526863488448135

`sqrt(A366524((n+1)²))`
-/

namespace A060775.P16084526863488448135
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A366524 ((n + 1) ^ 2) : ℝ)

end

end A060775.P16084526863488448135

/-! ## A060775.P16595562518558384741

`A033676(A366524(A008833((n+1)²)))`
-/

namespace A060775.P16595562518558384741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (A366524 (A008833 ((n + 1) ^ 2)).toNat).toNat

end

end A060775.P16595562518558384741

/-!
# A060776: Smaller central (median) divisor of n!.

The programs for A060776, there is no canonical definition to state claims against.
-/

/-! ## A060776.P342051127441340665

`(n+1)!/A060777(n+1)`
-/

namespace A060776.P342051127441340665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) / (A060777 (n + 1) : ℚ)

end

end A060776.P342051127441340665

/-! ## A060776.P11481704987509259684

`A060777(n+1)-A061057(n+1)`
-/

namespace A060776.P11481704987509259684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060777 (n + 1) - A061057 (n + 1)

end

end A060776.P11481704987509259684

/-! ## A060776.P13618760916438852178

`record[A047920(n)]/A060777(n+1)`
-/

namespace A060776.P13618760916438852178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A060777 (n + 1) : ℚ)

end

end A060776.P13618760916438852178

/-! ## A060776.P7638484365819548017

`record[A098361(n)]/A060777(n+1)`
-/

namespace A060776.P7638484365819548017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A060777 (n + 1) : ℚ)

end

end A060776.P7638484365819548017

/-! ## A060776.P7587728004196972979

`A000142(n+1)/A060777(n+1)`
-/

namespace A060776.P7587728004196972979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A060777 (n + 1) : ℚ)

end

end A060776.P7587728004196972979

/-!
# A060777: Larger central (or median) divisor of n!.

The programs for A060777, there is no canonical definition to state claims against.
-/

/-! ## A060777.P117382404204311572

`A061057(n+1)+A060776(n+1)`
-/

namespace A060777.P117382404204311572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061057 (n + 1) + A060776 (n + 1)

end

end A060777.P117382404204311572

/-! ## A060777.P14045047686554699211

`A200743(n+1)/A060776(n+1)*A200744(n+1)`
-/

namespace A060777.P14045047686554699211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200743 (n + 1) : ℚ) / (A060776 (n + 1) : ℚ) * (A200744 (n + 1) : ℚ)

end

end A060777.P14045047686554699211

/-! ## A060777.P17844016735311951302

`A072488(n+1)/A060776(n+1)*A072489(n+1)`
-/

namespace A060777.P17844016735311951302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072488 (n + 1) : ℚ) / (A060776 (n + 1) : ℚ) * (A072489 (n + 1) : ℚ)

end

end A060777.P17844016735311951302

/-! ## A060777.P9571946156491346038

`∏[n+1]/A060776(n+1)`
-/

namespace A060777.P9571946156491346038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A060776 (n + 1) : ℚ)

end

end A060777.P9571946156491346038

/-! ## A060777.P15990217565784684580

`floor(record[A047920(n)]/A060776(n+1))`
-/

namespace A060777.P15990217565784684580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A060776 (n + 1) : ℚ)⌋

end

end A060777.P15990217565784684580

/-!
# A060778: a(n) = gcd(tau(n+1), tau(n)), where tau = A000005.

The programs for A060778, the canonical program `A060778.P264232021939492228` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060778 has offset 1).

The definition of A060778 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000005(n+2), A000005(n+1))` (program `A060778.P264232021939492228`, by `A060778.P264232021939492228.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060778.P6484492263109263926

`gcd(A000005(n+1), A000005(n+2))`
-/

namespace A060778.P6484492263109263926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 1)) (A000005 (n + 2))

end

end A060778.P6484492263109263926

namespace A060778

/-- `gcd(A000005(n+1), A000005(n+2))` -/
def P6484492263109263926.Spec : Prop :=
  ∀ n, (P6484492263109263926.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P264232021939492228

`gcd(A000005(n+2), A000005(n+1))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060778

/-- `gcd(A000005(n+2), A000005(n+1))` -/
def P264232021939492228.Spec : Prop :=
  ∀ n, (P264232021939492228.a n : ℤ) = A060778 (n + 1)

theorem P264232021939492228.correct : P264232021939492228.Spec := by
  intro n
  simp only [A060778, Nat.add_sub_cancel]

end A060778

/-! ## A060778.P14989346012782242718

`gcd(Δ[∏{e}[n+1, #+1]], ∏{e}[n+1, #+1])`
-/

namespace A060778.P14989346012782242718
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ)

end

end A060778.P14989346012782242718

namespace A060778

/-- `gcd(Δ[∏{e}[n+1, #+1]], ∏{e}[n+1, #+1])` -/
def P14989346012782242718.Spec : Prop :=
  ∀ n, (P14989346012782242718.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P9756419717881489995

`gcd(∏{e}[n+1, #+1], A000005(n+2))`
-/

namespace A060778.P9756419717881489995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A000005 (n + 2))

end

end A060778.P9756419717881489995

namespace A060778

/-- `gcd(∏{e}[n+1, #+1], A000005(n+2))` -/
def P9756419717881489995.Spec : Prop :=
  ∀ n, (P9756419717881489995.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P14283808286973634457

`gcd(A032741(n+1)+1, Δ[∏{e}[n+1, #+1]])`
-/

namespace A060778.P14283808286973634457
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A032741 (n + 1) + 1) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A060778.P14283808286973634457

namespace A060778

/-- `gcd(A032741(n+1)+1, Δ[∏{e}[n+1, #+1]])` -/
def P14283808286973634457.Spec : Prop :=
  ∀ n, (P14283808286973634457.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P15066651068891750511

`gcd(A000005(n+2), Δ[A006218(n)])`
-/

namespace A060778.P15066651068891750511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 2)) (f1 (n + 1) - f1 n)

end

end A060778.P15066651068891750511

namespace A060778

/-- `gcd(A000005(n+2), Δ[A006218(n)])` -/
def P15066651068891750511.Spec : Prop :=
  ∀ n, (P15066651068891750511.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P1153285537800719060

`gcd(Δ[A054519(n)], A051950(n+2))`
-/

namespace A060778.P1153285537800719060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A051950 (n + 2))

end

end A060778.P1153285537800719060

namespace A060778

/-- `gcd(Δ[A054519(n)], A051950(n+2))` -/
def P1153285537800719060.Spec : Prop :=
  ∀ n, (P1153285537800719060.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P14865384164473964430

`A092517(n+1)/A060779(n+1)`
-/

namespace A060778.P14865384164473964430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092517 (n + 1) : ℚ) / (A060779 (n + 1) : ℚ)

end

end A060778.P14865384164473964430

namespace A060778

/-- `A092517(n+1)/A060779(n+1)` -/
def P14865384164473964430.Spec : Prop :=
  ∀ n, P14865384164473964430.a n = (A060778 (n + 1) : ℚ)

end A060778

/-! ## A060778.P9318205488847551904

`gcd(A000005(n+1), A092405(n+1))`
-/

namespace A060778.P9318205488847551904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000005 (n + 1)) (A092405 (n + 1))

end

end A060778.P9318205488847551904

namespace A060778

/-- `gcd(A000005(n+1), A092405(n+1))` -/
def P9318205488847551904.Spec : Prop :=
  ∀ n, (P9318205488847551904.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P1742774231529208581

`2/A060779(n+1)*A063123(n+1)`
-/

namespace A060778.P1742774231529208581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A060779 (n + 1) : ℚ) * (A063123 (n + 1) : ℚ)

end

end A060778.P1742774231529208581

namespace A060778

/-- `2/A060779(n+1)*A063123(n+1)` -/
def P1742774231529208581.Spec : Prop :=
  ∀ n, P1742774231529208581.a n = (A060778 (n + 1) : ℚ)

end A060778

/-! ## A060778.P3131668021578655269

`A000005(n+1)/A060779(n+1)*A000005(n+2)`
-/

namespace A060778.P3131668021578655269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A060779 (n + 1) : ℚ) * (A000005 (n + 2) : ℚ)

end

end A060778.P3131668021578655269

namespace A060778

/-- `A000005(n+1)/A060779(n+1)*A000005(n+2)` -/
def P3131668021578655269.Spec : Prop :=
  ∀ n, P3131668021578655269.a n = (A060778 (n + 1) : ℚ)

end A060778

/-! ## A060778.P2852877980465475522

`gcd(A092405(n+1)+A060779(n+1), A060779(n+1))`
-/

namespace A060778.P2852877980465475522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A092405 (n + 1) + A060779 (n + 1)) (A060779 (n + 1))

end

end A060778.P2852877980465475522

namespace A060778

/-- `gcd(A092405(n+1)+A060779(n+1), A060779(n+1))` -/
def P2852877980465475522.Spec : Prop :=
  ∀ n, (P2852877980465475522.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P15966771788580201365

`gcd(Δ[A325765(n)], ∏{e}[n+1, #+1])`
-/

namespace A060778.P15966771788580201365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325765 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A060778.P15966771788580201365

namespace A060778

/-- `gcd(Δ[A325765(n)], ∏{e}[n+1, #+1])` -/
def P15966771788580201365.Spec : Prop :=
  ∀ n, (P15966771788580201365.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P12760119904210302270

`gcd(A329484(n+1), A329484(n+2))`
-/

namespace A060778.P12760119904210302270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A329484 (n + 1)) (A329484 (n + 2))

end

end A060778.P12760119904210302270

namespace A060778

/-- `gcd(A329484(n+1), A329484(n+2))` -/
def P12760119904210302270.Spec : Prop :=
  ∀ n, (P12760119904210302270.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P3598389146439498810

`gcd(A032741(n+1)+1, Δ[A070824(n+1)])`
-/

namespace A060778.P3598389146439498810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A032741 (n + 1) + 1) (f1 (n + 1) - f1 n)

end

end A060778.P3598389146439498810

namespace A060778

/-- `gcd(A032741(n+1)+1, Δ[A070824(n+1)])` -/
def P3598389146439498810.Spec : Prop :=
  ∀ n, (P3598389146439498810.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P14227353687783759203

`gcd(1-A049820(n+1)+n, Δ[A032741(n+1)])`
-/

namespace A060778.P14227353687783759203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A049820 (n + 1) + (n : ℤ)) (f1 (n + 1) - f1 n)

end

end A060778.P14227353687783759203

namespace A060778

/-- `gcd(1-A049820(n+1)+n, Δ[A032741(n+1)])` -/
def P14227353687783759203.Spec : Prop :=
  ∀ n, (P14227353687783759203.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P6821873081179029584

`gcd(A038040(n+1)/(n+1), Δ[1-A049820(n+1)+n])`
-/

namespace A060778.P6821873081179029584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A049820 (n + 1) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A038040 (n + 1) : ℚ) / (n + 1 : ℚ))) (f1 (n + 1) - f1 n)

end

end A060778.P6821873081179029584

namespace A060778

/-- `gcd(A038040(n+1)/(n+1), Δ[1-A049820(n+1)+n])` -/
def P6821873081179029584.Spec : Prop :=
  ∀ n, (P6821873081179029584.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P768773039138406471

`gcd(∑{d}[n+1, gcd(n, #)], A183063(2*(n+2)))`
-/

namespace A060778.P768773039138406471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ) (A183063 (2 * (n + 2)))

end

end A060778.P768773039138406471

namespace A060778

/-- `gcd(∑{d}[n+1, gcd(n, #)], A183063(2*(n+2)))` -/
def P768773039138406471.Spec : Prop :=
  ∀ n, (P768773039138406471.a n : ℤ) = A060778 (n + 1)

end A060778

/-! ## A060778.P11709180484986329399

`gcd(Δ[A048272(4*(n+1))], A048272(4*(n+1)))`
-/

namespace A060778.P11709180484986329399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (4 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A048272 (4 * (n + 1)))

end

end A060778.P11709180484986329399

namespace A060778

/-- `gcd(Δ[A048272(4*(n+1))], A048272(4*(n+1)))` -/
def P11709180484986329399.Spec : Prop :=
  ∀ n, (P11709180484986329399.a n : ℤ) = A060778 (n + 1)

end A060778

/-!
# A060779: a(n) = lcm(tau(n+1), tau(n)), where tau = A000005.

The programs for A060779, the canonical program `A060779.P6742782322133404121` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060779 has offset 1).

The definition of A060779 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(A000005(n+2), A000005(n+1))` (program `A060779.P6742782322133404121`, by `A060779.P6742782322133404121.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060779.P9833581635678453425

`lcm(A000005(n+1), A000005(n+2))`
-/

namespace A060779.P9833581635678453425
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000005 (n + 1)) (A000005 (n + 2))

end

end A060779.P9833581635678453425

namespace A060779

/-- `lcm(A000005(n+1), A000005(n+2))` -/
def P9833581635678453425.Spec : Prop :=
  ∀ n, (P9833581635678453425.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P6742782322133404121

`lcm(A000005(n+2), A000005(n+1))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060779

/-- `lcm(A000005(n+2), A000005(n+1))` -/
def P6742782322133404121.Spec : Prop :=
  ∀ n, (P6742782322133404121.a n : ℤ) = A060779 (n + 1)

theorem P6742782322133404121.correct : P6742782322133404121.Spec := by
  intro n
  simp only [A060779, Nat.add_sub_cancel]

end A060779

/-! ## A060779.P8496791799345540782

`lcm(∏{e}[n+2, #+1], A000005(n+1))`
-/

namespace A060779.P8496791799345540782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A000005 (n + 1))

end

end A060779.P8496791799345540782

namespace A060779

/-- `lcm(∏{e}[n+2, #+1], A000005(n+1))` -/
def P8496791799345540782.Spec : Prop :=
  ∀ n, (P8496791799345540782.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P949010744079197552

`lcm(∑{d}[n+1, gcd(n, #)], A000005(n+2))`
-/

namespace A060779.P949010744079197552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ) (A000005 (n + 2))

end

end A060779.P949010744079197552

namespace A060779

/-- `lcm(∑{d}[n+1, gcd(n, #)], A000005(n+2))` -/
def P949010744079197552.Spec : Prop :=
  ∀ n, (P949010744079197552.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P7252198042613791693

`lcm(Δ[A006218(n+1)], ∏{e}[n+1, #+1])`
-/

namespace A060779.P7252198042613791693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A060779.P7252198042613791693

namespace A060779

/-- `lcm(Δ[A006218(n+1)], ∏{e}[n+1, #+1])` -/
def P7252198042613791693.Spec : Prop :=
  ∀ n, (P7252198042613791693.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P636386376234800862

`lcm(A000005(n+2), Δ[A006218(n)])`
-/

namespace A060779.P636386376234800862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000005 (n + 2)) (f1 (n + 1) - f1 n)

end

end A060779.P636386376234800862

namespace A060779

/-- `lcm(A000005(n+2), Δ[A006218(n)])` -/
def P636386376234800862.Spec : Prop :=
  ∀ n, (P636386376234800862.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P6055018177622307458

`A092517(n+1)/A060778(n+1)`
-/

namespace A060779.P6055018177622307458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092517 (n + 1) : ℚ) / (A060778 (n + 1) : ℚ)

end

end A060779.P6055018177622307458

namespace A060779

/-- `A092517(n+1)/A060778(n+1)` -/
def P6055018177622307458.Spec : Prop :=
  ∀ n, P6055018177622307458.a n = (A060779 (n + 1) : ℚ)

end A060779

/-! ## A060779.P5851281454616542860

`lcm(A032741(n+1)+1, Δ[A006218(n+1)])`
-/

namespace A060779.P5851281454616542860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A032741 (n + 1) + 1) (f1 (n + 1) - f1 n)

end

end A060779.P5851281454616542860

namespace A060779

/-- `lcm(A032741(n+1)+1, Δ[A006218(n+1)])` -/
def P5851281454616542860.Spec : Prop :=
  ∀ n, (P5851281454616542860.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P9257573327608579637

`A000005(n+1)/A060778(n+1)*A000005(n+2)`
-/

namespace A060779.P9257573327608579637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A060778 (n + 1) : ℚ) * (A000005 (n + 2) : ℚ)

end

end A060779.P9257573327608579637

namespace A060779

/-- `A000005(n+1)/A060778(n+1)*A000005(n+2)` -/
def P9257573327608579637.Spec : Prop :=
  ∀ n, P9257573327608579637.a n = (A060779 (n + 1) : ℚ)

end A060779

/-! ## A060779.P6289189476260703788

`lcm(A329484(n+1), A329484(n+2))`
-/

namespace A060779.P6289189476260703788
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A329484 (n + 1)) (A329484 (n + 2))

end

end A060779.P6289189476260703788

namespace A060779

/-- `lcm(A329484(n+1), A329484(n+2))` -/
def P6289189476260703788.Spec : Prop :=
  ∀ n, (P6289189476260703788.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P1940765969426374116

`lcm(A320111(2*(n+1)), A320111(A103517(n+1)))`
-/

namespace A060779.P1940765969426374116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A320111 (2 * (n + 1))) (A320111 (A103517 (n + 1)).toNat)

end

end A060779.P1940765969426374116

namespace A060779

/-- `lcm(A320111(2*(n+1)), A320111(A103517(n+1)))` -/
def P1940765969426374116.Spec : Prop :=
  ∀ n, (P1940765969426374116.a n : ℤ) = A060779 (n + 1)

end A060779

/-! ## A060779.P4621508204561220092

`A000005(∑[2*(n+1)])/A060778(n+1)`
-/

namespace A060779.P4621508204561220092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (A060778 (n + 1) : ℚ)

end

end A060779.P4621508204561220092

namespace A060779

/-- `A000005(∑[2*(n+1)])/A060778(n+1)` -/
def P4621508204561220092.Spec : Prop :=
  ∀ n, P4621508204561220092.a n = (A060779 (n + 1) : ℚ)

end A060779

/-!
# A060780: a(n) = gcd(sigma(n+1), sigma(n)), where sigma = A000203.

The programs for A060780, the canonical program `A060780.P18068939114081509485` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060780 has offset 1).

The definition of A060780 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000203(n+2), A000203(n+1))` (program `A060780.P18068939114081509485`, by `A060780.P18068939114081509485.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060780.P1072163439177638373

`gcd(A000203(n+1), A000203(n+2))`
-/

namespace A060780.P1072163439177638373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (A000203 (n + 2))

end

end A060780.P1072163439177638373

namespace A060780

/-- `gcd(A000203(n+1), A000203(n+2))` -/
def P1072163439177638373.Spec : Prop :=
  ∀ n, (P1072163439177638373.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P18068939114081509485

`gcd(A000203(n+2), A000203(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060780

/-- `gcd(A000203(n+2), A000203(n+1))` -/
def P18068939114081509485.Spec : Prop :=
  ∀ n, (P18068939114081509485.a n : ℤ) = A060780 (n + 1)

theorem P18068939114081509485.correct : P18068939114081509485.Spec := by
  intro n
  simp only [A060780, Nat.add_sub_cancel]

end A060780

/-! ## A060780.P10114677887655305549

`gcd(Δ[∑{d}[1+n, #]], ∑{d}[1+n, #])`
-/

namespace A060780.P10114677887655305549
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ((∑ d ∈ Nat.divisors (f3 n), d : ℕ) : ℤ)

end

end A060780.P10114677887655305549

namespace A060780

/-- `gcd(Δ[∑{d}[1+n, #]], ∑{d}[1+n, #])` -/
def P10114677887655305549.Spec : Prop :=
  ∀ n, (P10114677887655305549.a n : ℤ) = A060780 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10114677887655305549.correct : P10114677887655305549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060780] [A060780.P10114677887655305549.f2, A060780.P10114677887655305549.f1, A060780.P10114677887655305549.f3, A060780.P10114677887655305549.a, A060780.P18068939114081509485.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A060780

/-! ## A060780.P12306369179903891722

`gcd(∑{d}[n+1, #], A092403(n+1))`
-/

namespace A060780.P12306369179903891722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A092403 (n + 1))

end

end A060780.P12306369179903891722

namespace A060780

/-- `gcd(∑{d}[n+1, #], A092403(n+1))` -/
def P12306369179903891722.Spec : Prop :=
  ∀ n, (P12306369179903891722.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P274426892888561355

`gcd(A000203(n+1), ∑{d}[n+2, #])`
-/

namespace A060780.P274426892888561355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A060780.P274426892888561355

namespace A060780

/-- `gcd(A000203(n+1), ∑{d}[n+2, #])` -/
def P274426892888561355.Spec : Prop :=
  ∀ n, (P274426892888561355.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P9323685711403247265

`gcd(Δ[∑{d}[n+1, #]], A143348(n+1))`
-/

namespace A060780.P9323685711403247265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (A143348 (n + 1))

end

end A060780.P9323685711403247265

namespace A060780

/-- `gcd(Δ[∑{d}[n+1, #]], A143348(n+1))` -/
def P9323685711403247265.Spec : Prop :=
  ∀ n, (P9323685711403247265.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P3883243326682534182

`gcd(Δ[A160664(n)], A053222(n+1))`
-/

namespace A060780.P3883243326682534182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A053222 (n + 1))

end

end A060780.P3883243326682534182

namespace A060780

/-- `gcd(Δ[A160664(n)], A053222(n+1))` -/
def P3883243326682534182.Spec : Prop :=
  ∀ n, (P3883243326682534182.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P2940392961557781194

`gcd(Δ[A330725(n)], A077086(n+1))`
-/

namespace A060780.P2940392961557781194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A077086 (n + 1))

end

end A060780.P2940392961557781194

namespace A060780

/-- `gcd(Δ[A330725(n)], A077086(n+1))` -/
def P2940392961557781194.Spec : Prop :=
  ∀ n, (P2940392961557781194.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P3943947569158570130

`A060781(n+1)/A083538(n+1)`
-/

namespace A060780.P3943947569158570130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060781 (n + 1) : ℚ) / (A083538 (n + 1) : ℚ)

end

end A060780.P3943947569158570130

namespace A060780

/-- `A060781(n+1)/A083538(n+1)` -/
def P3943947569158570130.Spec : Prop :=
  ∀ n, P3943947569158570130.a n = (A060780 (n + 1) : ℚ)

end A060780

/-! ## A060780.P16577011804368432054

`A083539(n+1)/A060781(n+1)`
-/

namespace A060780.P16577011804368432054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083539 (n + 1) : ℚ) / (A060781 (n + 1) : ℚ)

end

end A060780.P16577011804368432054

namespace A060780

/-- `A083539(n+1)/A060781(n+1)` -/
def P16577011804368432054.Spec : Prop :=
  ∀ n, P16577011804368432054.a n = (A060780 (n + 1) : ℚ)

end A060780

/-! ## A060780.P9593318950659640094

`gcd(A088580(n+1)-1, abs(A053222(n+1)))`
-/

namespace A060780.P9593318950659640094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A088580 (n + 1) - 1) |A053222 (n + 1)|

end

end A060780.P9593318950659640094

namespace A060780

/-- `gcd(A088580(n+1)-1, abs(A053222(n+1)))` -/
def P9593318950659640094.Spec : Prop :=
  ∀ n, (P9593318950659640094.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P7765305317581107541

`gcd(A155085(n+1)-(n+1), Δ[A155085(n+1)-(n+1)])`
-/

namespace A060780.P7765305317581107541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155085 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A155085 (n + 1) - (n + 1 : ℤ)) (f1 (n + 1) - f1 n)

end

end A060780.P7765305317581107541

namespace A060780

/-- `gcd(A155085(n+1)-(n+1), Δ[A155085(n+1)-(n+1)])` -/
def P7765305317581107541.Spec : Prop :=
  ∀ n, (P7765305317581107541.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P12751936812883308947

`A000203(n+1)/A060781(n+1)*A000203(n+2)`
-/

namespace A060780.P12751936812883308947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A060781 (n + 1) : ℚ) * (A000203 (n + 2) : ℚ)

end

end A060780.P12751936812883308947

namespace A060780

/-- `A000203(n+1)/A060781(n+1)*A000203(n+2)` -/
def P12751936812883308947.Spec : Prop :=
  ∀ n, P12751936812883308947.a n = (A060780 (n + 1) : ℚ)

end A060780

/-! ## A060780.P9763445844738002578

`gcd(A143348(n+1), A143348(n+2))`
-/

namespace A060780.P9763445844738002578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143348 (n + 1)) (A143348 (n + 2))

end

end A060780.P9763445844738002578

namespace A060780

/-- `gcd(A143348(n+1), A143348(n+2))` -/
def P9763445844738002578.Spec : Prop :=
  ∀ n, (P9763445844738002578.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P9269946912329350855

`gcd(A272211(n+1), A272211(n+2))`
-/

namespace A060780.P9269946912329350855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A272211 (n + 1)) (A272211 (n + 2))

end

end A060780.P9269946912329350855

namespace A060780

/-- `gcd(A272211(n+1), A272211(n+2))` -/
def P9269946912329350855.Spec : Prop :=
  ∀ n, (P9269946912329350855.a n : ℤ) = A060780 (n + 1)

end A060780

/-! ## A060780.P4537467947922230532

`gcd(A001065(n+1)+n+1, Δ[A001065(n+1)+n+1])`
-/

namespace A060780.P4537467947922230532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001065 (n + 1) + (n + 1 : ℤ)) (f1 (n + 1) - f1 n)

end

end A060780.P4537467947922230532

namespace A060780

/-- `gcd(A001065(n+1)+n+1, Δ[A001065(n+1)+n+1])` -/
def P4537467947922230532.Spec : Prop :=
  ∀ n, (P4537467947922230532.a n : ℤ) = A060780 (n + 1)

end A060780

/-!
# A060781: a(n) = lcm(sigma(n+1), sigma(n)), where sigma = A000203.

The programs for A060781, the canonical program `A060781.P4512069175949259603` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060781 has offset 1).

The definition of A060781 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `lcm(A000203(n+2), A000203(n+1))` (program `A060781.P4512069175949259603`, by `A060781.P4512069175949259603.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060781.P13539928977840590531

`lcm(A000203(n+1), A000203(n+2))`
-/

namespace A060781.P13539928977840590531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000203 (n + 1)) (A000203 (n + 2))

end

end A060781.P13539928977840590531

namespace A060781

/-- `lcm(A000203(n+1), A000203(n+2))` -/
def P13539928977840590531.Spec : Prop :=
  ∀ n, (P13539928977840590531.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P4512069175949259603

`lcm(A000203(n+2), A000203(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060781

/-- `lcm(A000203(n+2), A000203(n+1))` -/
def P4512069175949259603.Spec : Prop :=
  ∀ n, (P4512069175949259603.a n : ℤ) = A060781 (n + 1)

theorem P4512069175949259603.correct : P4512069175949259603.Spec := by
  intro n
  simp only [A060781, Nat.add_sub_cancel]

end A060781

/-! ## A060781.P3207548521435062087

`lcm(∑{d}[n+1, #], ∑{d}[n+2, #])`
-/

namespace A060781.P3207548521435062087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ d ∈ Nat.divisors (f1 n), d) (∑ d ∈ Nat.divisors (f2 n), d)

end

end A060781.P3207548521435062087

namespace A060781

/-- `lcm(∑{d}[n+1, #], ∑{d}[n+2, #])` -/
def P3207548521435062087.Spec : Prop :=
  ∀ n, (P3207548521435062087.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P12282443123552835578

`lcm(∑{d}[2+n, #], A000203(n+1))`
-/

namespace A060781.P12282443123552835578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A000203 (n + 1))

end

end A060781.P12282443123552835578

namespace A060781

/-- `lcm(∑{d}[2+n, #], A000203(n+1))` -/
def P12282443123552835578.Spec : Prop :=
  ∀ n, (P12282443123552835578.a n : ℤ) = A060781 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12282443123552835578.correct : P12282443123552835578.Spec := by
  intro n
  simp only [A060781, Nat.add_sub_cancel, A060781.P12282443123552835578.f1, A060781.P12282443123552835578.a, A060781.P4512069175949259603.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060781

/-! ## A060781.P4623592150869118985

`lcm(Δ[A160664(n)], A000203(n+2))`
-/

namespace A060781.P4623592150869118985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A000203 (n + 2))

end

end A060781.P4623592150869118985

namespace A060781

/-- `lcm(Δ[A160664(n)], A000203(n+2))` -/
def P4623592150869118985.Spec : Prop :=
  ∀ n, (P4623592150869118985.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P12085275323733784702

`A060780(n+1)*A083538(n+1)`
-/

namespace A060781.P12085275323733784702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060780 (n + 1) * A083538 (n + 1)

end

end A060781.P12085275323733784702

namespace A060781

/-- `A060780(n+1)*A083538(n+1)` -/
def P12085275323733784702.Spec : Prop :=
  ∀ n, P12085275323733784702.a n = A060781 (n + 1)

end A060781

/-! ## A060781.P15699711534829034500

`A083539(n+1)/A060780(n+1)`
-/

namespace A060781.P15699711534829034500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083539 (n + 1) : ℚ) / (A060780 (n + 1) : ℚ)

end

end A060781.P15699711534829034500

namespace A060781

/-- `A083539(n+1)/A060780(n+1)` -/
def P15699711534829034500.Spec : Prop :=
  ∀ n, P15699711534829034500.a n = (A060781 (n + 1) : ℚ)

end A060781

/-! ## A060781.P16141363200805163234

`lcm(A088580(n+1)-1, Δ[A330725(n+1)])`
-/

namespace A060781.P16141363200805163234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330725 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A088580 (n + 1) - 1) (f1 (n + 1) - f1 n)

end

end A060781.P16141363200805163234

namespace A060781

/-- `lcm(A088580(n+1)-1, Δ[A330725(n+1)])` -/
def P16141363200805163234.Spec : Prop :=
  ∀ n, (P16141363200805163234.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P3829560460861569905

`A000203(n+1)/A060780(n+1)*A000203(n+2)`
-/

namespace A060781.P3829560460861569905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A060780 (n + 1) : ℚ) * (A000203 (n + 2) : ℚ)

end

end A060781.P3829560460861569905

namespace A060781

/-- `A000203(n+1)/A060780(n+1)*A000203(n+2)` -/
def P3829560460861569905.Spec : Prop :=
  ∀ n, P3829560460861569905.a n = (A060781 (n + 1) : ℚ)

end A060781

/-! ## A060781.P7112312484223353049

`lcm(A143348(n+1), A143348(n+2))`
-/

namespace A060781.P7112312484223353049
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A143348 (n + 1)) (A143348 (n + 2))

end

end A060781.P7112312484223353049

namespace A060781

/-- `lcm(A143348(n+1), A143348(n+2))` -/
def P7112312484223353049.Spec : Prop :=
  ∀ n, (P7112312484223353049.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P823335996248191127

`lcm(A245092(2*n+1), A245092(2*n+3))`
-/

namespace A060781.P823335996248191127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A245092 (2 * n + 1)) (A245092 (2 * n + 3))

end

end A060781.P823335996248191127

namespace A060781

/-- `lcm(A245092(2*n+1), A245092(2*n+3))` -/
def P823335996248191127.Spec : Prop :=
  ∀ n, (P823335996248191127.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P1541679328053989942

`lcm(A039653(n+1)+1, A245092(A005408(n+1)))`
-/

namespace A060781.P1541679328053989942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A039653 (n + 1) + 1) (A245092 (A005408 (n + 1)).toNat)

end

end A060781.P1541679328053989942

namespace A060781

/-- `lcm(A039653(n+1)+1, A245092(A005408(n+1)))` -/
def P1541679328053989942.Spec : Prop :=
  ∀ n, (P1541679328053989942.a n : ℤ) = A060781 (n + 1)

end A060781

/-! ## A060781.P7108231422882342024

`lcm(A245092(2*n+3), A245093(∑[n+1]))`
-/

namespace A060781.P7108231422882342024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A245092 (2 * n + 3)) (A245093 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A060781.P7108231422882342024

namespace A060781

/-- `lcm(A245092(2*n+3), A245093(∑[n+1]))` -/
def P7108231422882342024.Spec : Prop :=
  ∀ n, (P7108231422882342024.a n : ℤ) = A060781 (n + 1)

end A060781

/-!
# A060783: Number of conics which pass through 3 points and are bitangent to a general curve of order n.

The programs for A060783, the canonical program `A060783.P5662783339508338159` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060783 has offset 0).

The definition of A060783 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060783.P5662783339508338159

`ogf((4x^2+16x^3-8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060783

/-- `ogf((4x^2+16x^3-8x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5662783339508338159.Spec : Prop :=
  ∀ n, P5662783339508338159.a n = A060783 n

theorem P5662783339508338159.correct : P5662783339508338159.Spec := by
  intro n
  simp only [A060783]

end A060783

/-! ## A060783.P9308313423709782444

`(n-1)*n*(n²+3*n-6)/2`
-/

namespace A060783.P9308313423709782444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) * (n : ℤ) * ((n ^ 2 + 3 * n : ℤ) - 6) : ℚ) / 2

end

end A060783.P9308313423709782444

namespace A060783

/-- `(n-1)*n*(n²+3*n-6)/2` -/
def P9308313423709782444.Spec : Prop :=
  ∀ n, P9308313423709782444.a n = (A060783 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9308313423709782444.correct : P9308313423709782444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P9308313423709782444.a, A060783.P5662783339508338159.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060783

/-! ## A060783.P5743832700416745979

`(C(n+2, 2)-4)*n*(n-1)`
-/

namespace A060783.P5743832700416745979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 2) 2 : ℤ) - 4) * (n : ℤ) * ((n : ℤ) - 1)

end

end A060783.P5743832700416745979

namespace A060783

/-- `(C(n+2, 2)-4)*n*(n-1)` -/
def P5743832700416745979.Spec : Prop :=
  ∀ n, P5743832700416745979.a n = A060783 n

/-- Found by the tactic `generating_function`. -/
theorem P5743832700416745979.correct : P5743832700416745979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P5743832700416745979.a, A060783.P5662783339508338159.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060783

/-! ## A060783.P15765071673749223365

`4*(A176145(n+3)-n²)`
-/

namespace A060783.P15765071673749223365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A176145 (n + 3) - (n ^ 2 : ℤ))

end

end A060783.P15765071673749223365

namespace A060783

/-- `4*(A176145(n+3)-n²)` -/
def P15765071673749223365.Spec : Prop :=
  ∀ n, P15765071673749223365.a n = A060783 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15765071673749223365.correct : P15765071673749223365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P15765071673749223365.a, A060783.P5662783339508338159.a, A176145, A176145.P8711913731725986993.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 4, 16, -8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060783

/-! ## A060783.P13259551510383775196

`2*A188667(n)-(n²-n)`
-/

namespace A060783.P13259551510383775196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188667 n - ((n ^ 2 : ℤ) - (n : ℤ))

end

end A060783.P13259551510383775196

namespace A060783

/-- `2*A188667(n)-(n²-n)` -/
def P13259551510383775196.Spec : Prop :=
  ∀ n, P13259551510383775196.a n = A060783 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13259551510383775196.correct : P13259551510383775196.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P13259551510383775196.a, A060783.P5662783339508338159.a, A188667, A188667.P3598408033838678507.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 4, 16, -8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 3, 6, -3] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060783

/-! ## A060783.P12103692458862393918

`(n²-n)*(A000217(n+1)-4)`
-/

namespace A060783.P12103692458862393918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * (A000217 (n + 1) - 4)

end

end A060783.P12103692458862393918

namespace A060783

/-- `(n²-n)*(A000217(n+1)-4)` -/
def P12103692458862393918.Spec : Prop :=
  ∀ n, P12103692458862393918.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12103692458862393918.correct : P12103692458862393918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P12103692458862393918.a, A060783.P5662783339508338159.a] [A000217, A000217.P10269402890581615239.a]

end A060783

/-! ## A060783.P16329646433878352646

`(n²-n)*(A347553(n+3)-3)`
-/

namespace A060783.P16329646433878352646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * (A347553 (n + 3) - 3)

end

end A060783.P16329646433878352646

namespace A060783

/-- `(n²-n)*(A347553(n+3)-3)` -/
def P16329646433878352646.Spec : Prop :=
  ∀ n, P16329646433878352646.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16329646433878352646.correct : P16329646433878352646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P16329646433878352646.a, A060783.P5662783339508338159.a] [A347553, A347553.P13469854583376819557.a]

end A060783

/-! ## A060783.P4401537029189663990

`(Δ[A000292(n)]-4)*n*(n-1)`
-/

namespace A060783.P4401537029189663990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - 4) * (n : ℤ) * ((n : ℤ) - 1)

end

end A060783.P4401537029189663990

namespace A060783

/-- `(Δ[A000292(n)]-4)*n*(n-1)` -/
def P4401537029189663990.Spec : Prop :=
  ∀ n, P4401537029189663990.a n = A060783 n

end A060783

/-! ## A060783.P15665556248956570921

`A280058(n)+A212135(n)`
-/

namespace A060783.P15665556248956570921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280058 n + A212135 n

end

end A060783.P15665556248956570921

namespace A060783

/-- `A280058(n)+A212135(n)` -/
def P15665556248956570921.Spec : Prop :=
  ∀ n, P15665556248956570921.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15665556248956570921.correct : P15665556248956570921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P15665556248956570921.a, A060783.P5662783339508338159.a] [A212135, A212135.P13883141854860914440.a, A280058, A280058.P16968223727792884466.a]

end A060783

/-! ## A060783.P8535871412176092862

`A062392(n)-A051682(n)`
-/

namespace A060783.P8535871412176092862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062392 n - A051682 n

end

end A060783.P8535871412176092862

namespace A060783

/-- `A062392(n)-A051682(n)` -/
def P8535871412176092862.Spec : Prop :=
  ∀ n, P8535871412176092862.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8535871412176092862.correct : P8535871412176092862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P8535871412176092862.a, A060783.P5662783339508338159.a] [A051682, A051682.P17765818912879362649.a, A062392, A062392.P10738096969649155249.a]

end A060783

/-! ## A060783.P12067976000936866302

`A212134(n)-A000567(n)`
-/

namespace A060783.P12067976000936866302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212134 n - A000567 n

end

end A060783.P12067976000936866302

namespace A060783

/-- `A212134(n)-A000567(n)` -/
def P12067976000936866302.Spec : Prop :=
  ∀ n, P12067976000936866302.a n = A060783 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12067976000936866302.correct : P12067976000936866302.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P12067976000936866302.a, A060783.P5662783339508338159.a, A000567, A000567.P17850767079432249295.a, A212134, A212134.P2043333068734268830.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 4, 16, -8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060783

/-! ## A060783.P12308487922358467038

`A255499(n)-A001107(n)`
-/

namespace A060783.P12308487922358467038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255499 n - A001107 n

end

end A060783.P12308487922358467038

namespace A060783

/-- `A255499(n)-A001107(n)` -/
def P12308487922358467038.Spec : Prop :=
  ∀ n, P12308487922358467038.a n = A060783 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12308487922358467038.correct : P12308487922358467038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P12308487922358467038.a, A060783.P5662783339508338159.a, A001107, A001107.P15766833630772781234.a, A255499, A255499.P9730518709992422601.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 4, 16, -8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060783

/-! ## A060783.P1890669607905622048

`A163102(n)-A135706(n)`
-/

namespace A060783.P1890669607905622048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163102 n - A135706 n

end

end A060783.P1890669607905622048

namespace A060783

/-- `A163102(n)-A135706(n)` -/
def P1890669607905622048.Spec : Prop :=
  ∀ n, P1890669607905622048.a n = A060783 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1890669607905622048.correct : P1890669607905622048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060783, Nat.add_sub_cancel, A060783.P1890669607905622048.a, A060783.P5662783339508338159.a, A135706, A135706.P11401560679944584335.a, A163102, A163102.P18078649972256092389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 4, 16, -8] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060783

/-! ## A060783.P8829720920656488674

`A110450(n)-A226492(n)`
-/

namespace A060783.P8829720920656488674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110450 n - A226492 n

end

end A060783.P8829720920656488674

namespace A060783

/-- `A110450(n)-A226492(n)` -/
def P8829720920656488674.Spec : Prop :=
  ∀ n, P8829720920656488674.a n = A060783 n

end A060783

/-! ## A060783.P8717197848337594645

`2*A000217(n)²-A135706(n)`
-/

namespace A060783.P8717197848337594645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000217 n ^ 2 - A135706 n

end

end A060783.P8717197848337594645

namespace A060783

/-- `2*A000217(n)²-A135706(n)` -/
def P8717197848337594645.Spec : Prop :=
  ∀ n, P8717197848337594645.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8717197848337594645.correct : P8717197848337594645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P8717197848337594645.a, A060783.P5662783339508338159.a] [A000217, A000217.P10269402890581615239.a, A135706, A135706.P11401560679944584335.a]

end A060783

/-! ## A060783.P17010009704954251387

`(A000124(n+1)-5)*n*(n-1)`
-/

namespace A060783.P17010009704954251387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000124 (n + 1) - 5) * (n : ℤ) * ((n : ℤ) - 1)

end

end A060783.P17010009704954251387

namespace A060783

/-- `(A000124(n+1)-5)*n*(n-1)` -/
def P17010009704954251387.Spec : Prop :=
  ∀ n, P17010009704954251387.a n = A060783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17010009704954251387.correct : P17010009704954251387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060783] [A060783.P17010009704954251387.a, A060783.P5662783339508338159.a] [A000124, A000124.P675563980313077261.a]

end A060783

/-! ## A060783.P8105684272413889663

`A000217(n²+n)-A226492(n)`
-/

namespace A060783.P8105684272413889663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n ^ 2 + n) - A226492 n

end

end A060783.P8105684272413889663

namespace A060783

/-- `A000217(n²+n)-A226492(n)` -/
def P8105684272413889663.Spec : Prop :=
  ∀ n, P8105684272413889663.a n = A060783 n

end A060783

/-! ## A060783.P8537999710386493851

`A000384(A000217(n))-A051682(n)`
-/

namespace A060783.P8537999710386493851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (A000217 n).toNat - A051682 n

end

end A060783.P8537999710386493851

namespace A060783

/-- `A000384(A000217(n))-A051682(n)` -/
def P8537999710386493851.Spec : Prop :=
  ∀ n, P8537999710386493851.a n = A060783 n

end A060783

/-! ## A060783.P8451516998941365052

`A354902(A000217(n))-A354902(n)`
-/

namespace A060783.P8451516998941365052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354902 (A000217 n).toNat - A354902 n

end

end A060783.P8451516998941365052

namespace A060783

/-- `A354902(A000217(n))-A354902(n)` -/
def P8451516998941365052.Spec : Prop :=
  ∀ n, P8451516998941365052.a n = A060783 n

end A060783

/-! ## A060783.P8952289572716631426

`A325689(n²+n)-A325689(2*n)`
-/

namespace A060783.P8952289572716631426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325689 (n ^ 2 + n) - A325689 (2 * n)

end

end A060783.P8952289572716631426

namespace A060783

/-- `A325689(n²+n)-A325689(2*n)` -/
def P8952289572716631426.Spec : Prop :=
  ∀ n, P8952289572716631426.a n = A060783 n

end A060783

/-!
# A060784: Number of double tangents of order n.

The programs for A060784, the canonical program `A060784.P14424309863783816576` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060784 has offset 0).

The definition of A060784 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060784.P746627931396212435

`ogf((4x-20x^2+40x^3-12x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A060784.P746627931396212435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -20, 40, -12] [1, -5, 10, -10, 5, -1] n

end

end A060784.P746627931396212435

namespace A060784

/-- `ogf((4x-20x^2+40x^3-12x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P746627931396212435.Spec : Prop :=
  ∀ n, P746627931396212435.a n = A060784 n

/-- Found by the tactic `generating_function`. -/
theorem P746627931396212435.correct : P746627931396212435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060784, Nat.add_sub_cancel, A060784.P746627931396212435.a, A060784.P14424309863783816576.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060784

/-! ## A060784.P5958250682225310515

`n*(n-2)*(n-3)*(n+3)/2`
-/

namespace A060784.P5958250682225310515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (n + 3 : ℤ) : ℚ) / 2

end

end A060784.P5958250682225310515

namespace A060784

/-- `n*(n-2)*(n-3)*(n+3)/2` -/
def P5958250682225310515.Spec : Prop :=
  ∀ n, P5958250682225310515.a n = (A060784 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5958250682225310515.correct : P5958250682225310515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A060784, Nat.add_sub_cancel, A060784.P5958250682225310515.a, A060784.P14424309863783816576.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A060784, Nat.add_sub_cancel, A060784.P5958250682225310515.a, A060784.P14424309863783816576.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060784

/-! ## A060784.P14424309863783816576

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=0, a(3)=0, a(4)=28`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060784

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P14424309863783816576.Spec : Prop :=
  ∀ n, P14424309863783816576.a n = A060784 n

theorem P14424309863783816576.correct : P14424309863783816576.Spec := by
  intro n
  simp only [A060784]

end A060784

/-! ## A060784.P11649222263825081046

`n*(C(n+1, 2)-3)*(n-3)`
-/

namespace A060784.P11649222263825081046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (((Nat.choose (n + 1) 2 : ℤ) - 3) * ((n : ℤ) - 3))

end

end A060784.P11649222263825081046

namespace A060784

/-- `n*(C(n+1, 2)-3)*(n-3)` -/
def P11649222263825081046.Spec : Prop :=
  ∀ n, P11649222263825081046.a n = A060784 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11649222263825081046.correct : P11649222263825081046.Spec := by
  sequence_tactic Tactics.keepers_merged [A060784] [A060784.P11649222263825081046.a, A060784.P14424309863783816576.a] []

end A060784

/-! ## A060784.P5534703304706932745

`n*(A000217(n)-3)*(n-3)`
-/

namespace A060784.P5534703304706932745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((A000217 n - 3) * ((n : ℤ) - 3))

end

end A060784.P5534703304706932745

namespace A060784

/-- `n*(A000217(n)-3)*(n-3)` -/
def P5534703304706932745.Spec : Prop :=
  ∀ n, P5534703304706932745.a n = A060784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5534703304706932745.correct : P5534703304706932745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060784] [A060784.P5534703304706932745.a, A060784.P14424309863783816576.a] [A000217, A000217.P10269402890581615239.a]

end A060784

/-! ## A060784.P14335279842101952771

`A060783(n)-2*A121670(n)`
-/

namespace A060784.P14335279842101952771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060783 n - 2 * A121670 n

end

end A060784.P14335279842101952771

namespace A060784

/-- `A060783(n)-2*A121670(n)` -/
def P14335279842101952771.Spec : Prop :=
  ∀ n, P14335279842101952771.a n = A060784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14335279842101952771.correct : P14335279842101952771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060784] [A060784.P14335279842101952771.a, A060784.P14424309863783816576.a] [A060783, A060783.P5662783339508338159.a, A121670, A121670.P867872710961214995.a]

end A060784

/-! ## A060784.P4163688105873676558

`A117665(n)-2*A326725(n)`
-/

namespace A060784.P4163688105873676558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117665 n - 2 * A326725 n

end

end A060784.P4163688105873676558

namespace A060784

/-- `A117665(n)-2*A326725(n)` -/
def P4163688105873676558.Spec : Prop :=
  ∀ n, P4163688105873676558.a n = A060784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4163688105873676558.correct : P4163688105873676558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060784] [A060784.P4163688105873676558.a, A060784.P14424309863783816576.a] [A117665, A117665.P7222544039251111304.a, A326725, A326725.P17940242180544248545.a]

end A060784

/-! ## A060784.P11693033499887091988

`A028552(A028552(n))-A028552(n)*A056115(n)`
-/

namespace A060784.P11693033499887091988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028552 (A028552 n).toNat - A028552 n * A056115 n

end

end A060784.P11693033499887091988

namespace A060784

/-- `A028552(A028552(n))-A028552(n)*A056115(n)` -/
def P11693033499887091988.Spec : Prop :=
  ∀ n, P11693033499887091988.a n = A060784 n

end A060784

/-!
# A060785: a(n) = 3*(n - 2)*(5*n -11).

The programs for A060785, the canonical program `A060785.P12662276870661916787` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060785 has offset 2).

The definition of A060785 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n*(5*(n+2)-11)` (program `A060785.P12662276870661916787`, by `A060785.P12662276870661916787.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060785.P6064842575694756614

`ogf((12x+18x^2)/(1-3x+3x^2-x^3))`
-/

namespace A060785.P6064842575694756614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 18] [1, -3, 3, -1] n

end

end A060785.P6064842575694756614

namespace A060785

/-- `ogf((12x+18x^2)/(1-3x+3x^2-x^3))` -/
def P6064842575694756614.Spec : Prop :=
  ∀ n, P6064842575694756614.a n = A060785 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P6064842575694756614.correct : P6064842575694756614.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060785, Nat.add_sub_cancel, A060785.P6064842575694756614.a, A060785.P12662276870661916787.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060785

/-! ## A060785.P12662276870661916787

`3*n*(5*(n+2)-11)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060785

/-- `3*n*(5*(n+2)-11)` -/
def P12662276870661916787.Spec : Prop :=
  ∀ n, P12662276870661916787.a n = A060785 (n + 2)

theorem P12662276870661916787.correct : P12662276870661916787.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel]

end A060785

/-! ## A060785.P10405773587276345506

`6*C(5*n, 2)/5`
-/

namespace A060785.P10405773587276345506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 * ((Nat.choose (5 * n) 2 : ℚ) / 5)

end

end A060785.P10405773587276345506

namespace A060785

/-- `6*C(5*n, 2)/5` -/
def P10405773587276345506.Spec : Prop :=
  ∀ n, P10405773587276345506.a n = (A060785 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10405773587276345506.correct : P10405773587276345506.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P10405773587276345506.a, A060785.P12662276870661916787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P14125266834337134306

`∑[30+a(n-1)]` with `a(0)=0, a(1)=12`
-/

namespace A060785.P14125266834337134306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  30 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060785.P14125266834337134306

namespace A060785

/-- `∑[30+a(n-1)]` -/
def P14125266834337134306.Spec : Prop :=
  ∀ n, (P14125266834337134306.a n : ℤ) = A060785 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P14125266834337134306.correct : P14125266834337134306.Spec := by
  sequence_tactic Tactics.keepers_merged [A060785] [A060785.P14125266834337134306.f1, A060785.P14125266834337134306.a, A060785.P12662276870661916787.a] []

end A060785

/-! ## A060785.P13444053973734870777

`3*lcm(5*n-1, n)`
-/

namespace A060785.P13444053973734870777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Int.lcm ((5 * n : ℤ) - 1) (n : ℤ)

end

end A060785.P13444053973734870777

namespace A060785

/-- `3*lcm(5*n-1, n)` -/
def P13444053973734870777.Spec : Prop :=
  ∀ n, (P13444053973734870777.a n : ℤ) = A060785 (n + 2)

end A060785

/-! ## A060785.P16619351248108027043

`6*(C(n, 2)+2*n²)`
-/

namespace A060785.P16619351248108027043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (Nat.choose n 2 + 2 * n ^ 2)

end

end A060785.P16619351248108027043

namespace A060785

/-- `6*(C(n, 2)+2*n²)` -/
def P16619351248108027043.Spec : Prop :=
  ∀ n, (P16619351248108027043.a n : ℤ) = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P16619351248108027043.correct : P16619351248108027043.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P16619351248108027043.a, A060785.P12662276870661916787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P1415531141560437067

`C(6*n, 2)-3*n²`
-/

namespace A060785.P1415531141560437067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (6 * n) 2 : ℤ) - (3 * n ^ 2 : ℤ)

end

end A060785.P1415531141560437067

namespace A060785

/-- `C(6*n, 2)-3*n²` -/
def P1415531141560437067.Spec : Prop :=
  ∀ n, P1415531141560437067.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1415531141560437067.correct : P1415531141560437067.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P1415531141560437067.a, A060785.P12662276870661916787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P11263742289054742729

`15*and(n², -1)-3*n`
-/

namespace A060785.P11263742289054742729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * Int.land (n ^ 2 : ℤ) (-1) - (3 * n : ℤ)

end

end A060785.P11263742289054742729

namespace A060785

/-- `15*and(n², -1)-3*n` -/
def P11263742289054742729.Spec : Prop :=
  ∀ n, P11263742289054742729.a n = A060785 (n + 2)

end A060785

/-! ## A060785.P6221930417777120990

`and(3*n*(5*n-1), -2)`
-/

namespace A060785.P6221930417777120990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((3 * n : ℤ) * ((5 * n : ℤ) - 1)) (-2)

end

end A060785.P6221930417777120990

namespace A060785

/-- `and(3*n*(5*n-1), -2)` -/
def P6221930417777120990.Spec : Prop :=
  ∀ n, P6221930417777120990.a n = A060785 (n + 2)

end A060785

/-! ## A060785.P5526722519762684096

`A185019(n)+n²`
-/

namespace A060785.P5526722519762684096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185019 n + (n ^ 2 : ℤ)

end

end A060785.P5526722519762684096

namespace A060785

/-- `A185019(n)+n²` -/
def P5526722519762684096.Spec : Prop :=
  ∀ n, P5526722519762684096.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P5526722519762684096.correct : P5526722519762684096.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P5526722519762684096.a, A060785.P12662276870661916787.a, A185019, A185019.P9430512347604204283.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P4579825863321586643

`A153780(n)+2*n`
-/

namespace A060785.P4579825863321586643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153780 n + (2 * n : ℤ)

end

end A060785.P4579825863321586643

namespace A060785

/-- `A153780(n)+2*n` -/
def P4579825863321586643.Spec : Prop :=
  ∀ n, P4579825863321586643.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4579825863321586643.correct : P4579825863321586643.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P4579825863321586643.a, A060785.P12662276870661916787.a, A153780, A153780.P13444899708151239759.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P14053428793249733164

`A064761(n)-3*n`
-/

namespace A060785.P14053428793249733164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064761 n - (3 * n : ℤ)

end

end A060785.P14053428793249733164

namespace A060785

/-- `A064761(n)-3*n` -/
def P14053428793249733164.Spec : Prop :=
  ∀ n, P14053428793249733164.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P14053428793249733164.correct : P14053428793249733164.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P14053428793249733164.a, A060785.P12662276870661916787.a, A064761, A064761.P5984238371699821623.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P6852333003091359912

`A153786(n)+6*n`
-/

namespace A060785.P6852333003091359912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153786 n + (6 * n : ℤ)

end

end A060785.P6852333003091359912

namespace A060785

/-- `A153786(n)+6*n` -/
def P6852333003091359912.Spec : Prop :=
  ∀ n, P6852333003091359912.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P6852333003091359912.correct : P6852333003091359912.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P6852333003091359912.a, A060785.P12662276870661916787.a, A153786, A153786.P15842201399555844801.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P11657987482311658651

`A195023(n)+∑[2*n]`
-/

namespace A060785.P11657987482311658651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195023 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A060785.P11657987482311658651

namespace A060785

/-- `A195023(n)+∑[2*n]` -/
def P11657987482311658651.Spec : Prop :=
  ∀ n, P11657987482311658651.a n = A060785 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11657987482311658651.correct : P11657987482311658651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060785] [A060785.P11657987482311658651.f1, A060785.P11657987482311658651.a, A060785.P12662276870661916787.a] [A195023, A195023.P13395883807883486776.a]

end A060785

/-! ## A060785.P14925863739174285070

`A051873(n)+∑[11*n]`
-/

namespace A060785.P14925863739174285070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051873 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A060785.P14925863739174285070

namespace A060785

/-- `A051873(n)+∑[11*n]` -/
def P14925863739174285070.Spec : Prop :=
  ∀ n, P14925863739174285070.a n = A060785 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14925863739174285070.correct : P14925863739174285070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060785] [A060785.P14925863739174285070.f1, A060785.P14925863739174285070.a, A060785.P12662276870661916787.a] [A051873, A051873.P12199030438265474004.a]

end A060785

/-! ## A060785.P6532487092373869333

`A104188(n)+n-n²`
-/

namespace A060785.P6532487092373869333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104188 n + ((n : ℤ) - (n ^ 2 : ℤ))

end

end A060785.P6532487092373869333

namespace A060785

/-- `A104188(n)+n-n²` -/
def P6532487092373869333.Spec : Prop :=
  ∀ n, P6532487092373869333.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P6532487092373869333.correct : P6532487092373869333.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P6532487092373869333.a, A060785.P12662276870661916787.a, A104188, A104188.P226395597657789732.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P8402141004177157967

`A316466(n)+n*(n+3)`
-/

namespace A060785.P8402141004177157967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316466 n + (n * (n + 3) : ℤ)

end

end A060785.P8402141004177157967

namespace A060785

/-- `A316466(n)+n*(n+3)` -/
def P8402141004177157967.Spec : Prop :=
  ∀ n, P8402141004177157967.a n = A060785 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8402141004177157967.correct : P8402141004177157967.Spec := by
  intro n
  simp only [A060785, Nat.add_sub_cancel, A060785.P8402141004177157967.a, A060785.P12662276870661916787.a, A316466, A316466.P14248741323085177896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060785

/-! ## A060785.P3818144548339909542

`A143860(n+1)-(n+1)²`
-/

namespace A060785.P3818144548339909542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143860 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A060785.P3818144548339909542

namespace A060785

/-- `A143860(n+1)-(n+1)²` -/
def P3818144548339909542.Spec : Prop :=
  ∀ n, P3818144548339909542.a n = A060785 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3818144548339909542.correct : P3818144548339909542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060785] [A060785.P3818144548339909542.a, A060785.P12662276870661916787.a] [A143860, A143860.P10646978622553382407.a]

end A060785

/-! ## A060785.P6264353966734135548

`A143861(n+1)-(n²+1)`
-/

namespace A060785.P6264353966734135548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143861 (n + 1) - (n ^ 2 + 1 : ℤ)

end

end A060785.P6264353966734135548

namespace A060785

/-- `A143861(n+1)-(n²+1)` -/
def P6264353966734135548.Spec : Prop :=
  ∀ n, P6264353966734135548.a n = A060785 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6264353966734135548.correct : P6264353966734135548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060785] [A060785.P6264353966734135548.a, A060785.P12662276870661916787.a] [A143861, A143861.P3188683080349466410.a]

end A060785

/-! ## A060785.P12251245053321033167

`A143856(n+1)-(1-n)²`
-/

namespace A060785.P12251245053321033167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143856 (n + 1) - (1 - (n : ℤ)) ^ 2

end

end A060785.P12251245053321033167

namespace A060785

/-- `A143856(n+1)-(1-n)²` -/
def P12251245053321033167.Spec : Prop :=
  ∀ n, P12251245053321033167.a n = A060785 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12251245053321033167.correct : P12251245053321033167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060785] [A060785.P12251245053321033167.a, A060785.P12662276870661916787.a] [A143856, A143856.P2675302589117971578.a]

end A060785

/-!
# A060786: a(n) = 9*(n-2)*(5*n-13)*(5*n^2 - 19*n + 16)/2.

The programs for A060786, the canonical program `A060786.P615738276904748471` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060786 has offset 2).

The definition of A060786 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A060786.anchor (n : ℕ) : (A060786 (n + 2) : ℚ) = ((9 * n : ℤ) * ((5 * (n + 2) : ℤ) - 13) * ((5 * (n + 2) ^ 2 : ℤ) - (19 * (n + 2) : ℤ) + 16) : ℚ) / 2` in `Proof.A060.A060786`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060786.P1364785860409480365

`9*n*(5*(n+2)-13)*((n+2)*(5*(n+2)-19)+16)/2`
-/

namespace A060786.P1364785860409480365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 * n : ℤ) * ((5 * (n + 2) : ℤ) - 13) * ((n + 2 : ℤ) * ((5 * (n + 2) : ℤ) - 19) + 16) : ℚ) / 2

end

end A060786.P1364785860409480365

namespace A060786

/-- `9*n*(5*(n+2)-13)*((n+2)*(5*(n+2)-19)+16)/2` -/
def P1364785860409480365.Spec : Prop :=
  ∀ n, P1364785860409480365.a n = (A060786 (n + 2) : ℚ)

end A060786

/-! ## A060786.P615738276904748471

`9*n*(5*(n+2)-13)*(5*(n+2)²-19*(n+2)+16)/2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060786

/-- `9*n*(5*(n+2)-13)*(5*(n+2)²-19*(n+2)+16)/2` -/
def P615738276904748471.Spec : Prop :=
  ∀ n, P615738276904748471.a n = (A060786 (n + 2) : ℚ)

end A060786

/-!
# A060787: a(n) = 18*(n - 2)*(2*n - 5).

The programs for A060787, the canonical program `A060787.P14382161394144982412` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060787 has offset 2).

The definition of A060787 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `18*n*(2*(n+2)-5)` (program `A060787.P14382161394144982412`, by `A060787.P14382161394144982412.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060787.P6936482401823407197

`ogf((18x+54x^2)/(1-3x+3x^2-x^3))`
-/

namespace A060787.P6936482401823407197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 18, 54] [1, -3, 3, -1] n

end

end A060787.P6936482401823407197

namespace A060787

/-- `ogf((18x+54x^2)/(1-3x+3x^2-x^3))` -/
def P6936482401823407197.Spec : Prop :=
  ∀ n, P6936482401823407197.a n = A060787 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P6936482401823407197.correct : P6936482401823407197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060787, Nat.add_sub_cancel, A060787.P6936482401823407197.a, A060787.P14382161394144982412.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060787

/-! ## A060787.P14382161394144982412

`18*n*(2*(n+2)-5)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060787

/-- `18*n*(2*(n+2)-5)` -/
def P14382161394144982412.Spec : Prop :=
  ∀ n, P14382161394144982412.a n = A060787 (n + 2)

theorem P14382161394144982412.correct : P14382161394144982412.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel]

end A060787

/-! ## A060787.P15947953620293534118

`18*C(2*n, 2)`
-/

namespace A060787.P15947953620293534118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * Nat.choose (2 * n) 2

end

end A060787.P15947953620293534118

namespace A060787

/-- `18*C(2*n, 2)` -/
def P15947953620293534118.Spec : Prop :=
  ∀ n, (P15947953620293534118.a n : ℤ) = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15947953620293534118.correct : P15947953620293534118.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P15947953620293534118.a, A060787.P14382161394144982412.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P8644435185314161885

`9*record[lcm(2, n)]*n`
-/

namespace A060787.P8644435185314161885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * n

end

end A060787.P8644435185314161885

namespace A060787

/-- `9*record[lcm(2, n)]*n` -/
def P8644435185314161885.Spec : Prop :=
  ∀ n, (P8644435185314161885.a n : ℤ) = A060787 (n + 2)

end A060787

/-! ## A060787.P265067068003580627

`∑[a(n-1)+72]` with `a(0)=0, a(1)=18`
-/

namespace A060787.P265067068003580627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 18] fun n f1 =>
  f1 (n - 1) + 72

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060787.P265067068003580627

namespace A060787

/-- `∑[a(n-1)+72]` -/
def P265067068003580627.Spec : Prop :=
  ∀ n, (P265067068003580627.a n : ℤ) = A060787 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P265067068003580627.correct : P265067068003580627.Spec := by
  sequence_tactic Tactics.keepers_merged [A060787] [A060787.P265067068003580627.f1, A060787.P265067068003580627.a, A060787.P14382161394144982412.a] []

end A060787

/-! ## A060787.P17842466764159151973

`18*n*row(2*n²)`
-/

namespace A060787.P17842466764159151973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * (n * SequenceMachineLib.triRow (2 * n ^ 2))

end

end A060787.P17842466764159151973

namespace A060787

/-- `18*n*row(2*n²)` -/
def P17842466764159151973.Spec : Prop :=
  ∀ n, (P17842466764159151973.a n : ℤ) = A060787 (n + 2)

end A060787

/-! ## A060787.P13214305130529897381

`record[(18*n)^(n%2)]*n`
-/

namespace A060787.P13214305130529897381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (18 * n) ^ (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * n

end

end A060787.P13214305130529897381

namespace A060787

/-- `record[(18*n)^(n%2)]*n` -/
def P13214305130529897381.Spec : Prop :=
  ∀ n, (P13214305130529897381.a n : ℤ) = A060787 (n + 2)

end A060787

/-! ## A060787.P13055153873295493108

`3*A143698(n)/2`
-/

namespace A060787.P13055153873295493108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A143698 n : ℚ) / 2

end

end A060787.P13055153873295493108

namespace A060787

/-- `3*A143698(n)/2` -/
def P13055153873295493108.Spec : Prop :=
  ∀ n, P13055153873295493108.a n = (A060787 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13055153873295493108.correct : P13055153873295493108.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P13055153873295493108.a, A060787.P14382161394144982412.a, A143698, A143698.P346745898935711225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P3980890562715025716

`4*A152994(n)/2`
-/

namespace A060787.P3980890562715025716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A152994 n : ℚ) / 2

end

end A060787.P3980890562715025716

namespace A060787

/-- `4*A152994(n)/2` -/
def P3980890562715025716.Spec : Prop :=
  ∀ n, P3980890562715025716.a n = (A060787 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3980890562715025716.correct : P3980890562715025716.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P3980890562715025716.a, A060787.P14382161394144982412.a, A152994, A152994.P7052798607735396897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P14897698821848168240

`9*A085250(n)/2`
-/

namespace A060787.P14897698821848168240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * A085250 n : ℚ) / 2

end

end A060787.P14897698821848168240

namespace A060787

/-- `9*A085250(n)/2` -/
def P14897698821848168240.Spec : Prop :=
  ∀ n, P14897698821848168240.a n = (A060787 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14897698821848168240.correct : P14897698821848168240.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P14897698821848168240.a, A060787.P14382161394144982412.a, A085250, A085250.P6274301986790995116.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P8764155098622251223

`A064201(n)+(3*n)²`
-/

namespace A060787.P8764155098622251223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064201 n + ((3 * n) ^ 2 : ℤ)

end

end A060787.P8764155098622251223

namespace A060787

/-- `A064201(n)+(3*n)²` -/
def P8764155098622251223.Spec : Prop :=
  ∀ n, P8764155098622251223.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8764155098622251223.correct : P8764155098622251223.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P8764155098622251223.a, A060787.P14382161394144982412.a, A064201, A064201.P17766213775117600719.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P16288011974911848816

`A153808(n)+A126964(n)`
-/

namespace A060787.P16288011974911848816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153808 n + A126964 n

end

end A060787.P16288011974911848816

namespace A060787

/-- `A153808(n)+A126964(n)` -/
def P16288011974911848816.Spec : Prop :=
  ∀ n, P16288011974911848816.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P16288011974911848816.correct : P16288011974911848816.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P16288011974911848816.a, A060787.P14382161394144982412.a, A126964, A126964.P15256011894595819792.a, A153808, A153808.P12582623721954130915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P13549557845278240503

`A152746(n)+A143698(n)`
-/

namespace A060787.P13549557845278240503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152746 n + A143698 n

end

end A060787.P13549557845278240503

namespace A060787

/-- `A152746(n)+A143698(n)` -/
def P13549557845278240503.Spec : Prop :=
  ∀ n, P13549557845278240503.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P13549557845278240503.correct : P13549557845278240503.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P13549557845278240503.a, A060787.P14382161394144982412.a, A143698, A143698.P346745898935711225.a, A152746, A152746.P17154373183025308854.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P5180242937928351939

`A152750(n)+A144560(n)`
-/

namespace A060787.P5180242937928351939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152750 n + A144560 n

end

end A060787.P5180242937928351939

namespace A060787

/-- `A152750(n)+A144560(n)` -/
def P5180242937928351939.Spec : Prop :=
  ∀ n, P5180242937928351939.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P5180242937928351939.correct : P5180242937928351939.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P5180242937928351939.a, A060787.P14382161394144982412.a, A144560, A144560.P17731211630582671558.a, A152750, A152750.P9324821272604293728.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P291894078766889465

`A152994(n)+A152994(n)`
-/

namespace A060787.P291894078766889465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152994 n + A152994 n

end

end A060787.P291894078766889465

namespace A060787

/-- `A152994(n)+A152994(n)` -/
def P291894078766889465.Spec : Prop :=
  ∀ n, P291894078766889465.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P291894078766889465.correct : P291894078766889465.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P291894078766889465.a, A060787.P14382161394144982412.a, A152994, A152994.P7052798607735396897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P8757172317224389022

`A153796(n)+A153792(n)`
-/

namespace A060787.P8757172317224389022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153796 n + A153792 n

end

end A060787.P8757172317224389022

namespace A060787

/-- `A153796(n)+A153792(n)` -/
def P8757172317224389022.Spec : Prop :=
  ∀ n, P8757172317224389022.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8757172317224389022.correct : P8757172317224389022.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P8757172317224389022.a, A060787.P14382161394144982412.a, A153792, A153792.P13758873412561183293.a, A153796, A153796.P2544292493987041900.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P15945251103282818610

`A194713(n)+A152745(n)`
-/

namespace A060787.P15945251103282818610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194713 n + A152745 n

end

end A060787.P15945251103282818610

namespace A060787

/-- `A194713(n)+A152745(n)` -/
def P15945251103282818610.Spec : Prop :=
  ∀ n, P15945251103282818610.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15945251103282818610.correct : P15945251103282818610.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P15945251103282818610.a, A060787.P14382161394144982412.a, A152745, A152745.P16319448158655216416.a, A194713, A194713.P3858004928101857164.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P12152590475641796416

`A195320(n)+A154617(n)`
-/

namespace A060787.P12152590475641796416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195320 n + A154617 n

end

end A060787.P12152590475641796416

namespace A060787

/-- `A195320(n)+A154617(n)` -/
def P12152590475641796416.Spec : Prop :=
  ∀ n, P12152590475641796416.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P12152590475641796416.correct : P12152590475641796416.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P12152590475641796416.a, A060787.P14382161394144982412.a, A154617, A154617.P15010392269036294234.a, A195320, A195320.P13388806394777680698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P4749927713661209205

`A270704(n)+A153794(n)`
-/

namespace A060787.P4749927713661209205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270704 n + A153794 n

end

end A060787.P4749927713661209205

namespace A060787

/-- `A270704(n)+A153794(n)` -/
def P4749927713661209205.Spec : Prop :=
  ∀ n, P4749927713661209205.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4749927713661209205.correct : P4749927713661209205.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P4749927713661209205.a, A060787.P14382161394144982412.a, A153794, A153794.P7722697537094786455.a, A270704, A270704.P3134271867177922031.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-! ## A060787.P9761339163432327806

`A261191(n)+A244630(n)`
-/

namespace A060787.P9761339163432327806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261191 n + A244630 n

end

end A060787.P9761339163432327806

namespace A060787

/-- `A261191(n)+A244630(n)` -/
def P9761339163432327806.Spec : Prop :=
  ∀ n, P9761339163432327806.a n = A060787 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9761339163432327806.correct : P9761339163432327806.Spec := by
  intro n
  simp only [A060787, Nat.add_sub_cancel, A060787.P9761339163432327806.a, A060787.P14382161394144982412.a, A244630, A244630.P17246717711598176874.a, A261191, A261191.P14259318423697160448.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060787

/-!
# A060788: a(n) = 9*(n-2)^2 * (n^2 - 2*n - 1).

The programs for A060788, the canonical program `A060788.P5537225179133584710` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060788 has offset 2).

The definition of A060788 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*n²*((n+2)²-2*(n+2)-1)` (program `A060788.P5537225179133584710`, by `A060788.P5537225179133584710.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060788.P4009765406577857529

`ogf((18x+162x^2+54x^3-18x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A060788.P4009765406577857529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 18, 162, 54, -18] [1, -5, 10, -10, 5, -1] n

end

end A060788.P4009765406577857529

namespace A060788

/-- `ogf((18x+162x^2+54x^3-18x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4009765406577857529.Spec : Prop :=
  ∀ n, P4009765406577857529.a n = A060788 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P4009765406577857529.correct : P4009765406577857529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060788, Nat.add_sub_cancel, A060788.P4009765406577857529.a, A060788.P5537225179133584710.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060788

/-! ## A060788.P5537225179133584710

`9*n²*((n+2)²-2*(n+2)-1)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060788

/-- `9*n²*((n+2)²-2*(n+2)-1)` -/
def P5537225179133584710.Spec : Prop :=
  ∀ n, P5537225179133584710.a n = A060788 (n + 2)

theorem P5537225179133584710.correct : P5537225179133584710.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel]

end A060788

/-! ## A060788.P1061862948721414164

`6*A064199(n+2)/3`
-/

namespace A060788.P1061862948721414164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * A064199 (n + 2) : ℚ) / 3

end

end A060788.P1061862948721414164

namespace A060788

/-- `6*A064199(n+2)/3` -/
def P1061862948721414164.Spec : Prop :=
  ∀ n, P1061862948721414164.a n = (A060788 (n + 2) : ℚ)

end A060788

/-! ## A060788.P4804190334675869715

`lcm((3*n)², A008865(n+1))`
-/

namespace A060788.P4804190334675869715
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((3 * n) ^ 2 : ℤ) (A008865 (n + 1))

end

end A060788.P4804190334675869715

namespace A060788

/-- `lcm((3*n)², A008865(n+1))` -/
def P4804190334675869715.Spec : Prop :=
  ∀ n, (P4804190334675869715.a n : ℤ) = A060788 (n + 2)

end A060788

/-! ## A060788.P17972259033859455282

`(3*(n²+n))²-A195321(n)`
-/

namespace A060788.P17972259033859455282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * (n ^ 2 + n)) ^ 2 : ℤ) - A195321 n

end

end A060788.P17972259033859455282

namespace A060788

/-- `(3*(n²+n))²-A195321(n)` -/
def P17972259033859455282.Spec : Prop :=
  ∀ n, P17972259033859455282.a n = A060788 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17972259033859455282.correct : P17972259033859455282.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel, A060788.P17972259033859455282.a, A060788.P5537225179133584710.a, A195321, A195321.P9690014683711486293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060788

/-! ## A060788.P7937614613617296295

`A003215(n)²-A381424(n)`
-/

namespace A060788.P7937614613617296295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n ^ 2 - A381424 n

end

end A060788.P7937614613617296295

namespace A060788

/-- `A003215(n)²-A381424(n)` -/
def P7937614613617296295.Spec : Prop :=
  ∀ n, P7937614613617296295.a n = A060788 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P7937614613617296295.correct : P7937614613617296295.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel, A060788.P7937614613617296295.a, A060788.P5537225179133584710.a, A003215, A003215.P5851317289441473820.a, A381424, A381424.P8520062412915218701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060788

/-! ## A060788.P10010935141846428544

`lcm(A008865(n+1), A016766(n))`
-/

namespace A060788.P10010935141846428544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008865 (n + 1)) (A016766 n)

end

end A060788.P10010935141846428544

namespace A060788

/-- `lcm(A008865(n+1), A016766(n))` -/
def P10010935141846428544.Spec : Prop :=
  ∀ n, (P10010935141846428544.a n : ℤ) = A060788 (n + 2)

end A060788

/-! ## A060788.P1829550898003562624

`A028896(n)²-2*A016766(n)`
-/

namespace A060788.P1829550898003562624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028896 n ^ 2 - 2 * A016766 n

end

end A060788.P1829550898003562624

namespace A060788

/-- `A028896(n)²-2*A016766(n)` -/
def P1829550898003562624.Spec : Prop :=
  ∀ n, P1829550898003562624.a n = A060788 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1829550898003562624.correct : P1829550898003562624.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel, A060788.P1829550898003562624.a, A060788.P5537225179133584710.a, A016766, A016766.P3834823630241441293.a, A028896, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060788

/-! ## A060788.P16163068632887769877

`A033428(n)²+n*A152994(n)`
-/

namespace A060788.P16163068632887769877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 n ^ 2 + (n : ℤ) * A152994 n

end

end A060788.P16163068632887769877

namespace A060788

/-- `A033428(n)²+n*A152994(n)` -/
def P16163068632887769877.Spec : Prop :=
  ∀ n, P16163068632887769877.a n = A060788 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P16163068632887769877.correct : P16163068632887769877.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel, A060788.P16163068632887769877.a, A060788.P5537225179133584710.a, A033428, A033428.P10473664201403486648.a, A152994, A152994.P7052798607735396897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060788

/-! ## A060788.P4721403913029975214

`A005563(n)*A016766(n)-A016766(n)`
-/

namespace A060788.P4721403913029975214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n * A016766 n - A016766 n

end

end A060788.P4721403913029975214

namespace A060788

/-- `A005563(n)*A016766(n)-A016766(n)` -/
def P4721403913029975214.Spec : Prop :=
  ∀ n, P4721403913029975214.a n = A060788 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4721403913029975214.correct : P4721403913029975214.Spec := by
  intro n
  simp only [A060788, Nat.add_sub_cancel, A060788.P4721403913029975214.a, A060788.P5537225179133584710.a, A005563, A005563.P13300161655551567421.a, A016766, A016766.P3834823630241441293.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060788

/-! ## A060788.P6802280757980309592

`3*n²*A276382(2*n+1)-12*n²`
-/

namespace A060788.P6802280757980309592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n ^ 2 : ℤ) * A276382 (2 * n + 1) - (12 * n ^ 2 : ℤ)

end

end A060788.P6802280757980309592

namespace A060788

/-- `3*n²*A276382(2*n+1)-12*n²` -/
def P6802280757980309592.Spec : Prop :=
  ∀ n, P6802280757980309592.a n = A060788 (n + 2)

end A060788

/-!
# A060789: a(n) = n / (gcd(n,2) * gcd(n,3)).

The programs for A060789, the canonical program `A060789.P410142944814785101` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060789 has offset 1).

The definition of A060789 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060789.P410142944814785101

`lcm(n+1, 6)/6`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060789

/-- `lcm(n+1, 6)/6` -/
def P410142944814785101.Spec : Prop :=
  ∀ n, P410142944814785101.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P4294382528126503516

`(n+1)/gcd(n+1, 6)`
-/

namespace A060789.P4294382528126503516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 6 : ℚ)

end

end A060789.P4294382528126503516

namespace A060789

/-- `(n+1)/gcd(n+1, 6)` -/
def P4294382528126503516.Spec : Prop :=
  ∀ n, P4294382528126503516.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P2954087531223482648

`(n+1)/(gcd(n+1, 2)*gcd(n+1, 3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060789.P2954087531223482648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 2 * Nat.gcd (n + 1) 3 : ℚ)

end

end A060789.P2954087531223482648

namespace A060789

/-- `(n+1)/(gcd(n+1, 2)*gcd(n+1, 3))` -/
def P2954087531223482648.Spec : Prop :=
  ∀ n, P2954087531223482648.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P5588679642985946568

`ogf((1+x+x^2+2x^3+5x^4+x^5+5x^6+2x^7+x^8+x^9+x^10)/(1-2x^6+x^12))`
-/

namespace A060789.P5588679642985946568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 2, 5, 1, 5, 2, 1, 1, 1] [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1] n

end

end A060789.P5588679642985946568

namespace A060789

/-- `ogf((1+x+x^2+2x^3+5x^4+x^5+5x^6+2x^7+x^8+x^9+x^10)/(1-2x^6+x^12))` -/
def P5588679642985946568.Spec : Prop :=
  ∀ n, P5588679642985946568.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P14897825900074124274

`A109047(n+1)/6`
-/

namespace A060789.P14897825900074124274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109047 (n + 1) : ℚ) / 6

end

end A060789.P14897825900074124274

namespace A060789

/-- `A109047(n+1)/6` -/
def P14897825900074124274.Spec : Prop :=
  ∀ n, P14897825900074124274.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P17215279083088218626

`gcd(n+1, ∑[n²])`
-/

namespace A060789.P17215279083088218626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060789.P17215279083088218626

namespace A060789

/-- `gcd(n+1, ∑[n²])` -/
def P17215279083088218626.Spec : Prop :=
  ∀ n, (P17215279083088218626.a n : ℤ) = A060789 (n + 1)

end A060789

/-! ## A060789.P3652203216859136544

`n+1-(a(n-1)*∑[n²])%(n+1)` with `a(0)=1`
-/

namespace A060789.P3652203216859136544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) - Int.tmod (a (n - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) (n + 1 : ℤ)

end

end A060789.P3652203216859136544

namespace A060789

/-- `n+1-(a(n-1)*∑[n²])%(n+1)` -/
def P3652203216859136544.Spec : Prop :=
  ∀ n, P3652203216859136544.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P2321180984779062391

`n+1-(∑[n²]/a(n-1))%(n+1)` with `a(0)=1`
-/

namespace A060789.P2321180984779062391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) - Int.tmod (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 1) : ℚ))) (n + 1 : ℤ)

end

end A060789.P2321180984779062391

namespace A060789

/-- `n+1-(∑[n²]/a(n-1))%(n+1)` -/
def P2321180984779062391.Spec : Prop :=
  ∀ n, P2321180984779062391.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P7085525528694007783

`A129202(n)/(n+1)`
-/

namespace A060789.P7085525528694007783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129202 n : ℚ) / (n + 1 : ℚ)

end

end A060789.P7085525528694007783

namespace A060789

/-- `A129202(n)/(n+1)` -/
def P7085525528694007783.Spec : Prop :=
  ∀ n, P7085525528694007783.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P9408972408133304933

`A129196(n)%(n+2)`
-/

namespace A060789.P9408972408133304933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129196 n) (n + 2 : ℤ)

end

end A060789.P9408972408133304933

namespace A060789

/-- `A129196(n)%(n+2)` -/
def P9408972408133304933.Spec : Prop :=
  ∀ n, P9408972408133304933.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P674805745251960201

`(n+1)²/A385555(n+1)`
-/

namespace A060789.P674805745251960201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A385555 (n + 1) : ℚ)

end

end A060789.P674805745251960201

namespace A060789

/-- `(n+1)²/A385555(n+1)` -/
def P674805745251960201.Spec : Prop :=
  ∀ n, P674805745251960201.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P18435152227887727709

`(n+1)/(2-A291574(n+1))`
-/

namespace A060789.P18435152227887727709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 - A291574 (n + 1) : ℚ)

end

end A060789.P18435152227887727709

namespace A060789

/-- `(n+1)/(2-A291574(n+1))` -/
def P18435152227887727709.Spec : Prop :=
  ∀ n, P18435152227887727709.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P5043212712525516042

`A234041(n-1)/a(n-1)` with `a(0)=1`
-/

namespace A060789.P5043212712525516042
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A234041 (n - 1) : ℚ) / a (n - 1)

end

end A060789.P5043212712525516042

namespace A060789

/-- `A234041(n-1)/a(n-1)` -/
def P5043212712525516042.Spec : Prop :=
  ∀ n, P5043212712525516042.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P4762856571817194149

`∑[(n+1)²]/A175485(n+1)`
-/

namespace A060789.P4762856571817194149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A175485 (n + 1) : ℚ)

end

end A060789.P4762856571817194149

namespace A060789

/-- `∑[(n+1)²]/A175485(n+1)` -/
def P4762856571817194149.Spec : Prop :=
  ∀ n, P4762856571817194149.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P8171182672785937981

`(n+1)/A065331(∏{p}[n+1, #])`
-/

namespace A060789.P8171182672785937981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A065331 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℚ)

end

end A060789.P8171182672785937981

namespace A060789

/-- `(n+1)/A065331(∏{p}[n+1, #])` -/
def P8171182672785937981.Spec : Prop :=
  ∀ n, P8171182672785937981.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P5158968273878825796

`A027626(n-2)/a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A060789.P5158968273878825796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A027626 (n - 2) : ℚ) / a (n - 1)

end

end A060789.P5158968273878825796

namespace A060789

/-- `A027626(n-2)/a(n-1)` -/
def P5158968273878825796.Spec : Prop :=
  ∀ n, P5158968273878825796.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P17973225065127640163

`A051176(A026741(n+1))`
-/

namespace A060789.P17973225065127640163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (A026741 (n + 1)).toNat

end

end A060789.P17973225065127640163

namespace A060789

/-- `A051176(A026741(n+1))` -/
def P17973225065127640163.Spec : Prop :=
  ∀ n, P17973225065127640163.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P17456182102843499938

`A026741(A237109(n+1))`
-/

namespace A060789.P17456182102843499938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A237109 (n + 1)).toNat

end

end A060789.P17456182102843499938

namespace A060789

/-- `A026741(A237109(n+1))` -/
def P17456182102843499938.Spec : Prop :=
  ∀ n, P17456182102843499938.a n = A060789 (n + 1)

end A060789

/-! ## A060789.P4043064222660621710

`A068217(n+1)/A010694(n)`
-/

namespace A060789.P4043064222660621710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068217 (n + 1) : ℚ) / (A010694 n : ℚ)

end

end A060789.P4043064222660621710

namespace A060789

/-- `A068217(n+1)/A010694(n)` -/
def P4043064222660621710.Spec : Prop :=
  ∀ n, P4043064222660621710.a n = (A060789 (n + 1) : ℚ)

end A060789

/-! ## A060789.P10981802828826795993

`A067046(n+1)/A027626(n)`
-/

namespace A060789.P10981802828826795993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067046 (n + 1) : ℚ) / (A027626 n : ℚ)

end

end A060789.P10981802828826795993

namespace A060789

/-- `A067046(n+1)/A027626(n)` -/
def P10981802828826795993.Spec : Prop :=
  ∀ n, P10981802828826795993.a n = (A060789 (n + 1) : ℚ)

end A060789

/-!
# A060790: Inscribe two circles of curvature 2 inside a circle of curvature -1. Sequence gives curvatures of the smallest circles that can be sequentially inscribed in such a diagram.

The programs for A060790, the canonical program `A060790.P18305917050685780741` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060790 has offset 0).

The definition of A060790 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060790.P16641140132290926639

`ogf((-1+4x-3x^3)/(1-2x-2x^2-2x^3+x^4))`
-/

namespace A060790.P16641140132290926639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 4, 0, -3] [1, -2, -2, -2, 1] n

end

end A060790.P16641140132290926639

namespace A060790

/-- `ogf((-1+4x-3x^3)/(1-2x-2x^2-2x^3+x^4))` -/
def P16641140132290926639.Spec : Prop :=
  ∀ n, P16641140132290926639.a n = A060790 n

/-- Found by the tactic `generating_function`. -/
theorem P16641140132290926639.correct : P16641140132290926639.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060790, Nat.add_sub_cancel, A060790.P16641140132290926639.a, A060790.P18305917050685780741.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060790

/-! ## A060790.P18305917050685780741

`2*a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=-1, a(1)=2, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060790

/-- `2*a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)` -/
def P18305917050685780741.Spec : Prop :=
  ∀ n, P18305917050685780741.a n = A060790 n

theorem P18305917050685780741.correct : P18305917050685780741.Spec := by
  intro n
  simp only [A060790]

end A060790

/-! ## A060790.P8532662673566806371

`A045821(n)+A317974(n)+A192234(n)`
-/

namespace A060790.P8532662673566806371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045821 n + (A317974 n + A192234 n)

end

end A060790.P8532662673566806371

namespace A060790

/-- `A045821(n)+A317974(n)+A192234(n)` -/
def P8532662673566806371.Spec : Prop :=
  ∀ n, P8532662673566806371.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8532662673566806371.correct : P8532662673566806371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P8532662673566806371.a, A060790.P18305917050685780741.a] [A045821, A045821.P16474708015242231336.a, A192234, A192234.P10508118589342059501.a, A317974, A317974.P11548014945757365643.a]

end A060790

/-! ## A060790.P13402203333345144836

`A138573(n)+Δ[A192237(n)-A192234(n)]`
-/

namespace A060790.P13402203333345144836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192237 n - A192234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138573 n + (f1 (n + 1) - f1 n)

end

end A060790.P13402203333345144836

namespace A060790

/-- `A138573(n)+Δ[A192237(n)-A192234(n)]` -/
def P13402203333345144836.Spec : Prop :=
  ∀ n, P13402203333345144836.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13402203333345144836.correct : P13402203333345144836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P13402203333345144836.f1, A060790.P13402203333345144836.a, A060790.P18305917050685780741.a] [A138573, A138573.P16889924034756105502.a, A192234, A192234.P10508118589342059501.a, A192237, A192237.P10270650698501474730.a]

end A060790

/-! ## A060790.P15278051820799047949

`A317976(n+1)+A317976(n)+A045821(n)`
-/

namespace A060790.P15278051820799047949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317976 (n + 1) + (A317976 n + A045821 n)

end

end A060790.P15278051820799047949

namespace A060790

/-- `A317976(n+1)+A317976(n)+A045821(n)` -/
def P15278051820799047949.Spec : Prop :=
  ∀ n, P15278051820799047949.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15278051820799047949.correct : P15278051820799047949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P15278051820799047949.a, A060790.P18305917050685780741.a] [A045821, A045821.P16474708015242231336.a, A317976, A317976.P10444950071558399212.a]

end A060790

/-! ## A060790.P1226435942598510708

`A317973(n)-(A192237(n+1)+A192237(n))`
-/

namespace A060790.P1226435942598510708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317973 n - (A192237 (n + 1) + A192237 n)

end

end A060790.P1226435942598510708

namespace A060790

/-- `A317973(n)-(A192237(n+1)+A192237(n))` -/
def P1226435942598510708.Spec : Prop :=
  ∀ n, P1226435942598510708.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1226435942598510708.correct : P1226435942598510708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P1226435942598510708.a, A060790.P18305917050685780741.a] [A192237, A192237.P10270650698501474730.a, A317973, A317973.P1790774288851644594.a]

end A060790

/-! ## A060790.P648662112492974402

`A192234(n)+A317973(n)-A317974(n+1)`
-/

namespace A060790.P648662112492974402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192234 n + (A317973 n - A317974 (n + 1))

end

end A060790.P648662112492974402

namespace A060790

/-- `A192234(n)+A317973(n)-A317974(n+1)` -/
def P648662112492974402.Spec : Prop :=
  ∀ n, P648662112492974402.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P648662112492974402.correct : P648662112492974402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P648662112492974402.a, A060790.P18305917050685780741.a] [A192234, A192234.P10508118589342059501.a, A317973, A317973.P1790774288851644594.a, A317974, A317974.P11548014945757365643.a]

end A060790

/-! ## A060790.P835584349564992952

`A138573(n)+A317973(n)-∑[A138573(n)]`
-/

namespace A060790.P835584349564992952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138573 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138573 n + (A317973 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060790.P835584349564992952

namespace A060790

/-- `A138573(n)+A317973(n)-∑[A138573(n)]` -/
def P835584349564992952.Spec : Prop :=
  ∀ n, P835584349564992952.a n = A060790 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P835584349564992952.correct : P835584349564992952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060790] [A060790.P835584349564992952.f1, A060790.P835584349564992952.a, A060790.P18305917050685780741.a] [A138573, A138573.P16889924034756105502.a, A317973, A317973.P1790774288851644594.a]

end A060790

/-!
# A060791: a(n) = n / gcd(n,5).

The programs for A060791, the canonical program `A060791.P8922811311102243457` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060791 has offset 1).

The definition of A060791 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060791.P8922811311102243457

`lcm(n+1, 5)/5`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060791

/-- `lcm(n+1, 5)/5` -/
def P8922811311102243457.Spec : Prop :=
  ∀ n, P8922811311102243457.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P16635733752456784301

`(n+1)/gcd(n+1, 5)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060791.P16635733752456784301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 5 : ℚ)

end

end A060791.P16635733752456784301

namespace A060791

/-- `(n+1)/gcd(n+1, 5)` -/
def P16635733752456784301.Spec : Prop :=
  ∀ n, P16635733752456784301.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P1489468355317561159

`ogf((1+2x+3x^2+4x^3+x^4+4x^5+3x^6+2x^7+x^8)/(1-2x^5+x^10))`
-/

namespace A060791.P1489468355317561159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 4, 1, 4, 3, 2, 1] [1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1] n

end

end A060791.P1489468355317561159

namespace A060791

/-- `ogf((1+2x+3x^2+4x^3+x^4+4x^5+3x^6+2x^7+x^8)/(1-2x^5+x^10))` -/
def P1489468355317561159.Spec : Prop :=
  ∀ n, P1489468355317561159.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P13575139340629834500

`A109046(n+1)/5`
-/

namespace A060791.P13575139340629834500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109046 (n + 1) : ℚ) / 5

end

end A060791.P13575139340629834500

namespace A060791

/-- `A109046(n+1)/5` -/
def P13575139340629834500.Spec : Prop :=
  ∀ n, P13575139340629834500.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P6313453042373948871

`gcd(1+n, ∑[C(n, 4)])`
-/

namespace A060791.P6313453042373948871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (1 + n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060791.P6313453042373948871

namespace A060791

/-- `gcd(1+n, ∑[C(n, 4)])` -/
def P6313453042373948871.Spec : Prop :=
  ∀ n, (P6313453042373948871.a n : ℤ) = A060791 (n + 1)

end A060791

/-! ## A060791.P5201804120760546188

`gcd(2*n+1-n, C(n+1, 5))`
-/

namespace A060791.P5201804120760546188
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * n + 1 : ℤ) - (n : ℤ)) (Nat.choose (n + 1) 5 : ℤ)

end

end A060791.P5201804120760546188

namespace A060791

/-- `gcd(2*n+1-n, C(n+1, 5))` -/
def P5201804120760546188.Spec : Prop :=
  ∀ n, (P5201804120760546188.a n : ℤ) = A060791 (n + 1)

end A060791

/-! ## A060791.P6100715625181550915

`gcd((n+1)², ∑[((n+1)²+n)²])`
-/

namespace A060791.P6100715625181550915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd ((n + 1) ^ 2) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060791.P6100715625181550915

namespace A060791

/-- `gcd((n+1)², ∑[((n+1)²+n)²])` -/
def P6100715625181550915.Spec : Prop :=
  ∀ n, (P6100715625181550915.a n : ℤ) = A060791 (n + 1)

end A060791

/-! ## A060791.P1203830018938357794

`(n+1)²/A394222(n+1)`
-/

namespace A060791.P1203830018938357794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A394222 (n + 1) : ℚ)

end

end A060791.P1203830018938357794

namespace A060791

/-- `(n+1)²/A394222(n+1)` -/
def P1203830018938357794.Spec : Prop :=
  ∀ n, P1203830018938357794.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P14513609662639761375

`(n+1)/(2-A291568(n+1))`
-/

namespace A060791.P14513609662639761375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 - A291568 (n + 1) : ℚ)

end

end A060791.P14513609662639761375

namespace A060791

/-- `(n+1)/(2-A291568(n+1))` -/
def P14513609662639761375.Spec : Prop :=
  ∀ n, P14513609662639761375.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P7955334488649922574

`(n+1)/A109009(A007947(n+1))`
-/

namespace A060791.P7955334488649922574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A109009 (A007947 (n + 1)).toNat : ℚ)

end

end A060791.P7955334488649922574

namespace A060791

/-- `(n+1)/A109009(A007947(n+1))` -/
def P7955334488649922574.Spec : Prop :=
  ∀ n, P7955334488649922574.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P4909088156283603786

`(n+1)/A109009(A026741(n+1))`
-/

namespace A060791.P4909088156283603786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A109009 (A026741 (n + 1)).toNat : ℚ)

end

end A060791.P4909088156283603786

namespace A060791

/-- `(n+1)/A109009(A026741(n+1))` -/
def P4909088156283603786.Spec : Prop :=
  ∀ n, P4909088156283603786.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P3299067499340433060

`(n+1)/A355582(A170825(n+1))`
-/

namespace A060791.P3299067499340433060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A355582 (A170825 (n + 1)).toNat : ℚ)

end

end A060791.P3299067499340433060

namespace A060791

/-- `(n+1)/A355582(A170825(n+1))` -/
def P3299067499340433060.Spec : Prop :=
  ∀ n, P3299067499340433060.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P8718469917391168675

`∑{d}[n+1, A000010(#)*A291568((n+1)/#)]`
-/

namespace A060791.P8718469917391168675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A291568 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060791.P8718469917391168675

namespace A060791

/-- `∑{d}[n+1, A000010(#)*A291568((n+1)/#)]` -/
def P8718469917391168675.Spec : Prop :=
  ∀ n, P8718469917391168675.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P1708005102859258964

`A022998(n+1)*A385555(n+1)/A385557(n+1)`
-/

namespace A060791.P1708005102859258964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022998 (n + 1) * A385555 (n + 1) : ℚ) / (A385557 (n + 1) : ℚ)

end

end A060791.P1708005102859258964

namespace A060791

/-- `A022998(n+1)*A385555(n+1)/A385557(n+1)` -/
def P1708005102859258964.Spec : Prop :=
  ∀ n, P1708005102859258964.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P2849354334569269743

`(n+1)/A109009(n+1)`
-/

namespace A060791.P2849354334569269743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A109009 (n + 1) : ℚ)

end

end A060791.P2849354334569269743

namespace A060791

/-- `(n+1)/A109009(n+1)` -/
def P2849354334569269743.Spec : Prop :=
  ∀ n, P2849354334569269743.a n = (A060791 (n + 1) : ℚ)

end A060791

/-! ## A060791.P3974368652142775575

`A000034(n)*A106611(n+1)`
-/

namespace A060791.P3974368652142775575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A106611 (n + 1)

end

end A060791.P3974368652142775575

namespace A060791

/-- `A000034(n)*A106611(n+1)` -/
def P3974368652142775575.Spec : Prop :=
  ∀ n, P3974368652142775575.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P15263758596912547754

`A106611(2*(n+1))`
-/

namespace A060791.P15263758596912547754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106611 (2 * (n + 1))

end

end A060791.P15263758596912547754

namespace A060791

/-- `A106611(2*(n+1))` -/
def P15263758596912547754.Spec : Prop :=
  ∀ n, P15263758596912547754.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P5766364854762597292

`A106616(A203648(n+1))`
-/

namespace A060791.P5766364854762597292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106616 (A203648 (n + 1)).toNat

end

end A060791.P5766364854762597292

namespace A060791

/-- `A106616(A203648(n+1))` -/
def P5766364854762597292.Spec : Prop :=
  ∀ n, P5766364854762597292.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P692416996094491632

`A106616(3*(n+1))`
-/

namespace A060791.P692416996094491632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106616 (3 * (n + 1))

end

end A060791.P692416996094491632

namespace A060791

/-- `A106616(3*(n+1))` -/
def P692416996094491632.Spec : Prop :=
  ∀ n, P692416996094491632.a n = A060791 (n + 1)

end A060791

/-! ## A060791.P2096650150701574029

`A106621(4*(n+1))`
-/

namespace A060791.P2096650150701574029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106621 (4 * (n + 1))

end

end A060791.P2096650150701574029

namespace A060791

/-- `A106621(4*(n+1))` -/
def P2096650150701574029.Spec : Prop :=
  ∀ n, P2096650150701574029.a n = A060791 (n + 1)

end A060791

/-!
# A060793: Orders of finite perfect groups (groups such that G = G' where G' is the commutator subgroup of G).

The programs for A060793, there is no canonical definition to state claims against.
-/

/-! ## A060793.P10686768417506670831

`Δ[A121513(A028310(n))]+C(2, n+2)`
-/

namespace A060793.P10686768417506670831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121513 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (Nat.choose 2 (n + 2) : ℤ)

end

end A060793.P10686768417506670831

/-! ## A060793.P4025503746495982795

`A000007(n)+Δ[A121513(A028310(n))]`
-/

namespace A060793.P4025503746495982795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121513 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A060793.P4025503746495982795

/-! ## A060793.P5599206727888996607

`Δ[A121513(A028310(n))+A057427(n)]`
-/

namespace A060793.P5599206727888996607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121513 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060793.P5599206727888996607

/-! ## A060793.P11135463244622846389

`Δ[A178334(n)+A121513(A028310(n))]`
-/

namespace A060793.P11135463244622846389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n + A121513 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060793.P11135463244622846389

/-! ## A060793.P13319234887590852648

`Δ[A121513(A028310(n))-A054977(n)]`
-/

namespace A060793.P13319234887590852648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121513 (A028310 n).toNat - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060793.P13319234887590852648

/-!
# A060794: Difference between upper and lower central divisors of n.

The programs for A060794, there is no canonical definition to state claims against.
-/

/-! ## A060794.P9563430768494480962

`A033677(2+n)-A060775(n+2)`
-/

namespace A060794.P9563430768494480962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (2 + n) - A060775 (n + 2)

end

end A060794.P9563430768494480962

/-! ## A060794.P11612108063210584784

`Δ[A219730(n+1)-∑[A060775(n+1)]]`
-/

namespace A060794.P11612108063210584784
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060775 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219730 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060794.P11612108063210584784

/-! ## A060794.P2301885445203848283

`A056737(A033677(n+2)*A060775(n+2))`
-/

namespace A060794.P2301885445203848283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056737 (A033677 (n + 2) * A060775 (n + 2)).toNat

end

end A060794.P2301885445203848283

/-! ## A060794.P103133319251686350

`A033676(n+2)+A056737(n+2)-A060775(n+2)`
-/

namespace A060794.P103133319251686350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 2) + (A056737 (n + 2) - A060775 (n + 2))

end

end A060794.P103133319251686350

/-! ## A060794.P7725775362394073497

`A063655(n+2)-(A060775(n+2)+A033676(n+2))`
-/

namespace A060794.P7725775362394073497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (n + 2) - (A060775 (n + 2) + A033676 (n + 2))

end

end A060794.P7725775362394073497

/-! ## A060794.P2887470879078880553

`A072489(n+2)/A072489(n+1)-A060775(n+2)`
-/

namespace A060794.P2887470879078880553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072489 (n + 2) : ℚ) / (A072489 (n + 1) : ℚ) - (A060775 (n + 2) : ℚ)

end

end A060794.P2887470879078880553

/-!
# A060795: Write product of first n primes as x*y with x<y and x maximal; sequence gives value of x.

The programs for A060795, there is no canonical definition to state claims against.
-/

/-! ## A060795.P16172252446918152400

`A002110(n+1)/A060796(n+1)`
-/

namespace A060795.P16172252446918152400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) : ℚ) / (A060796 (n + 1) : ℚ)

end

end A060795.P16172252446918152400

/-! ## A060795.P1891109511934124535

`A060796(1+n)-A061060(n+1)`
-/

namespace A060795.P1891109511934124535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060796 (1 + n) - A061060 (n + 1)

end

end A060795.P1891109511934124535

/-! ## A060795.P3868861723740059711

`A182987(n+1)-A060796(n+1)`
-/

namespace A060795.P3868861723740059711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182987 (n + 1) - A060796 (n + 1)

end

end A060795.P3868861723740059711

/-! ## A060795.P10844260304987875125

`A182987(A000027(n+1))%A060796(n+1)`
-/

namespace A060795.P10844260304987875125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182987 (A000027 (n + 1)).toNat) (A060796 (n + 1))

end

end A060795.P10844260304987875125

/-! ## A060795.P8482799887468578563

`A182987(A052938(2*n))%A060796(n+1)`
-/

namespace A060795.P8482799887468578563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182987 (A052938 (2 * n)).toNat) (A060796 (n + 1))

end

end A060795.P8482799887468578563

/-! ## A060795.P11886262347628076801

`∏[record[A014963(n+2)]]/A060796(n+1)`
-/

namespace A060795.P11886262347628076801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A060796 (n + 1) : ℚ)

end

end A060795.P11886262347628076801

/-!
# A060796: Upper central divisor of n-th primorial.

The programs for A060796, there is no canonical definition to state claims against.
-/

/-! ## A060796.P4811738502294651543

`A002110(n+1)/A060795(n+1)`
-/

namespace A060796.P4811738502294651543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) : ℚ) / (A060795 (n + 1) : ℚ)

end

end A060796.P4811738502294651543

/-! ## A060796.P10797765118428261025

`A061060(n+1)+A060795(n+1)`
-/

namespace A060796.P10797765118428261025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061060 (n + 1) + A060795 (n + 1)

end

end A060796.P10797765118428261025

/-! ## A060796.P1173609677738274494

`A182987(n+1)-A060795(n+1)`
-/

namespace A060796.P1173609677738274494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182987 (n + 1) - A060795 (n + 1)

end

end A060796.P1173609677738274494

/-! ## A060796.P13668591975541732944

`∏[A000040(n+1)]/A060795(n+1)`
-/

namespace A060796.P13668591975541732944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A060795 (n + 1) : ℚ)

end

end A060796.P13668591975541732944

/-! ## A060796.P17870874293255512776

`record[A181811(n+3)]/A060795(n+1)`
-/

namespace A060796.P17870874293255512776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181811 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A060795 (n + 1) : ℚ)

end

end A060796.P17870874293255512776

/-!
# A060797: Integer part of square root of n-th primorial, A002110(n).

The programs for A060797, the canonical program `A060797.P4035583817382841193` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060797 has offset 0).

The definition of A060797 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060797.P4035583817382841193

`floor(sqrt(A002110(n)))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060797

/-- `floor(sqrt(A002110(n)))` -/
def P4035583817382841193.Spec : Prop :=
  ∀ n, P4035583817382841193.a n = A060797 n

theorem P4035583817382841193.correct : P4035583817382841193.Spec := by
  intro n
  simp only [A060797]

end A060797

/-! ## A060797.P364357109277762878

`floor(∏[sqrt(A008578(1+n))])`
-/

namespace A060797.P364357109277762878
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008578 (1 + n) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P364357109277762878

namespace A060797

/-- `floor(∏[sqrt(A008578(1+n))])` -/
def P364357109277762878.Spec : Prop :=
  ∀ n, P364357109277762878.a n = A060797 n

end A060797

/-! ## A060797.P9386630951301264873

`floor(∏[sqrt(A075643(n+1))])`
-/

namespace A060797.P9386630951301264873
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075643 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P9386630951301264873

namespace A060797

/-- `floor(∏[sqrt(A075643(n+1))])` -/
def P9386630951301264873.Spec : Prop :=
  ∀ n, P9386630951301264873.a n = A060797 n

end A060797

/-! ## A060797.P11867805848471641056

`floor(∏[sqrt(A324050(n+1))])`
-/

namespace A060797.P11867805848471641056
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A324050 (n + 1) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P11867805848471641056

namespace A060797

/-- `floor(∏[sqrt(A324050(n+1))])` -/
def P11867805848471641056.Spec : Prop :=
  ∀ n, P11867805848471641056.a n = A060797 n

end A060797

/-! ## A060797.P8764117204409644213

`floor(∏[sqrt(A158611(n+2))])`
-/

namespace A060797.P8764117204409644213
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A158611 (n + 2) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P8764117204409644213

namespace A060797

/-- `floor(∏[sqrt(A158611(n+2))])` -/
def P8764117204409644213.Spec : Prop :=
  ∀ n, P8764117204409644213.a n = A060797 n

end A060797

/-! ## A060797.P13061136650786912821

`floor(∏[record[sqrt(A006530(n+1))]])`
-/

namespace A060797.P13061136650786912821
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A006530 (n + 1) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P13061136650786912821

namespace A060797

/-- `floor(∏[record[sqrt(A006530(n+1))]])` -/
def P13061136650786912821.Spec : Prop :=
  ∀ n, P13061136650786912821.a n = A060797 n

end A060797

/-! ## A060797.P16057657151207776013

`floor(∏[record[sqrt(A014963(n+1))]])`
-/

namespace A060797.P16057657151207776013
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014963 (n + 1) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P16057657151207776013

namespace A060797

/-- `floor(∏[record[sqrt(A014963(n+1))]])` -/
def P16057657151207776013.Spec : Prop :=
  ∀ n, P16057657151207776013.a n = A060797 n

end A060797

/-! ## A060797.P5263250145307699160

`floor(∏[record[sqrt(A020639(n+1))]])`
-/

namespace A060797.P5263250145307699160
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A020639 (n + 1) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A060797.P5263250145307699160

namespace A060797

/-- `floor(∏[record[sqrt(A020639(n+1))]])` -/
def P5263250145307699160.Spec : Prop :=
  ∀ n, P5263250145307699160.a n = A060797 n

end A060797

/-! ## A060797.P4631465076520146673

`floor(sqrt(A006862(n)))`
-/

namespace A060797.P4631465076520146673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A006862 n)

end

end A060797.P4631465076520146673

namespace A060797

/-- `floor(sqrt(A006862(n)))` -/
def P4631465076520146673.Spec : Prop :=
  ∀ n, P4631465076520146673.a n = A060797 n

end A060797

/-! ## A060797.P11576358036485311075

`floor(sqrt(A038710(n)))`
-/

namespace A060797.P11576358036485311075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A038710 n)

end

end A060797.P11576358036485311075

namespace A060797

/-- `floor(sqrt(A038710(n)))` -/
def P11576358036485311075.Spec : Prop :=
  ∀ n, P11576358036485311075.a n = A060797 n

end A060797

/-!
# A060798: Numbers k such that difference between the upper and lower central divisors of k is 1.

The programs for A060798, the canonical program `A060798.P8560705146464363547` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060798 has offset 1).

The definition of A060798 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060798.P8560705146464363547

`ogf((2-2x+4x^3-2x^4)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060798

/-- `ogf((2-2x+4x^3-2x^4)/(1-3x+3x^2-x^3))` -/
def P8560705146464363547.Spec : Prop :=
  ∀ n, P8560705146464363547.a n = A060798 (n + 1)

theorem P8560705146464363547.correct : P8560705146464363547.Spec := by
  intro n
  simp only [A060798, Nat.add_sub_cancel]

end A060798

/-! ## A060798.P4025201958049395746

`∑[2*gcd(C(2, n), n)]`
-/

namespace A060798.P4025201958049395746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.gcd (Nat.choose 2 n) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P4025201958049395746

namespace A060798

/-- `∑[2*gcd(C(2, n), n)]` -/
def P4025201958049395746.Spec : Prop :=
  ∀ n, (P4025201958049395746.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P8649567858821919869

`2*(∑[n-char[2]]+1)`
-/

namespace A060798.P8649567858821919869
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060798.P8649567858821919869

namespace A060798

/-- `2*(∑[n-char[2]]+1)` -/
def P8649567858821919869.Spec : Prop :=
  ∀ n, P8649567858821919869.a n = A060798 (n + 1)

end A060798

/-! ## A060798.P8785902664007599256

`record[2+abs((n-3)*n)]`
-/

namespace A060798.P8785902664007599256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + |((n : ℤ) - 3) * (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060798.P8785902664007599256

namespace A060798

/-- `record[2+abs((n-3)*n)]` -/
def P8785902664007599256.Spec : Prop :=
  ∀ n, P8785902664007599256.a n = A060798 (n + 1)

end A060798

/-! ## A060798.P5956939455971515564

`∑[2*abs(C(2, n)-n)]`
-/

namespace A060798.P5956939455971515564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * |(Nat.choose 2 n : ℤ) - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P5956939455971515564

namespace A060798

/-- `∑[2*abs(C(2, n)-n)]` -/
def P5956939455971515564.Spec : Prop :=
  ∀ n, P5956939455971515564.a n = A060798 (n + 1)

end A060798

/-! ## A060798.P9020997177104507864

`∑[n*a(2%n)]` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A060798.P9020997177104507864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2] fun n f1 =>
  n * f1 (2 % n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P9020997177104507864

namespace A060798

/-- `∑[n*a(2%n)]` -/
def P9020997177104507864.Spec : Prop :=
  ∀ n, (P9020997177104507864.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P3525960332651343884

`a(floor(1/n))*∑[n]` with `a(0)=2, a(1)=4`
-/

namespace A060798.P3525960332651343884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  a ⌊1 / (n : ℚ)⌋.toNat * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060798.P3525960332651343884

namespace A060798

/-- `a(floor(1/n))*∑[n]` -/
def P3525960332651343884.Spec : Prop :=
  ∀ n, (P3525960332651343884.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P9220683705092547198

`sqrt(record[(n*(3-n))²])+2`
-/

namespace A060798.P9220683705092547198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (3 - (n : ℤ))) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ) + 2

end

end A060798.P9220683705092547198

namespace A060798

/-- `sqrt(record[(n*(3-n))²])+2` -/
def P9220683705092547198.Spec : Prop :=
  ∀ n, P9220683705092547198.a n = (A060798 (n + 1) : ℝ)

end A060798

/-! ## A060798.P1527313039861856113

`∑[a(n-1)+2]` with `a(0)=2, a(1)=2, a(2)=2, a(3)=6`
-/

namespace A060798.P1527313039861856113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2, 6] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P1527313039861856113

namespace A060798

/-- `∑[a(n-1)+2]` -/
def P1527313039861856113.Spec : Prop :=
  ∀ n, (P1527313039861856113.a n : ℤ) = A060798 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1527313039861856113.correct : P1527313039861856113.Spec := by
  sequence_tactic Tactics.keepers_merged [A060798] [A060798.P1527313039861856113.f1, A060798.P1527313039861856113.a, A060798.P8560705146464363547.a] []

end A060798

/-! ## A060798.P2495644887923299168

`a(n-1)+2*n` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A060798.P2495644887923299168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  a (n - 1) + 2 * n

end

end A060798.P2495644887923299168

namespace A060798

/-- `a(n-1)+2*n` -/
def P2495644887923299168.Spec : Prop :=
  ∀ n, (P2495644887923299168.a n : ℤ) = A060798 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2495644887923299168.correct : P2495644887923299168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060798, Nat.add_sub_cancel, A060798.P2495644887923299168.a, A060798.P8560705146464363547.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060798

/-! ## A060798.P16920910933799003234

`a(n-1)+n+n` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A060798.P16920910933799003234
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  a (n - 1) + n + n

end

end A060798.P16920910933799003234

namespace A060798

/-- `a(n-1)+n+n` -/
def P16920910933799003234.Spec : Prop :=
  ∀ n, (P16920910933799003234.a n : ℤ) = A060798 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16920910933799003234.correct : P16920910933799003234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060798, Nat.add_sub_cancel, A060798.P16920910933799003234.a, A060798.P8560705146464363547.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060798

/-! ## A060798.P180316904189207557

`∑[2*n]+2*C(n, n²)`
-/

namespace A060798.P180316904189207557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * Nat.choose n (n ^ 2)

end

end A060798.P180316904189207557

namespace A060798

/-- `∑[2*n]+2*C(n, n²)` -/
def P180316904189207557.Spec : Prop :=
  ∀ n, (P180316904189207557.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P11292882976641614507

`2*C(n, n²)+n²+n`
-/

namespace A060798.P11292882976641614507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n (n ^ 2) + (n ^ 2 + n)

end

end A060798.P11292882976641614507

namespace A060798

/-- `2*C(n, n²)+n²+n` -/
def P11292882976641614507.Spec : Prop :=
  ∀ n, (P11292882976641614507.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P9530149258201575605

`2*n²-a(n-1)` with `a(0)=2, a(1)=4, a(2)=6`
-/

namespace A060798.P9530149258201575605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 6] fun n a =>
  (2 * n ^ 2 : ℤ) - a (n - 1)

end

end A060798.P9530149258201575605

namespace A060798

/-- `2*n²-a(n-1)` -/
def P9530149258201575605.Spec : Prop :=
  ∀ n, P9530149258201575605.a n = A060798 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9530149258201575605.correct : P9530149258201575605.Spec := by
  sequence_tactic Tactics.keepers_merged [A060798] [A060798.P9530149258201575605.a, A060798.P8560705146464363547.a] []

end A060798

/-! ## A060798.P13785292608902452041

`∑[n*gcd(2, a(n-1))]` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A060798.P13785292608902452041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2] fun n f1 =>
  n * Nat.gcd 2 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P13785292608902452041

namespace A060798

/-- `∑[n*gcd(2, a(n-1))]` -/
def P13785292608902452041.Spec : Prop :=
  ∀ n, (P13785292608902452041.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P14818164053932396325

`2*∑[C(n, a(n-1))]` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A060798.P14818164053932396325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  Nat.choose n (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060798.P14818164053932396325

namespace A060798

/-- `2*∑[C(n, a(n-1))]` -/
def P14818164053932396325.Spec : Prop :=
  ∀ n, (P14818164053932396325.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P17609609556147214373

`∑[2*n^(3%(n+1)/3)]`
-/

namespace A060798.P17609609556147214373
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * (n : ℝ) ^ (((3 % (n + 1) : ℕ) : ℚ) / 3 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060798.P17609609556147214373

namespace A060798

/-- `∑[2*n^(3%(n+1)/3)]` -/
def P17609609556147214373.Spec : Prop :=
  ∀ n, P17609609556147214373.a n = (A060798 (n + 1) : ℝ)

end A060798

/-! ## A060798.P11383872558827952651

`n²+(3*n)%(n+1)+2`
-/

namespace A060798.P11383872558827952651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + (3 * n % (n + 1) + 2)

end

end A060798.P11383872558827952651

namespace A060798

/-- `n²+(3*n)%(n+1)+2` -/
def P11383872558827952651.Spec : Prop :=
  ∀ n, (P11383872558827952651.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P9250029114278621182

`lcm(n+1, (2*n)%(n+2)+2)`
-/

namespace A060798.P9250029114278621182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (2 * n % (n + 2) + 2)

end

end A060798.P9250029114278621182

namespace A060798

/-- `lcm(n+1, (2*n)%(n+2)+2)` -/
def P9250029114278621182.Spec : Prop :=
  ∀ n, (P9250029114278621182.a n : ℤ) = A060798 (n + 1)

end A060798

/-! ## A060798.P5937327697613230083

`n*(4-(3-n)%a(n-1))` with `a(0)=2`
-/

namespace A060798.P5937327697613230083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (n : ℤ) * (4 - Int.tmod (3 - (n : ℤ)) (a (n - 1)))

end

end A060798.P5937327697613230083

namespace A060798

/-- `n*(4-(3-n)%a(n-1))` -/
def P5937327697613230083.Spec : Prop :=
  ∀ n, P5937327697613230083.a n = A060798 (n + 1)

end A060798

