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
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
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
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C046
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
# A255000: Prime(n + d(n)), with d(n) = prime(n+1) - prime(n), for n >= 1.

The programs for A255000, the canonical program `A255000.P13204659214420156332` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255000 has offset 1).

The definition of A255000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255000.P13204659214420156332

`A000040(n+1+A001223(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A255000

/-- `A000040(n+1+A001223(n+1))` -/
def P13204659214420156332.Spec : Prop :=
  ∀ n, P13204659214420156332.a n = A255000 (n + 1)

theorem P13204659214420156332.correct : P13204659214420156332.Spec := by
  intro n
  simp only [A255000, Nat.add_sub_cancel]

end A255000

/-! ## A255000.P4198748363597709981

`A000040(n+1+A000040(n+2)-A000040(n+1))`
-/

namespace A255000.P4198748363597709981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ((n + 1 : ℤ) + A000040 (n + 2) - A000040 (n + 1)).toNat

end

end A255000.P4198748363597709981

namespace A255000

/-- `A000040(n+1+A000040(n+2)-A000040(n+1))` -/
def P4198748363597709981.Spec : Prop :=
  ∀ n, P4198748363597709981.a n = A255000 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4198748363597709981.correct : P4198748363597709981.Spec := by
  intro n
  simp only [A255000, Nat.add_sub_cancel, A255000.P4198748363597709981.a, A255000.P13204659214420156332.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255000

/-! ## A255000.P7259481805195860796

`A065091(p?[2*n+1]-(p?[round(8*n/7)]-n))`
-/

namespace A255000.P7259481805195860796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - (n : ℤ))).toNat

end

end A255000.P7259481805195860796

namespace A255000

/-- `A065091(p?[2*n+1]-(p?[round(8*n/7)]-n))` -/
def P7259481805195860796.Spec : Prop :=
  ∀ n, P7259481805195860796.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P10219752936184167127

`A000040(A123128(n+1))`
-/

namespace A255000.P10219752936184167127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A123128 (n + 1)).toNat

end

end A255000.P10219752936184167127

namespace A255000

/-- `A000040(A123128(n+1))` -/
def P10219752936184167127.Spec : Prop :=
  ∀ n, P10219752936184167127.a n = A255000 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10219752936184167127.correct : P10219752936184167127.Spec := by
  sequence_tactic Tactics.offset_window_closers [A255000] [A255000.P10219752936184167127.a, A255000.P13204659214420156332.a] []

end A255000

/-! ## A255000.P16869711438058422750

`A008578(A123128(n+1)+1)`
-/

namespace A255000.P16869711438058422750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A123128 (n + 1) + 1).toNat

end

end A255000.P16869711438058422750

namespace A255000

/-- `A008578(A123128(n+1)+1)` -/
def P16869711438058422750.Spec : Prop :=
  ∀ n, P16869711438058422750.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P13286238699357563309

`A158611(A123128(n+1)+2)`
-/

namespace A255000.P13286238699357563309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A123128 (n + 1) + 2).toNat

end

end A255000.P13286238699357563309

namespace A255000

/-- `A158611(A123128(n+1)+2)` -/
def P13286238699357563309.Spec : Prop :=
  ∀ n, P13286238699357563309.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P11993812073962102428

`A006005(A076368(n+2)+n)`
-/

namespace A255000.P11993812073962102428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A076368 (n + 2) + (n : ℤ)).toNat

end

end A255000.P11993812073962102428

namespace A255000

/-- `A006005(A076368(n+2)+n)` -/
def P11993812073962102428.Spec : Prop :=
  ∀ n, P11993812073962102428.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P7144470435968600021

`A182986(A001223(n+1)+n+2)`
-/

namespace A255000.P7144470435968600021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A001223 (n + 1) + (n + 2 : ℤ)).toNat

end

end A255000.P7144470435968600021

namespace A255000

/-- `A182986(A001223(n+1)+n+2)` -/
def P7144470435968600021.Spec : Prop :=
  ∀ n, P7144470435968600021.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P10485862303244779123

`A130789(A389083(A001223(n+1)+n+1))`
-/

namespace A255000.P10485862303244779123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130789 (A389083 (A001223 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A255000.P10485862303244779123

namespace A255000

/-- `A130789(A389083(A001223(n+1)+n+1))` -/
def P10485862303244779123.Spec : Prop :=
  ∀ n, P10485862303244779123.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P10310949531226941233

`A003961(A000040(A001223(n+1)+n))`
-/

namespace A255000.P10310949531226941233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A000040 (A001223 (n + 1) + (n : ℤ)).toNat).toNat

end

end A255000.P10310949531226941233

namespace A255000

/-- `A003961(A000040(A001223(n+1)+n))` -/
def P10310949531226941233.Spec : Prop :=
  ∀ n, P10310949531226941233.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P17712921656370989356

`A007918(A008864(A001223(n+1)+n))`
-/

namespace A255000.P17712921656370989356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A008864 (A001223 (n + 1) + (n : ℤ)).toNat).toNat

end

end A255000.P17712921656370989356

namespace A255000

/-- `A007918(A008864(A001223(n+1)+n))` -/
def P17712921656370989356.Spec : Prop :=
  ∀ n, P17712921656370989356.a n = A255000 (n + 1)

end A255000

/-! ## A255000.P14835322538875429413

`A076272(A076273(A075526(n+1)+n+1))`
-/

namespace A255000.P14835322538875429413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076272 (A076273 (A075526 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A255000.P14835322538875429413

namespace A255000

/-- `A076272(A076273(A075526(n+1)+n+1))` -/
def P14835322538875429413.Spec : Prop :=
  ∀ n, P14835322538875429413.a n = A255000 (n + 1)

end A255000

/-!
# A255001: Number of partitions of 4n into distinct parts with equal sums of odd and even parts.

The programs for A255001, there is no canonical definition to state claims against.
-/

/-! ## A255001.P1575529279124130696

`A000009(n)*A069910(n)`
-/

namespace A255001.P1575529279124130696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A069910 n

end

end A255001.P1575529279124130696

/-! ## A255001.P8331471524106711505

`A000009(n)*A000700(2*n)`
-/

namespace A255001.P8331471524106711505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A000700 (2 * n)

end

end A255001.P8331471524106711505

/-! ## A255001.P7654386071598082223

`A000009(n)*A081362(2*n)`
-/

namespace A255001.P7654386071598082223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n * A081362 (2 * n)

end

end A255001.P7654386071598082223

/-! ## A255001.P6947370424380928898

`A035457(2*n)*A069910(n)`
-/

namespace A255001.P6947370424380928898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n) * A069910 n

end

end A255001.P6947370424380928898

/-! ## A255001.P10336142060677249726

`abs(A000700(2*n)*A081360(n))`
-/

namespace A255001.P10336142060677249726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000700 (2 * n) * A081360 n|

end

end A255001.P10336142060677249726

/-! ## A255001.P14600132932982845652

`∑[A087897(n)]*A000700(2*n)`
-/

namespace A255001.P14600132932982845652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000700 (2 * n)

end

end A255001.P14600132932982845652

/-! ## A255001.P306893689768534508

`A000700(2*n)*A035457(2*n)`
-/

namespace A255001.P306893689768534508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (2 * n) * A035457 (2 * n)

end

end A255001.P306893689768534508

/-! ## A255001.P7725799610520374135

`A035457(2*n)*A081362(2*n)`
-/

namespace A255001.P7725799610520374135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n) * A081362 (2 * n)

end

end A255001.P7725799610520374135

/-! ## A255001.P12083577334097195892

`A000700(2*n)*A172033(2*n)`
-/

namespace A255001.P12083577334097195892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (2 * n) * A172033 (2 * n)

end

end A255001.P12083577334097195892

/-! ## A255001.P6128254228107451718

`A081362(2*n)*A172033(2*n)`
-/

namespace A255001.P6128254228107451718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081362 (2 * n) * A172033 (2 * n)

end

end A255001.P6128254228107451718

/-! ## A255001.P16674283072826101398

`A000700(2*n)*A219347(A000124(n))`
-/

namespace A255001.P16674283072826101398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (2 * n) * A219347 (A000124 n).toNat

end

end A255001.P16674283072826101398

/-!
# A255003: Lexicographically earliest permutation of positive integers such that a(a(n)+a(n+1)) is even for all n.

The programs for A255003, there is no canonical definition to state claims against.
-/

/-! ## A255003.P483141057549137721

`A218252(n+3)-A329683(A062709(n))`
-/

namespace A255003.P483141057549137721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218252 (n + 3) - A329683 (A062709 n).toNat

end

end A255003.P483141057549137721

/-! ## A255003.P2255004331534314596

`A218252(n+3)-A061142(A038580(3*n+5))`
-/

namespace A255003.P2255004331534314596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218252 (n + 3) - A061142 (A038580 (3 * n + 5)).toNat

end

end A255003.P2255004331534314596

/-! ## A255003.P16800899359634258828

`A218252(n+3)-A302041(A042950(n+3))`
-/

namespace A255003.P16800899359634258828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218252 (n + 3) - A302041 (A042950 (n + 3)).toNat

end

end A255003.P16800899359634258828

/-! ## A255003.P6293798073423709871

`A218252(n+3)-A076839(A279254(2*n+5))`
-/

namespace A255003.P6293798073423709871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218252 (n + 3) - A076839 (A279254 (2 * n + 5)).toNat

end

end A255003.P6293798073423709871

/-! ## A255003.P13950271494638459253

`A218252(n+3)-A020639(A272378(2*(n+1)))`
-/

namespace A255003.P13950271494638459253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218252 (n + 3) - A020639 (A272378 (2 * (n + 1))).toNat

end

end A255003.P13950271494638459253

/-!
# A255004: Lexicographically earliest permutation of positive integers such that a(a(n)+a(n+1)) is prime for all n.

The programs for A255004, there is no canonical definition to state claims against.
-/

/-! ## A255004.P10295508180945263579

`A394857(n+1)%A061955(n+3)`
-/

namespace A255004.P10295508180945263579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A394857 (n + 1)) (A061955 (n + 3))

end

end A255004.P10295508180945263579

/-! ## A255004.P11384217809092618110

`A394857(n+1)+A000007(A000383(n))`
-/

namespace A255004.P11384217809092618110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394857 (n + 1) + A000007 (A000383 n).toNat

end

end A255004.P11384217809092618110

/-! ## A255004.P15823275974262630252

`A050142(A269129(n))*A394857(n+1)`
-/

namespace A255004.P15823275974262630252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050142 (A269129 n).toNat * A394857 (n + 1)

end

end A255004.P15823275974262630252

/-! ## A255004.P389149459538988532

`A394857(n+1)%A022843(A160786(n))`
-/

namespace A255004.P389149459538988532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A394857 (n + 1)) (A022843 (A160786 n).toNat)

end

end A255004.P389149459538988532

/-! ## A255004.P7624845781283046380

`A394857(n+1)+A330735(A006794(n+1))`
-/

namespace A255004.P7624845781283046380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394857 (n + 1) + A330735 (A006794 (n + 1)).toNat

end

end A255004.P7624845781283046380

/-!
# A255005: a(n) = the digit sum of prime(n) + the digit product of prime(n).

The programs for A255005, the canonical program `A255005.P10936210896201179594` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255005 has offset 1).

The definition of A255005 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A053666, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A255005.P10936210896201179594

`A007605(n+1)+A053666(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A255005

/-- `A007605(n+1)+A053666(n+1)` -/
def P10936210896201179594.Spec : Prop :=
  ∀ n, P10936210896201179594.a n = A255005 (n + 1)

theorem P10936210896201179594.correct : P10936210896201179594.Spec := by
  intro n
  simp only [A255005, Nat.add_sub_cancel]

end A255005

/-! ## A255005.P11572462632381402648

`A053666(n+1)+A065073(n+1)-A000040(n+1)`
-/

namespace A255005.P11572462632381402648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053666 (n + 1) + (A065073 (n + 1) - A000040 (n + 1))

end

end A255005.P11572462632381402648

namespace A255005

/-- `A053666(n+1)+A065073(n+1)-A000040(n+1)` -/
def P11572462632381402648.Spec : Prop :=
  ∀ n, P11572462632381402648.a n = A255005 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11572462632381402648.correct : P11572462632381402648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255005] [A255005.P11572462632381402648.a, A255005.P10936210896201179594.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007605, A007605.P14521423581831153617.a, A053666, A053666.P5884905316640383462.f2, A053666.P5884905316640383462.f1, A053666.P5884905316640383462.a, A065073, A065073.P8599182111085404624.a, A007504, A007504.P14310834286015847203.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, A014284, A014284.P18183547548072881472.a]

end A255005

/-! ## A255005.P12967022083058772513

`A000040(n+1)+A053666(n+1)-A068395(n+1)`
-/

namespace A255005.P12967022083058772513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A053666 (n + 1) - A068395 (n + 1))

end

end A255005.P12967022083058772513

namespace A255005

/-- `A000040(n+1)+A053666(n+1)-A068395(n+1)` -/
def P12967022083058772513.Spec : Prop :=
  ∀ n, P12967022083058772513.a n = A255005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12967022083058772513.correct : P12967022083058772513.Spec := by
  intro n
  simp only [A255005, Nat.add_sub_cancel, A255005.P12967022083058772513.a, A255005.P10936210896201179594.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007605, A007605.P14521423581831153617.a, A053666, A053666.P5884905316640383462.f2, A053666.P5884905316640383462.f1, A053666.P5884905316640383462.a, A068395, A068395.P13008118586817300563.a, A007504, A007504.P14310834286015847203.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A014284, A014284.P18183547548072881472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255005

/-! ## A255005.P16365651988185195788

`A053666(n+1)+A007953(n+1)+A239324(n)-A239324(n+1)`
-/

namespace A255005.P16365651988185195788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053666 (n + 1) + (A007953 (n + 1) + (A239324 n - A239324 (n + 1)))

end

end A255005.P16365651988185195788

namespace A255005

/-- `A053666(n+1)+A007953(n+1)+A239324(n)-A239324(n+1)` -/
def P16365651988185195788.Spec : Prop :=
  ∀ n, P16365651988185195788.a n = A255005 (n + 1)

end A255005

/-! ## A255005.P18415117610672367620

`A061762(eq[1, ∑{e}[n, #]])`
-/

namespace A255005.P18415117610672367620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061762 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A255005.P18415117610672367620

namespace A255005

/-- `A061762(eq[1, ∑{e}[n, #]])` -/
def P18415117610672367620.Spec : Prop :=
  ∀ n, P18415117610672367620.a n = A255005 (n + 1)

end A255005

/-! ## A255005.P8505013909018638432

`A007954(A000040(n+1))+A007605(n+1)`
-/

namespace A255005.P8505013909018638432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007954 (A000040 (n + 1)).toNat + A007605 (n + 1)

end

end A255005.P8505013909018638432

namespace A255005

/-- `A007954(A000040(n+1))+A007605(n+1)` -/
def P8505013909018638432.Spec : Prop :=
  ∀ n, P8505013909018638432.a n = A255005 (n + 1)

end A255005

/-!
# A255006: a(n) is the numerator of polygamma(2n+1, 1) / Pi^(2n+2).

The programs for A255006, there is no canonical definition to state claims against.
-/

/-! ## A255006.P12733558256063055893

`A011782(n)*A087258(A002105(n+1))`
-/

namespace A255006.P12733558256063055893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A087258 (A002105 (n + 1)).toNat

end

end A255006.P12733558256063055893

/-! ## A255006.P12112660239779962362

`gcd(A003722(A060074(n)), A009123(2*n))`
-/

namespace A255006.P12112660239779962362
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003722 (A060074 n).toNat) (A009123 (2 * n))

end

end A255006.P12112660239779962362

/-!
# A255007: a(n) is the denominator of polygamma(2n+1, 1) / Pi^(2n+2).

The programs for A255007, there is no canonical definition to state claims against.
-/

/-! ## A255007.P5537493073739749817

`A036283(n+1)/A006519(A103517(n))`
-/

namespace A255007.P5537493073739749817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036283 (n + 1) : ℚ) / (A006519 (A103517 n).toNat : ℚ)

end

end A255007.P5537493073739749817

/-! ## A255007.P6101507805231388872

`A036283(n+1)/gcd(A000302(n), A036283(n+1))`
-/

namespace A255007.P6101507805231388872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036283 (n + 1) : ℚ) / (Int.gcd (A000302 n) (A036283 (n + 1)) : ℚ)

end

end A255007.P6101507805231388872

/-! ## A255007.P17684436108571109080

`A036283(n+1)/A237425(2*n+1)`
-/

namespace A255007.P17684436108571109080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036283 (n + 1) : ℚ) / (A237425 (2 * n + 1) : ℚ)

end

end A255007.P17684436108571109080

/-! ## A255007.P3271988765379509993

`ceil(acot(n))*A000265(A006953(n+1))`
-/

namespace A255007.P3271988765379509993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (n : ℝ)⌉ * A000265 (A006953 (n + 1)).toNat

end

end A255007.P3271988765379509993

/-! ## A255007.P16228237012808829229

`A000265(A006953(n+1))*A141044(n+1)`
-/

namespace A255007.P16228237012808829229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A006953 (n + 1)).toNat * A141044 (n + 1)

end

end A255007.P16228237012808829229

/-!
# A255009: Array T(n,k) read by ascending antidiagonals, where T(n,k) is the denominator of polygamma(n, 1) - polygamma(n, k).

The programs for A255009, there is no canonical definition to state claims against.
-/

/-! ## A255009.P12543140656311457144

`A038388(A233543(n)^A097805(n))`
-/

namespace A255009.P12543140656311457144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038388 (SequenceMachineLib.roundAway ((A233543 n : ℚ) ^ (A097805 n : ℤ))).toNat

end

end A255009.P12543140656311457144

/-! ## A255009.P14501837314007380876

`A007948(A233543(n)^A060637(n))`
-/

namespace A255009.P14501837314007380876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (SequenceMachineLib.roundAway ((A233543 n : ℚ) ^ (A060637 n : ℤ))).toNat

end

end A255009.P14501837314007380876

/-!
# A255010: a(n) = A099795(n)^-1 mod prime(n).

The programs for A255010, there is no canonical definition to state claims against.
-/

/-! ## A255010.P16716370819438999070

`A000040(n+1)-A059955(ceil(acot(n)+n))`
-/

namespace A255010.P16716370819438999070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A059955 ⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉.toNat

end

end A255010.P16716370819438999070

/-! ## A255010.P8182858546767951166

`A000040(n+1)-A059955(ceil(2/(n+1)+n))`
-/

namespace A255010.P8182858546767951166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A059955 ⌈2 / (n + 1 : ℚ) + (n : ℚ)⌉.toNat

end

end A255010.P8182858546767951166

/-! ## A255010.P14847085210633668766

`p?[ceil(2/acot(n))]-A099796(n+1)`
-/

namespace A255010.P14847085210633668766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A099796 (n + 1)

end

end A255010.P14847085210633668766

/-! ## A255010.P16365355192411450324

`Δ[A007504(n)]-A099796(n+1)`
-/

namespace A255010.P16365355192411450324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A099796 (n + 1)

end

end A255010.P16365355192411450324

/-! ## A255010.P6264881622413151150

`p?[A001057(n)]-A099796(n+1)`
-/

namespace A255010.P6264881622413151150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A099796 (n + 1)

end

end A255010.P6264881622413151150

/-! ## A255010.P14241342016361359892

`A000040(n+1)-A099796(n+1)`
-/

namespace A255010.P14241342016361359892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A099796 (n + 1)

end

end A255010.P14241342016361359892

/-! ## A255010.P3090681535375148714

`A216884(n+1)-A099796(n+1)`
-/

namespace A255010.P3090681535375148714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216884 (n + 1) - A099796 (n + 1)

end

end A255010.P3090681535375148714

/-! ## A255010.P10309515922247793214

`A216886(n+1)-A099796(n+1)`
-/

namespace A255010.P10309515922247793214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216886 (n + 1) - A099796 (n + 1)

end

end A255010.P10309515922247793214

/-! ## A255010.P7164902628643997518

`record[A006530(n+2)]-A099796(n+1)`
-/

namespace A255010.P7164902628643997518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A099796 (n + 1)

end

end A255010.P7164902628643997518

/-! ## A255010.P403388542957892599

`record[A020639(n+2)]-A099796(n+1)`
-/

namespace A255010.P403388542957892599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A099796 (n + 1)

end

end A255010.P403388542957892599

/-!
# A255011: Number of cells formed by connecting all the 4n points on the perimeter of an n X n square by straight lines; a(0) = 0 by convention.

The programs for A255011, there is no canonical definition to state claims against.
-/

/-! ## A255011.P8145649617389586058

`A331448(n)+1-A331449(n)`
-/

namespace A255011.P8145649617389586058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331448 n + (1 - A331449 n)

end

end A255011.P8145649617389586058

/-! ## A255011.P6421218724971882203

`1-(A331449(2*n-n)-A331448(n))`
-/

namespace A255011.P6421218724971882203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A331449 (2 * n - n) - A331448 n)

end

end A255011.P6421218724971882203

/-! ## A255011.P7590031923987227460

`A331448(n)-lcm(1-A331449(n), A087960(n))`
-/

namespace A255011.P7590031923987227460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331448 n - (Int.lcm (1 - A331449 n) (A087960 n) : ℤ)

end

end A255011.P7590031923987227460

/-! ## A255011.P13613936421792535853

`A331448(n)+1-(A334690(round(sqrt(n²+1)))+4*n)`
-/

namespace A255011.P13613936421792535853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331448 n + 1 - (A334690 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + (4 * n : ℤ))

end

end A255011.P13613936421792535853

/-! ## A255011.P3826456925545193952

`lcm(A178334(n), A331452(A179865(n+1)))`
-/

namespace A255011.P3826456925545193952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A178334 n) (A331452 (A179865 (n + 1)).toNat)

end

end A255011.P3826456925545193952

/-!
# A255014: Abelian complexity function of the 4-bonacci word (A254990).

The programs for A255014, there is no canonical definition to state claims against.
-/

/-! ## A255014.P9704216954842590724

`A178042(A255445(n+1)%A066207(3*(n+1)))`
-/

namespace A255014.P9704216954842590724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178042 (Int.tmod (A255445 (n + 1)) (A066207 (3 * (n + 1)))).toNat

end

end A255014.P9704216954842590724

/-! ## A255014.P7216434865481369503

`A325272(A265067(floor(n/(xor(n, n+1)+1))+1))+1`
-/

namespace A255014.P7216434865481369503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325272 (A265067 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1).toNat).toNat + 1

end

end A255014.P7216434865481369503

/-! ## A255014.P1849061907145002419

`ceil(log(A176543(3*(n+1)/2^val(n+1, 2))))`
-/

namespace A255014.P1849061907145002419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A176543 (SequenceMachineLib.roundAway (3 * ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)))).toNat : ℝ)⌉

end

end A255014.P1849061907145002419

/-! ## A255014.P10043174929744005059

`A015135(A160239(n+1))`
-/

namespace A255014.P10043174929744005059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015135 (A160239 (n + 1)).toNat

end

end A255014.P10043174929744005059

/-! ## A255014.P4087368801207815113

`A178042(A255445(n+1))`
-/

namespace A255014.P4087368801207815113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178042 (A255445 (n + 1)).toNat

end

end A255014.P4087368801207815113

/-!
# A255015: Number of toroidal n X n binary arrays, allowing rotation of rows and/or columns as well as matrix transposition.

The programs for A255015, there is no canonical definition to state claims against.
-/

/-! ## A255015.P13737396488001350572

`A270428(a(n-1)²)+n` with `a(0)=1`
-/

namespace A255015.P13737396488001350572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A270428 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A255015.P13737396488001350572

/-!
# A255016: Number of toroidal n X n binary arrays, allowing rotation and/or reflection of rows and/or columns as well as matrix transposition.

The programs for A255016, there is no canonical definition to state claims against.
-/

/-! ## A255016.P2139311371232351958

`A049533(∑[floor(n/log2(10))+1]!)`
-/

namespace A255016.P2139311371232351958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.logb 2 (10 : ℝ)⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049533 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A255016.P2139311371232351958

/-!
# A255017: Intersection of A013917 and A071150.

The programs for A255017, there is no canonical definition to state claims against.
-/

/-! ## A255017.P12661532688355712674

`∩[A013917(n+1), A071150(n+1)]`
-/

namespace A255017.P12661532688355712674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255017.P12661532688355712674

/-! ## A255017.P587704885288093960

`∩[A071150(n+1), A228102(n+1)]`
-/

namespace A255017.P587704885288093960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255017.P587704885288093960

/-! ## A255017.P13311727492230256173

`∩[A000040(A013916(n+1)), A071150(n+1)]`
-/

namespace A255017.P13311727492230256173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A013916 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071150 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255017.P13311727492230256173

/-! ## A255017.P12880487736986076545

`∩[A013917(n+1), A065091(A071149(n+1))]`
-/

namespace A255017.P12880487736986076545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A071149 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255017.P12880487736986076545

/-! ## A255017.P18124171505384293911

`∩[A071150(n+1), A000040(A280536(n+1))]`
-/

namespace A255017.P18124171505384293911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071150 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A280536 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255017.P18124171505384293911

/-!
# A255019: Number of (n+2)X(n+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255019, there is no canonical definition to state claims against.
-/

/-! ## A255019.P11209984406026726064

`A255027(∑[4*n]+1)`
-/

namespace A255019.P11209984406026726064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255019.P11209984406026726064

/-! ## A255019.P11832112581526902363

`record[A255027(Δ[A235355(n)])]`
-/

namespace A255019.P11832112581526902363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255019.P11832112581526902363

/-! ## A255019.P6055118104738995985

`record[root(A255027(n+1), A143182(n))]`
-/

namespace A255019.P6055118104738995985
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A255027 (n + 1) : ℝ) ^ (1 / (A143182 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255019.P6055118104738995985

/-! ## A255019.P9572854316716229126

`record[gcd(A003987(n), A255027(n+1))]`
-/

namespace A255019.P9572854316716229126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A255027 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255019.P9572854316716229126

/-! ## A255019.P8377126850215014193

`A252335(n+1)/2`
-/

namespace A255019.P8377126850215014193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252335 (n + 1) : ℚ) / 2

end

end A255019.P8377126850215014193

/-!
# A255020: Number of (n+2) X (1+2) 0..1 arrays with no 3 x 3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255020, the canonical program `A255020.P17099251079650048959` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255020 has offset 1).

The definition of A255020 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 288 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255020.P17099251079650048959

`ogf((26+28x+63x^2+74x^3+66x^4+34x^5+4x^6)/(1-x-3x^3-4x^4-4x^5-2x^6))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255020

/-- `ogf((26+28x+63x^2+74x^3+66x^4+34x^5+4x^6)/(1-x-3x^3-4x^4-4x^5-2x^6))` -/
def P17099251079650048959.Spec : Prop :=
  ∀ n, P17099251079650048959.a n = A255020 (n + 1)

theorem P17099251079650048959.correct : P17099251079650048959.Spec := by
  intro n
  simp only [A255020, Nat.add_sub_cancel]

end A255020

/-! ## A255020.P17896470442464821716

`A252336(n+1)/2`
-/

namespace A255020.P17896470442464821716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252336 (n + 1) : ℚ) / 2

end

end A255020.P17896470442464821716

namespace A255020

/-- `A252336(n+1)/2` -/
def P17896470442464821716.Spec : Prop :=
  ∀ n, P17896470442464821716.a n = (A255020 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17896470442464821716.correct : P17896470442464821716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255020, Nat.add_sub_cancel, A255020.P17896470442464821716.a, A255020.P17099251079650048959.a, A252336, A252336.P3933143258631784290.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [26, 28, 63, 74, 66, 34, 4] [1, -1, 0, -3, -4, -4, -2] [1] [1, -1, 0, -3, -4, -4, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [52, 56, 126, 148, 132, 68, 8] [1, -1, 0, -3, -4, -4, -2] [1] [1, -1, 0, -3, -4, -4, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A255020

/-! ## A255020.P3930238408949709455

`record[A252336(A152271(n))/2]`
-/

namespace A255020.P3930238408949709455
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252336 (A152271 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255020.P3930238408949709455

namespace A255020

/-- `record[A252336(A152271(n))/2]` -/
def P3930238408949709455.Spec : Prop :=
  ∀ n, P3930238408949709455.a n = (A255020 (n + 1) : ℚ)

end A255020

/-! ## A255020.P14861075536749258439

`record[A252336(A134478(n))/2]`
-/

namespace A255020.P14861075536749258439
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252336 (A134478 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255020.P14861075536749258439

namespace A255020

/-- `record[A252336(A134478(n))/2]` -/
def P14861075536749258439.Spec : Prop :=
  ∀ n, P14861075536749258439.a n = (A255020 (n + 1) : ℚ)

end A255020

/-! ## A255020.P123290777863111098

`record[A252336(A143182(n))/2]`
-/

namespace A255020.P123290777863111098
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252336 (A143182 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255020.P123290777863111098

namespace A255020

/-- `record[A252336(A143182(n))/2]` -/
def P123290777863111098.Spec : Prop :=
  ∀ n, P123290777863111098.a n = (A255020 (n + 1) : ℚ)

end A255020

/-!
# A255021: Number of (n+2) X (2+2) 0..1 arrays with no 3 x 3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255021, the canonical program `A255021.P7310254115364207117` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255021 has offset 1).

The definition of A255021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 224 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255021.P7310254115364207117

`ogf((54+80x+163x^2+124x^3+10x^4-73x^5-68x^6-31x^7-2x^8)/(1-x-2x^2-6x^3-5x^4-x^5+2x^6+2x^7+x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255021

/-- `ogf((54+80x+163x^2+124x^3+10x^4-73x^5-68x^6-31x^7-2x^8)/(1-x-2x^2-6x^3-5x^4-x^5+2x^6+2x^7+x^8))` -/
def P7310254115364207117.Spec : Prop :=
  ∀ n, P7310254115364207117.a n = A255021 (n + 1)

theorem P7310254115364207117.correct : P7310254115364207117.Spec := by
  intro n
  simp only [A255021, Nat.add_sub_cancel]

end A255021

/-! ## A255021.P5693783671754784287

`A252337(n+1)/2`
-/

namespace A255021.P5693783671754784287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252337 (n + 1) : ℚ) / 2

end

end A255021.P5693783671754784287

namespace A255021

/-- `A252337(n+1)/2` -/
def P5693783671754784287.Spec : Prop :=
  ∀ n, P5693783671754784287.a n = (A255021 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5693783671754784287.correct : P5693783671754784287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255021] [A255021.P5693783671754784287.a, A255021.P7310254115364207117.a] [A252337, A252337.P2918130458097700704.a]

end A255021

/-! ## A255021.P6559807439306603916

`record[A252337(A134478(n))/2]`
-/

namespace A255021.P6559807439306603916
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252337 (A134478 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255021.P6559807439306603916

namespace A255021

/-- `record[A252337(A134478(n))/2]` -/
def P6559807439306603916.Spec : Prop :=
  ∀ n, P6559807439306603916.a n = (A255021 (n + 1) : ℚ)

end A255021

/-! ## A255021.P490906674971605883

`A252263(n+1)-A252363(n+1)/2`
-/

namespace A255021.P490906674971605883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252263 (n + 1) : ℚ) - (A252363 (n + 1) : ℚ) / 2

end

end A255021.P490906674971605883

namespace A255021

/-- `A252263(n+1)-A252363(n+1)/2` -/
def P490906674971605883.Spec : Prop :=
  ∀ n, P490906674971605883.a n = (A255021 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P490906674971605883.correct : P490906674971605883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255021, Nat.add_sub_cancel, A255021.P490906674971605883.a, A255021.P7310254115364207117.a, A252263, A252263.P13841070271670128210.a, A252363, A252363.P8527789922787663818.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [54, 80, 163, 124, 10, -73, -68, -31, -2] [1, -1, -2, -6, -5, -1, 2, 2, 1] [1] [1, -1, -2, -6, -5, -1, 2, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [152, 124, 254, 40, -124, -170, -72, -2, 32] [1, -1, -2, -6, -5, -1, 2, 2, 1] [1] [1, -1, -2, -6, -5, -1, 2, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [130, 142, 290, 144, -52, -158, -104, -32, 14] [1, -1, -2, -6, -5, -1, 2, 2, 1] [1] [1, -1, -2, -6, -5, -1, 2, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A255021

/-! ## A255021.P6575048070365832946

`record[A252337(A143182(n))/2]`
-/

namespace A255021.P6575048070365832946
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252337 (A143182 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255021.P6575048070365832946

namespace A255021

/-- `record[A252337(A143182(n))/2]` -/
def P6575048070365832946.Spec : Prop :=
  ∀ n, P6575048070365832946.a n = (A255021 (n + 1) : ℚ)

end A255021

/-!
# A255022: Number of (n+2)X(3+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255022, there is no canonical definition to state claims against.
-/

/-! ## A255022.P12227809645755781991

`A252338(n+1)/2`
-/

namespace A255022.P12227809645755781991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252338 (n + 1) : ℚ) / 2

end

end A255022.P12227809645755781991

/-! ## A255022.P5247957884850438151

`record[A252338(A134478(n))/2]`
-/

namespace A255022.P5247957884850438151
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252338 (A134478 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255022.P5247957884850438151

/-! ## A255022.P16544327399951546605

`A255027(∑[n+2]+4)`
-/

namespace A255022.P16544327399951546605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255022.P16544327399951546605

/-!
# A255023: Number of (n+2)X(4+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255023, there is no canonical definition to state claims against.
-/

/-! ## A255023.P5223534455812584939

`A252339(n+1)/2`
-/

namespace A255023.P5223534455812584939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252339 (n + 1) : ℚ) / 2

end

end A255023.P5223534455812584939

/-! ## A255023.P4535751793746974928

`A255027(A374004(n+1))`
-/

namespace A255023.P4535751793746974928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A374004 (n + 1)).toNat

end

end A255023.P4535751793746974928

/-! ## A255023.P3071137146856358776

`A255027(A141214(n+1))`
-/

namespace A255023.P3071137146856358776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A141214 (n + 1)).toNat

end

end A255023.P3071137146856358776

/-!
# A255024: Number of (n+2)X(5+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255024, there is no canonical definition to state claims against.
-/

/-! ## A255024.P10424145161749151249

`A252340(n+1)/2`
-/

namespace A255024.P10424145161749151249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252340 (n + 1) : ℚ) / 2

end

end A255024.P10424145161749151249

/-! ## A255024.P11163635489944307337

`A255027(A374005(n+1))`
-/

namespace A255024.P11163635489944307337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A374005 (n + 1)).toNat

end

end A255024.P11163635489944307337

/-! ## A255024.P5965976007067799954

`record[A255027(A167499(A162330(n+1)))]`
-/

namespace A255024.P5965976007067799954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A167499 (A162330 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255024.P5965976007067799954

/-! ## A255024.P5682931737692881040

`A255027(Δ[A264443(n)])`
-/

namespace A255024.P5682931737692881040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (f1 (n + 1) - f1 n).toNat

end

end A255024.P5682931737692881040

/-!
# A255025: Number of (n+2)X(6+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255025, there is no canonical definition to state claims against.
-/

/-! ## A255025.P8712341432674671316

`A252341(1+n)/2`
-/

namespace A255025.P8712341432674671316
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252341 (1 + n) : ℚ) / 2

end

end A255025.P8712341432674671316

/-! ## A255025.P18069593764115124953

`record[A252341(A134478(n))/2]`
-/

namespace A255025.P18069593764115124953
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252341 (A134478 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255025.P18069593764115124953

/-! ## A255025.P9502822088355336583

`A255027(A374007(n+1))`
-/

namespace A255025.P9502822088355336583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A374007 (n + 1)).toNat

end

end A255025.P9502822088355336583

/-!
# A255026: Number of (n+2)X(7+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255026, there is no canonical definition to state claims against.
-/

/-! ## A255026.P16992277528422987112

`A252342(1+n)/2`
-/

namespace A255026.P16992277528422987112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252342 (1 + n) : ℚ) / 2

end

end A255026.P16992277528422987112

/-! ## A255026.P15016283641255600320

`A255027(A374008(n+1))`
-/

namespace A255026.P15016283641255600320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255027 (A374008 (n + 1)).toNat

end

end A255026.P15016283641255600320

/-!
# A255027: T(n,k)=Number of (n+2)X(k+2) 0..1 arrays with no 3x3 subblock diagonal sum 0 or 1 and no antidiagonal sum 0 or 1 and no row sum 0 or 1 and no column sum 0 or 1.

The programs for A255027, there is no canonical definition to state claims against.
-/

/-! ## A255027.P12972477152358511174

`A252343(n+1)/2`
-/

namespace A255027.P12972477152358511174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252343 (n + 1) : ℚ) / 2

end

end A255027.P12972477152358511174

/-! ## A255027.P5692251927632789692

`A014682(A252343(n+1))`
-/

namespace A255027.P5692251927632789692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A252343 (n + 1)).toNat

end

end A255027.P5692251927632789692

/-! ## A255027.P7840882606510097722

`A001281(A252343(n+1))`
-/

namespace A255027.P7840882606510097722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A252343 (n + 1)).toNat

end

end A255027.P7840882606510097722

/-!
# A255028: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255028, there is no canonical definition to state claims against.
-/

/-! ## A255028.P6015381205268275572

`A255036(∑[4*n]+1)`
-/

namespace A255028.P6015381205268275572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255028.P6015381205268275572

/-! ## A255028.P1297551348048462570

`record[gcd(A114327(n), A255036(n+1))]`
-/

namespace A255028.P1297551348048462570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A255036 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255028.P1297551348048462570

/-!
# A255029: Number of (n+2)X(1+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255029, there is no canonical definition to state claims against.
-/

/-! ## A255029.P6490308072856584168

`A255036(1+∑[n])`
-/

namespace A255029.P6490308072856584168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255029.P6490308072856584168

/-! ## A255029.P7161953641000646713

`record[A255036(1+n)]`
-/

namespace A255029.P7161953641000646713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255029.P7161953641000646713

/-! ## A255029.P15357679114169496633

`A256954(∑[n+1])`
-/

namespace A255029.P15357679114169496633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256954 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255029.P15357679114169496633

/-!
# A255030: Number of (n+2) X (2+2) 0..1 arrays with every 3 X 3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255030, there is no canonical definition to state claims against.
-/

/-! ## A255030.P11465922952849455510

`A255036(∑[n+2])`
-/

namespace A255030.P11465922952849455510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255030.P11465922952849455510

/-! ## A255030.P14390495982480016435

`record[A255036(A000096(A331742(n)))]`
-/

namespace A255030.P14390495982480016435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A331742 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P14390495982480016435

/-! ## A255030.P17160387866682497682

`record[A255036(A000096(A002260(n+1)))]`
-/

namespace A255030.P17160387866682497682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P17160387866682497682

/-! ## A255030.P4276692709959137410

`record[A255036(A000096(A003963(n+1)))]`
-/

namespace A255030.P4276692709959137410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P4276692709959137410

/-! ## A255030.P2143926575080392441

`record[A255036(A000096(A032742(n+1)))]`
-/

namespace A255030.P2143926575080392441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A032742 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P2143926575080392441

/-! ## A255030.P3343440374490414241

`record[A255036(A000096(A138528(n+1)))]`
-/

namespace A255030.P3343440374490414241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A138528 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P3343440374490414241

/-! ## A255030.P4292337690482184276

`record[A255036(A000096(A265110(n+1)))]`
-/

namespace A255030.P4292337690482184276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A000096 (A265110 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255030.P4292337690482184276

/-!
# A255031: Number of (n+2)X(3+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255031, there is no canonical definition to state claims against.
-/

/-! ## A255031.P11222181783278627794

`A255036(∑[n+3]+1)`
-/

namespace A255031.P11222181783278627794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255031.P11222181783278627794

/-!
# A255032: Number of (n+2)X(4+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255032, there is no canonical definition to state claims against.
-/

/-! ## A255032.P2366685053995723528

`A255036(∑[n+4]+3)`
-/

namespace A255032.P2366685053995723528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A255032.P2366685053995723528

/-!
# A255033: Number of (n+2)X(5+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255033, there is no canonical definition to state claims against.
-/

/-! ## A255033.P7923686969019015546

`A255036(∑[n+5]+6)`
-/

namespace A255033.P7923686969019015546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A255033.P7923686969019015546

/-! ## A255033.P12563316490832857522

`1/A255036(eq[4, A025581(n)]+1)^-1`
-/

namespace A255033.P12563316490832857522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A255036 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) : ℚ) ^ (-1 : ℤ)

end

end A255033.P12563316490832857522

/-!
# A255034: Number of (n+2)X(6+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255034, there is no canonical definition to state claims against.
-/

/-! ## A255034.P14635885508187592148

`A255036((n+4)²-∑[n+1]+1)`
-/

namespace A255034.P14635885508187592148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (((n + 4) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 1).toNat

end

end A255034.P14635885508187592148

/-!
# A255035: Number of (n+2)X(7+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255035, there is no canonical definition to state claims against.
-/

/-! ## A255035.P13778175520280118628

`A255036(A055999(n+4))`
-/

namespace A255035.P13778175520280118628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A055999 (n + 4)).toNat

end

end A255035.P13778175520280118628

/-!
# A255037: Number of (2+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255037, there is no canonical definition to state claims against.
-/

/-! ## A255037.P7321420545608770914

`A255036(∑[n+1]+2)`
-/

namespace A255037.P7321420545608770914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255037.P7321420545608770914

/-! ## A255037.P17542706251221098965

`record[gcd(A002262(n), A255036(n+2))]`
-/

namespace A255037.P17542706251221098965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255036 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255037.P17542706251221098965

/-!
# A255038: Number of (3+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255038, there is no canonical definition to state claims against.
-/

/-! ## A255038.P3977260465496354036

`A255036(∑[n+2]+4)`
-/

namespace A255038.P3977260465496354036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255038.P3977260465496354036

/-! ## A255038.P3593773303709538577

`record[A255036(9-∑[3-n])]`
-/

namespace A255038.P3593773303709538577
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (9 - ∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255038.P3593773303709538577

/-!
# A255039: Number of (4+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255039, there is no canonical definition to state claims against.
-/

/-! ## A255039.P15618329828212872167

`A255036(∑[n+3]+7)`
-/

namespace A255039.P15618329828212872167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A255039.P15618329828212872167

/-!
# A255040: Number of (5+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255040, there is no canonical definition to state claims against.
-/

/-! ## A255040.P15666168437023413655

`A255036(∑[n+4]+11)`
-/

namespace A255040.P15666168437023413655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A255040.P15666168437023413655

/-!
# A255041: Number of (6+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255041, there is no canonical definition to state claims against.
-/

/-! ## A255041.P13106649862401075606

`A255036(A056115(n)+21)`
-/

namespace A255041.P13106649862401075606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A056115 n + 21).toNat

end

end A255041.P13106649862401075606

/-!
# A255042: Number of (7+2)X(n+2) 0..1 arrays with every 3X3 subblock sum of the two sums of the central row and central column minus the two minimums of the diagonal and antidiagonal nondecreasing horizontally, vertically and ne-to-sw antidiagonally.

The programs for A255042, there is no canonical definition to state claims against.
-/

/-! ## A255042.P359471464150751007

`A255036(A167487(n+5))`
-/

namespace A255042.P359471464150751007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255036 (A167487 (n + 5)).toNat

end

end A255042.P359471464150751007

/-!
# A255043: a(n) = (5*9^n - 1)/2.

The programs for A255043, the canonical program `A255043.P11816968028690220401` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255043 has offset 0).

The definition of A255043 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*9^n-1)/2` (program `A255043.P8287702117058467559`, by `A255043.P8287702117058467559.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A255043.P18355720271944064066

`ogf((2+2x)/(1-10x+9x^2))`
-/

namespace A255043.P18355720271944064066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2] [1, -10, 9] n

end

end A255043.P18355720271944064066

namespace A255043

/-- `ogf((2+2x)/(1-10x+9x^2))` -/
def P18355720271944064066.Spec : Prop :=
  ∀ n, P18355720271944064066.a n = A255043 n

/-- Found by the tactic `generating_function`. -/
theorem P18355720271944064066.correct : P18355720271944064066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255043, Nat.add_sub_cancel, A255043.P18355720271944064066.a, A255043.P11816968028690220401.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255043

/-! ## A255043.P8287702117058467559

`(5*9^n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255043.P8287702117058467559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ n : ℤ) - 1 : ℚ) / 2

end

end A255043.P8287702117058467559

namespace A255043

/-- `(5*9^n-1)/2` -/
def P8287702117058467559.Spec : Prop :=
  ∀ n, P8287702117058467559.a n = (A255043 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8287702117058467559.correct : P8287702117058467559.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A255043, Nat.add_sub_cancel, A255043.P8287702117058467559.a, A255043.P11816968028690220401.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A255043, Nat.add_sub_cancel, A255043.P8287702117058467559.a, A255043.P11816968028690220401.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A255043

/-! ## A255043.P11816968028690220401

`10*a(n-1)-9*a(n-2)` with `a(0)=2, a(1)=22`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255043

/-- `10*a(n-1)-9*a(n-2)` -/
def P11816968028690220401.Spec : Prop :=
  ∀ n, P11816968028690220401.a n = A255043 n

theorem P11816968028690220401.correct : P11816968028690220401.Spec := by
  intro n
  simp only [A255043]

end A255043

/-! ## A255043.P15252058042268016570

`2*A138894(n)`
-/

namespace A255043.P15252058042268016570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A138894 n

end

end A255043.P15252058042268016570

namespace A255043

/-- `2*A138894(n)` -/
def P15252058042268016570.Spec : Prop :=
  ∀ n, P15252058042268016570.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15252058042268016570.correct : P15252058042268016570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P15252058042268016570.a, A255043.P11816968028690220401.a] [A138894, A138894.P12448390314756401407.a]

end A255043

/-! ## A255043.P9897959265277921338

`record[lcm(9, T(n-1,k))+4]` with `a(0)=2`
-/

namespace A255043.P9897959265277921338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  Nat.lcm 9 (SequenceMachineLib.triUp f1 n) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255043.P9897959265277921338

namespace A255043

/-- `record[lcm(9, T(n-1,k))+4]` -/
def P9897959265277921338.Spec : Prop :=
  ∀ n, (P9897959265277921338.a n : ℤ) = A255043 n

end A255043

/-! ## A255043.P3437288836934020046

`4+9*a(n-1)` with `a(0)=2`
-/

namespace A255043.P3437288836934020046
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  4 + 9 * a (n - 1)

end

end A255043.P3437288836934020046

namespace A255043

/-- `4+9*a(n-1)` -/
def P3437288836934020046.Spec : Prop :=
  ∀ n, (P3437288836934020046.a n : ℤ) = A255043 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3437288836934020046.correct : P3437288836934020046.Spec := by
  sequence_tactic Tactics.keepers_merged [A255043] [A255043.P3437288836934020046.a, A255043.P11816968028690220401.a] []

end A255043

/-! ## A255043.P18162424964987194847

`∑[9*a(n-1)]` with `a(0)=2, a(1)=20`
-/

namespace A255043.P18162424964987194847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 20] fun n f1 =>
  9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255043.P18162424964987194847

namespace A255043

/-- `∑[9*a(n-1)]` -/
def P18162424964987194847.Spec : Prop :=
  ∀ n, (P18162424964987194847.a n : ℤ) = A255043 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18162424964987194847.correct : P18162424964987194847.Spec := by
  sequence_tactic Tactics.keepers_merged [A255043] [A255043.P18162424964987194847.f1, A255043.P18162424964987194847.a, A255043.P11816968028690220401.a] []

end A255043

/-! ## A255043.P3987269497980595713

`record[-xor(1, 3*a(n-1))]` with `a(0)=2`
-/

namespace A255043.P3987269497980595713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -Int.xor 1 (3 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255043.P3987269497980595713

namespace A255043

/-- `record[-xor(1, 3*a(n-1))]` -/
def P3987269497980595713.Spec : Prop :=
  ∀ n, P3987269497980595713.a n = A255043 n

end A255043

/-! ## A255043.P15852537264784535220

`a(n-1)/(1/3)²+4` with `a(0)=2`
-/

namespace A255043.P15852537264784535220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 + 4

end

end A255043.P15852537264784535220

namespace A255043

/-- `a(n-1)/(1/3)²+4` -/
def P15852537264784535220.Spec : Prop :=
  ∀ n, P15852537264784535220.a n = (A255043 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15852537264784535220.correct : P15852537264784535220.Spec := by
  sequence_tactic Tactics.offset_window_closers [A255043] [A255043.P15852537264784535220.a, A255043.P11816968028690220401.a] []

end A255043

/-! ## A255043.P13976887426631025419

`4-(a(n-1)-10*a(n-1))` with `a(0)=2`
-/

namespace A255043.P13976887426631025419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  4 - (a (n - 1) - 10 * a (n - 1))

end

end A255043.P13976887426631025419

namespace A255043

/-- `4-(a(n-1)-10*a(n-1))` -/
def P13976887426631025419.Spec : Prop :=
  ∀ n, P13976887426631025419.a n = A255043 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13976887426631025419.correct : P13976887426631025419.Spec := by
  sequence_tactic Tactics.keepers_merged [A255043] [A255043.P13976887426631025419.a, A255043.P11816968028690220401.a] []

end A255043

/-! ## A255043.P15213175843482170573

`A135423(n)-1`
-/

namespace A255043.P15213175843482170573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135423 n - 1

end

end A255043.P15213175843482170573

namespace A255043

/-- `A135423(n)-1` -/
def P15213175843482170573.Spec : Prop :=
  ∀ n, P15213175843482170573.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15213175843482170573.correct : P15213175843482170573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P15213175843482170573.a, A255043.P11816968028690220401.a] [A135423, A135423.P2361747265217845887.a]

end A255043

/-! ## A255043.P1196243851271988429

`A060816(Δ[n²])`
-/

namespace A255043.P1196243851271988429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060816 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A255043.P1196243851271988429

namespace A255043

/-- `A060816(Δ[n²])` -/
def P1196243851271988429.Spec : Prop :=
  ∀ n, P1196243851271988429.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1196243851271988429.correct : P1196243851271988429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P1196243851271988429.f1, A255043.P1196243851271988429.a, A255043.P11816968028690220401.a] [A060816, A060816.P7165518551279609164.a]

end A255043

/-! ## A255043.P731659483051889963

`A321573(Δ[n²])`
-/

namespace A255043.P731659483051889963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321573 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A255043.P731659483051889963

namespace A255043

/-- `A321573(Δ[n²])` -/
def P731659483051889963.Spec : Prop :=
  ∀ n, P731659483051889963.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P731659483051889963.correct : P731659483051889963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P731659483051889963.f1, A255043.P731659483051889963.a, A255043.P11816968028690220401.a] [A321573, A321573.P16205666929647914005.a]

end A255043

/-! ## A255043.P5236298978694235671

`A255044(∑[n+3])`
-/

namespace A255043.P5236298978694235671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255044 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255043.P5236298978694235671

namespace A255043

/-- `A255044(∑[n+3])` -/
def P5236298978694235671.Spec : Prop :=
  ∀ n, P5236298978694235671.a n = A255043 n

end A255043

/-! ## A255043.P13693843847470612636

`∑[2*A003952(n)]`
-/

namespace A255043.P13693843847470612636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255043.P13693843847470612636

namespace A255043

/-- `∑[2*A003952(n)]` -/
def P13693843847470612636.Spec : Prop :=
  ∀ n, P13693843847470612636.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13693843847470612636.correct : P13693843847470612636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P13693843847470612636.f1, A255043.P13693843847470612636.a, A255043.P11816968028690220401.a] [A003952, A003952.P12834842180066252462.a]

end A255043

/-! ## A255043.P17176865838450268177

`A134931(2*n)+1`
-/

namespace A255043.P17176865838450268177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134931 (2 * n) + 1

end

end A255043.P17176865838450268177

namespace A255043

/-- `A134931(2*n)+1` -/
def P17176865838450268177.Spec : Prop :=
  ∀ n, P17176865838450268177.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17176865838450268177.correct : P17176865838450268177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P17176865838450268177.a, A255043.P11816968028690220401.a] [A134931, A134931.P9279205162419742414.a]

end A255043

/-! ## A255043.P2420952986068626593

`A137340(2*n)+1`
-/

namespace A255043.P2420952986068626593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137340 (2 * n) + 1

end

end A255043.P2420952986068626593

namespace A255043

/-- `A137340(2*n)+1` -/
def P2420952986068626593.Spec : Prop :=
  ∀ n, P2420952986068626593.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2420952986068626593.correct : P2420952986068626593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P2420952986068626593.a, A255043.P11816968028690220401.a] [A137340, A137340.P8785401060333508904.a]

end A255043

/-! ## A255043.P14843429821934719515

`A096019(2*n)-1`
-/

namespace A255043.P14843429821934719515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096019 (2 * n) - 1

end

end A255043.P14843429821934719515

namespace A255043

/-- `A096019(2*n)-1` -/
def P14843429821934719515.Spec : Prop :=
  ∀ n, P14843429821934719515.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14843429821934719515.correct : P14843429821934719515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P14843429821934719515.a, A255043.P11816968028690220401.a] [A096019, A096019.P2970911028119401743.a]

end A255043

/-! ## A255043.P3852660601496368800

`2*(A137483(n)-1)`
-/

namespace A255043.P3852660601496368800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A137483 n - 1)

end

end A255043.P3852660601496368800

namespace A255043

/-- `2*(A137483(n)-1)` -/
def P3852660601496368800.Spec : Prop :=
  ∀ n, P3852660601496368800.a n = A255043 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3852660601496368800.correct : P3852660601496368800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A255043] [A255043.P3852660601496368800.a, A255043.P11816968028690220401.a] [A137483, A137483.P6023697983420442449.a]

end A255043

/-! ## A255043.P16529804090156579385

`A181655(4*n+1)`
-/

namespace A255043.P16529804090156579385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181655 (4 * n + 1)

end

end A255043.P16529804090156579385

namespace A255043

/-- `A181655(4*n+1)` -/
def P16529804090156579385.Spec : Prop :=
  ∀ n, P16529804090156579385.a n = A255043 n

end A255043

/-!
# A255044: Array A read by upward antidiagonals: A(n,k) = ((2*n+1)*9^k-1)/2, n,k >= 0.

The programs for A255044, the canonical program `A255044.P7703221157625556685` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255044 has offset 0).

The definition of A255044 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255044.P7703221157625556685

`((2*(row(n)-col(n))+1)*9^col(n)-1)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255044

/-- `((2*(row(n)-col(n))+1)*9^col(n)-1)/2` -/
def P7703221157625556685.Spec : Prop :=
  ∀ n, P7703221157625556685.a n = (A255044 n : ℚ)

end A255044

/-!
# A255045: a(n) = (1 + A160552(n))/2.

The programs for A255045, there is no canonical definition to state claims against.
-/

/-! ## A255045.P10017743577353828389

`(1+A160552(n+1))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255045.P10017743577353828389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + A160552 (n + 1) : ℚ) / 2

end

end A255045.P10017743577353828389

/-! ## A255045.P7143544106164371017

`ceil(A160552(1+n)/2)`
-/

namespace A255045.P7143544106164371017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A160552 (1 + n) : ℚ) / 2⌉

end

end A255045.P7143544106164371017

/-! ## A255045.P3525712821621070168

`round(A160552(n+1)/2)`
-/

namespace A255045.P3525712821621070168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A160552 (n + 1) : ℚ) / 2)

end

end A255045.P3525712821621070168

/-! ## A255045.P7666818830627440284

`A162777(n)+2-a(n-1)` with `a(0)=1`
-/

namespace A255045.P7666818830627440284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A162777 n + (2 - a (n - 1))

end

end A255045.P7666818830627440284

/-! ## A255045.P4687612026901734530

`a(n-2)+Δ[A139251(n)/2]` with `a(0)=1, a(1)=1`
-/

namespace A255045.P4687612026901734530
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139251 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + (f1 (n + 1) - f1 n)

end

end A255045.P4687612026901734530

/-! ## A255045.P2850160744030530279

`A139251(n+1)/2+1-a(n-1)` with `a(0)=1`
-/

namespace A255045.P2850160744030530279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A139251 (n + 1) : ℚ) / 2 + (1 - a (n - 1))

end

end A255045.P2850160744030530279

/-! ## A255045.P7700833595027680068

`ceil(Δ[A255747(n)/2])`
-/

namespace A255045.P7700833595027680068
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255747 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A255045.P7700833595027680068

/-! ## A255045.P14760287391686500822

`ceil(A151568(n+1)/4)`
-/

namespace A255045.P14760287391686500822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151568 (n + 1) : ℚ) / 4⌉

end

end A255045.P14760287391686500822

/-! ## A255045.P9950972657254628454

`ceil(A151569(n+1)/6)`
-/

namespace A255045.P9950972657254628454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151569 (n + 1) : ℚ) / 6⌉

end

end A255045.P9950972657254628454

/-! ## A255045.P2868087846294438849

`A255747(n+1)-A152998(n)`
-/

namespace A255045.P2868087846294438849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255747 (n + 1) - A152998 n

end

end A255045.P2868087846294438849

/-! ## A255045.P16115956704255378340

`ceil(A169708(n+1)/8)`
-/

namespace A255045.P16115956704255378340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A169708 (n + 1) : ℚ) / 8⌉

end

end A255045.P16115956704255378340

/-! ## A255045.P11598145725716093428

`ceil(A170903(n+1)/4)`
-/

namespace A255045.P11598145725716093428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A170903 (n + 1) : ℚ) / 4⌉

end

end A255045.P11598145725716093428

/-! ## A255045.P14708492563981695220

`A255046(A053645(n+1))`
-/

namespace A255045.P14708492563981695220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255046 (A053645 (n + 1)).toNat

end

end A255045.P14708492563981695220

/-! ## A255045.P6033298640570076971

`A000463(Δ[A255747(n)])`
-/

namespace A255045.P6033298640570076971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (f1 (n + 1) - f1 n).toNat

end

end A255045.P6033298640570076971

/-! ## A255045.P10841501246842907261

`A001057(Δ[A255747(n)])`
-/

namespace A255045.P10841501246842907261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (f1 (n + 1) - f1 n).toNat

end

end A255045.P10841501246842907261

/-! ## A255045.P6901142534001680543

`A003602(Δ[A255747(n)])`
-/

namespace A255045.P6901142534001680543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (f1 (n + 1) - f1 n).toNat

end

end A255045.P6901142534001680543

/-! ## A255045.P16954993029808961358

`A001281(A160552(n+1)+1)`
-/

namespace A255045.P16954993029808961358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A160552 (n + 1) + 1).toNat

end

end A255045.P16954993029808961358

/-! ## A255045.P7319846760863565104

`A151548(n)-(A160552(n)+A151549(n))`
-/

namespace A255045.P7319846760863565104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151548 n - (A160552 n + A151549 n)

end

end A255045.P7319846760863565104

/-! ## A255045.P17040195675354593428

`A160552(n+1)+A160552(n)-A151549(n)`
-/

namespace A255045.P17040195675354593428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160552 (n + 1) + (A160552 n - A151549 n)

end

end A255045.P17040195675354593428

/-! ## A255045.P8354374664534021978

`A255046(n)-A160552(n)`
-/

namespace A255045.P8354374664534021978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255046 n - A160552 n

end

end A255045.P8354374664534021978

/-!
# A255046: a(n) = (1 + A151548(n))/2.

The programs for A255046, there is no canonical definition to state claims against.
-/

/-! ## A255046.P4643225379763783422

`(1+A151548(n))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255046.P4643225379763783422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + A151548 n : ℚ) / 2

end

end A255046.P4643225379763783422

/-! ## A255046.P13202113545224080820

`A151549(n)+1`
-/

namespace A255046.P13202113545224080820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151549 n + 1

end

end A255046.P13202113545224080820

/-! ## A255046.P7984685153630783657

`ceil(A151548(n)/2)`
-/

namespace A255046.P7984685153630783657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A151548 n : ℚ) / 2⌉

end

end A255046.P7984685153630783657

/-! ## A255046.P18102025066144137347

`round(A151548(2*n-n)/2)`
-/

namespace A255046.P18102025066144137347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A151548 (2 * n - n) : ℚ) / 2)

end

end A255046.P18102025066144137347

/-! ## A255046.P760454199139545732

`A151688(n-1)+1-a(n-1)` with `a(0)=1`
-/

namespace A255046.P760454199139545732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A151688 (n - 1) + 1 - a (n - 1)

end

end A255046.P760454199139545732

/-! ## A255046.P4013903345692577944

`2*A152980(n-1)+1-a(n-1)` with `a(0)=1`
-/

namespace A255046.P4013903345692577944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A152980 (n - 1) + 1 - a (n - 1)

end

end A255046.P4013903345692577944

/-! ## A255046.P7903128090919541544

`floor(A160552(lt[n, 2*and(n, 2*n)]-1)/2)+1`
-/

namespace A255046.P7903128090919541544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.land n (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A160552 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n - 1) : ℚ) / 2⌋ + 1

end

end A255046.P7903128090919541544

/-! ## A255046.P17664642404973878632

`A255045(A206332(n+1))`
-/

namespace A255046.P17664642404973878632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255045 (A206332 (n + 1)).toNat

end

end A255046.P17664642404973878632

/-! ## A255046.P1642978801023344644

`A151548(n)-A151549(n)`
-/

namespace A255046.P1642978801023344644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151548 n - A151549 n

end

end A255046.P1642978801023344644

/-! ## A255046.P12952329985517549682

`A246336(n)-A159793(n)`
-/

namespace A255046.P12952329985517549682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246336 n - A159793 n

end

end A255046.P12952329985517549682

/-! ## A255046.P1031638610521295885

`A255045(n+1)+A160552(n)`
-/

namespace A255046.P1031638610521295885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255045 (n + 1) + A160552 n

end

end A255046.P1031638610521295885

/-! ## A255046.P1899584705303412876

`A255045(n+1)+A151548(n)-A139251(n+1)`
-/

namespace A255046.P1899584705303412876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255045 (n + 1) + (A151548 n - A139251 (n + 1))

end

end A255046.P1899584705303412876

/-! ## A255046.P10570316084738163895

`A000463(A151548(n))`
-/

namespace A255046.P10570316084738163895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A151548 n).toNat

end

end A255046.P10570316084738163895

/-! ## A255046.P8345860081435344425

`A001281(A151548(n)+1)`
-/

namespace A255046.P8345860081435344425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A151548 n + 1).toNat

end

end A255046.P8345860081435344425

/-! ## A255046.P9549436981976730992

`A004525(A151548(n)+1)`
-/

namespace A255046.P9549436981976730992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A151548 n + 1).toNat

end

end A255046.P9549436981976730992

/-! ## A255046.P8765459416622616281

`A004524(A151548(n)+2)`
-/

namespace A255046.P8765459416622616281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A151548 n + 2).toNat

end

end A255046.P8765459416622616281

/-!
# A255047: 1 together with the positive terms of A000225.

The programs for A255047, the canonical program `A255047.P15151361186674472798` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255047 has offset 0).

The definition of A255047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255047.P15151361186674472798

`ogf((1-2x+2x^2)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255047

/-- `ogf((1-2x+2x^2)/(1-3x+2x^2))` -/
def P15151361186674472798.Spec : Prop :=
  ∀ n, P15151361186674472798.a n = A255047 n

theorem P15151361186674472798.correct : P15151361186674472798.Spec := by
  intro n
  simp only [A255047]

end A255047

/-! ## A255047.P13163507632883428523

`or(1, 2^n-1)`
-/

namespace A255047.P13163507632883428523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((2 ^ n : ℤ) - 1)

end

end A255047.P13163507632883428523

namespace A255047

/-- `or(1, 2^n-1)` -/
def P13163507632883428523.Spec : Prop :=
  ∀ n, P13163507632883428523.a n = A255047 n

end A255047

/-! ## A255047.P10118758583110003418

`abs(or(1, -2^n))`
-/

namespace A255047.P10118758583110003418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(2 ^ n : ℤ))|

end

end A255047.P10118758583110003418

namespace A255047

/-- `abs(or(1, -2^n))` -/
def P10118758583110003418.Spec : Prop :=
  ∀ n, P10118758583110003418.a n = A255047 n

end A255047

/-! ## A255047.P10695964221097242145

`-or(1, -2^n)`
-/

namespace A255047.P10695964221097242145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(2 ^ n : ℤ))

end

end A255047.P10695964221097242145

namespace A255047

/-- `-or(1, -2^n)` -/
def P10695964221097242145.Spec : Prop :=
  ∀ n, P10695964221097242145.a n = A255047 n

end A255047

/-! ## A255047.P3578454429842153517

`ceil(abs(2^n-ϕ))`
-/

namespace A255047.P3578454429842153517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(2 ^ n : ℝ) - Real.goldenRatio|⌉

end

end A255047.P3578454429842153517

namespace A255047

/-- `ceil(abs(2^n-ϕ))` -/
def P3578454429842153517.Spec : Prop :=
  ∀ n, P3578454429842153517.a n = A255047 n

end A255047

/-! ## A255047.P10650729982502169186

`max(1, 2^n-1)`
-/

namespace A255047.P10650729982502169186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (1 : ℤ) ((2 ^ n : ℤ) - 1)

end

end A255047.P10650729982502169186

namespace A255047

/-- `max(1, 2^n-1)` -/
def P10650729982502169186.Spec : Prop :=
  ∀ n, P10650729982502169186.a n = A255047 n

/-- Found by the tactic `generating_function`. -/
theorem P10650729982502169186.correct : P10650729982502169186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255047, Nat.add_sub_cancel, A255047.P10650729982502169186.a, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255047

/-! ## A255047.P14178062083914636813

`lcm(2, (-2)^n)-1`
-/

namespace A255047.P14178062083914636813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 ((-2) ^ n) : ℤ) - 1

end

end A255047.P14178062083914636813

namespace A255047

/-- `lcm(2, (-2)^n)-1` -/
def P14178062083914636813.Spec : Prop :=
  ∀ n, P14178062083914636813.a n = A255047 n

end A255047

/-! ## A255047.P16711287589114965424

`2^n-ceil(sin(n)²)`
-/

namespace A255047.P16711287589114965424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A255047.P16711287589114965424

namespace A255047

/-- `2^n-ceil(sin(n)²)` -/
def P16711287589114965424.Spec : Prop :=
  ∀ n, P16711287589114965424.a n = A255047 n

end A255047

/-! ## A255047.P11882601050877219534

`round(2^n-atan(atan(n)))`
-/

namespace A255047.P11882601050877219534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 ^ n : ℝ) - Real.arctan (Real.arctan (n : ℝ)))

end

end A255047.P11882601050877219534

namespace A255047

/-- `round(2^n-atan(atan(n)))` -/
def P11882601050877219534.Spec : Prop :=
  ∀ n, P11882601050877219534.a n = A255047 n

end A255047

/-! ## A255047.P15150489192785840564

`2^n-floor(atan(n+1))`
-/

namespace A255047.P15150489192785840564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ⌊Real.arctan (n + 1 : ℝ)⌋

end

end A255047.P15150489192785840564

namespace A255047

/-- `2^n-floor(atan(n+1))` -/
def P15150489192785840564.Spec : Prop :=
  ∀ n, P15150489192785840564.a n = A255047 n

end A255047

/-! ## A255047.P5163357646998511449

`2^n-(1-floor(acot(n)))`
-/

namespace A255047.P5163357646998511449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (1 - ⌊SequenceMachineLib.acot (n : ℝ)⌋)

end

end A255047.P5163357646998511449

namespace A255047

/-- `2^n-(1-floor(acot(n)))` -/
def P5163357646998511449.Spec : Prop :=
  ∀ n, P5163357646998511449.a n = A255047 n

end A255047

/-! ## A255047.P9638151296483594975

`1+2*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A255047.P9638151296483594975
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + 2 * a (n - 1)

end

end A255047.P9638151296483594975

namespace A255047

/-- `1+2*a(n-1)` -/
def P9638151296483594975.Spec : Prop :=
  ∀ n, (P9638151296483594975.a n : ℤ) = A255047 n

/-- Found by the tactic `generating_function`. -/
theorem P9638151296483594975.correct : P9638151296483594975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255047, Nat.add_sub_cancel, A255047.P9638151296483594975.a, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255047

/-! ## A255047.P4221117899929342122

`xor(1, 2*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A255047.P4221117899929342122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A255047.P4221117899929342122

namespace A255047

/-- `xor(1, 2*a(n-1))` -/
def P4221117899929342122.Spec : Prop :=
  ∀ n, (P4221117899929342122.a n : ℤ) = A255047 n

end A255047

/-! ## A255047.P6914689440426521134

`∑[2*a(n-1)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A255047.P6914689440426521134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255047.P6914689440426521134

namespace A255047

/-- `∑[2*a(n-1)]` -/
def P6914689440426521134.Spec : Prop :=
  ∀ n, (P6914689440426521134.a n : ℤ) = A255047 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6914689440426521134.correct : P6914689440426521134.Spec := by
  sequence_tactic Tactics.keepers_merged [A255047] [A255047.P6914689440426521134.f1, A255047.P6914689440426521134.a, A255047.P15151361186674472798.a] []

end A255047

/-! ## A255047.P16960820118586344763

`2^n-a(n%2)` with `a(0)=1, a(1)=1`
-/

namespace A255047.P16960820118586344763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 ^ n : ℤ) - a (n % 2)

end

end A255047.P16960820118586344763

namespace A255047

/-- `2^n-a(n%2)` -/
def P16960820118586344763.Spec : Prop :=
  ∀ n, P16960820118586344763.a n = A255047 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16960820118586344763.correct : P16960820118586344763.Spec := by
  sequence_tactic Tactics.keepers_merged [A255047] [A255047.P16960820118586344763.a, A255047.P15151361186674472798.a] []

end A255047

/-! ## A255047.P9470983885623867230

`2^n-n²%(n+1)`
-/

namespace A255047.P9470983885623867230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A255047.P9470983885623867230

namespace A255047

/-- `2^n-n²%(n+1)` -/
def P9470983885623867230.Spec : Prop :=
  ∀ n, P9470983885623867230.a n = A255047 n

end A255047

/-! ## A255047.P12500133209824137688

`2^n-a(∑[(-1)^n])` with `a(0)=1`
-/

namespace A255047.P12500133209824137688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) - a (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A255047.P12500133209824137688

namespace A255047

/-- `2^n-a(∑[(-1)^n])` -/
def P12500133209824137688.Spec : Prop :=
  ∀ n, P12500133209824137688.a n = A255047 n

end A255047

/-! ## A255047.P7212704174936109356

`2^n-gcd(2, a(n-1))` with `a(0)=1`
-/

namespace A255047.P7212704174936109356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) - (Int.gcd 2 (a (n - 1)) : ℤ)

end

end A255047.P7212704174936109356

namespace A255047

/-- `2^n-gcd(2, a(n-1))` -/
def P7212704174936109356.Spec : Prop :=
  ∀ n, P7212704174936109356.a n = A255047 n

end A255047

/-! ## A255047.P15331247988899579914

`2^n-and(1, a(n-1))` with `a(0)=1`
-/

namespace A255047.P15331247988899579914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) - Int.land 1 (a (n - 1))

end

end A255047.P15331247988899579914

namespace A255047

/-- `2^n-and(1, a(n-1))` -/
def P15331247988899579914.Spec : Prop :=
  ∀ n, P15331247988899579914.a n = A255047 n

end A255047

/-! ## A255047.P7865485423008896055

`3-2*(1-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A255047.P7865485423008896055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 - 2 * (1 - a (n - 1))

end

end A255047.P7865485423008896055

namespace A255047

/-- `3-2*(1-a(n-1))` -/
def P7865485423008896055.Spec : Prop :=
  ∀ n, P7865485423008896055.a n = A255047 n

/-- Found by the tactic `generating_function`. -/
theorem P7865485423008896055.correct : P7865485423008896055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A255047, Nat.add_sub_cancel, A255047.P7865485423008896055.a, A255047.P15151361186674472798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A255047

/-!
# A255048: Partial sums of A253088.

The programs for A255048, there is no canonical definition to state claims against.
-/

/-! ## A255048.P14065173211517462329

`∑[A253088(n)]`
-/

namespace A255048.P14065173211517462329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255048.P14065173211517462329

/-! ## A255048.P3088106790770132706

`A253088(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A255048.P3088106790770132706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A253088 n + a (A023443 n).toNat

end

end A255048.P3088106790770132706

/-! ## A255048.P8989640426350445272

`A253088(n)+a(abs(A024000(n)))` with `a(0)=1`
-/

namespace A255048.P8989640426350445272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A253088 n + a |A024000 n|.toNat

end

end A255048.P8989640426350445272

/-! ## A255048.P12862485497978510474

`A253088(n)+a(n-A057427(n))` with `a(0)=1`
-/

namespace A255048.P12862485497978510474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A253088 n + a ((n : ℤ) - A057427 n).toNat

end

end A255048.P12862485497978510474

/-! ## A255048.P1851794510186773693

`a(n-1)+A253088(n)+A000007(n)` with `a(0)=1`
-/

namespace A255048.P1851794510186773693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A253088 n + A000007 n)

end

end A255048.P1851794510186773693

/-! ## A255048.P4227507619272909235

`a(n-1)+A178334(n)*A253088(n)` with `a(0)=1`
-/

namespace A255048.P4227507619272909235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A178334 n * A253088 n

end

end A255048.P4227507619272909235

/-! ## A255048.P3139125111797917079

`a(n-1)+A253088(n)%A087348(n+1)` with `a(0)=1`
-/

namespace A255048.P3139125111797917079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A253088 n) (A087348 (n + 1))

end

end A255048.P3139125111797917079

/-!
# A255049: a(n) = 2*A160552(n).

The programs for A255049, there is no canonical definition to state claims against.
-/

/-! ## A255049.P2941455209952558093

`2*A160552(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255049.P2941455209952558093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160552 n

end

end A255049.P2941455209952558093

/-! ## A255049.P15907366113212190629

`floor(A169708(n)/2)`
-/

namespace A255049.P15907366113212190629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A169708 n : ℚ) / 2⌋

end

end A255049.P15907366113212190629

/-! ## A255049.P16934951820722243950

`2*A266529(Δ[n²])`
-/

namespace A255049.P16934951820722243950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A266529 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A255049.P16934951820722243950

/-! ## A255049.P5528680249201710294

`A151568(n)-(-1)^n`
-/

namespace A255049.P5528680249201710294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151568 n - (-1) ^ n

end

end A255049.P5528680249201710294

/-! ## A255049.P8122924060646238848

`2*round(A151569(n)/3)`
-/

namespace A255049.P8122924060646238848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway ((A151569 n : ℚ) / 3)

end

end A255049.P8122924060646238848

/-! ## A255049.P3162496935066945685

`lcm(2, A160552(char[1]+n))`
-/

namespace A255049.P3162496935066945685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A160552 ((if ∃ j, f1 j = n then 1 else 0) + n))

end

end A255049.P3162496935066945685

/-! ## A255049.P1693648436551741497

`2*(A151704(n)-(-1)^n)`
-/

namespace A255049.P1693648436551741497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A151704 n - (-1) ^ n)

end

end A255049.P1693648436551741497

/-! ## A255049.P13756560074267499320

`2*A139251(n)-a(n-1)` with `a(0)=0`
-/

namespace A255049.P13756560074267499320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * A139251 n - a (n - 1)

end

end A255049.P13756560074267499320

/-! ## A255049.P8523434801508718477

`abs(a(n-1)-Δ[A187220(n)])` with `a(0)=0`
-/

namespace A255049.P8523434801508718477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187220 n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  |a (n - 1) - (f1 (n + 1) - f1 n)|

end

end A255049.P8523434801508718477

/-! ## A255049.P8314322087615534354

`A005843(A160552(n))`
-/

namespace A255049.P8314322087615534354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A160552 n).toNat

end

end A255049.P8314322087615534354

/-! ## A255049.P2364747720985651058

`A151569(n)-A151704(n)`
-/

namespace A255049.P2364747720985651058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151569 n - A151704 n

end

end A255049.P2364747720985651058

/-! ## A255049.P935556909848147064

`xor(A010684(n), A151568(n))`
-/

namespace A255049.P935556909848147064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010684 n) (A151568 n)

end

end A255049.P935556909848147064

/-! ## A255049.P12571594353449735572

`Δ[A139250(n)-A160552(n)]`
-/

namespace A255049.P12571594353449735572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139250 n - A160552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255049.P12571594353449735572

/-! ## A255049.P11891499391453541552

`A151548(n)-A160552(n+1)`
-/

namespace A255049.P11891499391453541552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151548 n - A160552 (n + 1)

end

end A255049.P11891499391453541552

/-! ## A255049.P5806594512748936362

`2*(A151569(n)-A151568(n))`
-/

namespace A255049.P5806594512748936362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A151569 n - A151568 n)

end

end A255049.P5806594512748936362

/-! ## A255049.P10440696048640765901

`2*(A151568(n)-A151704(n))`
-/

namespace A255049.P10440696048640765901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A151568 n - A151704 n)

end

end A255049.P10440696048640765901

/-! ## A255049.P3220584381270294306

`2*(A151861(n)-A151859(n))`
-/

namespace A255049.P3220584381270294306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A151861 n - A151859 n)

end

end A255049.P3220584381270294306

/-! ## A255049.P13146109348844709589

`2*(A151865(n)-A151863(n))`
-/

namespace A255049.P13146109348844709589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A151865 n - A151863 n)

end

end A255049.P13146109348844709589

/-! ## A255049.P5866716539341916714

`A139251(n+1)-A160762(n+1)`
-/

namespace A255049.P5866716539341916714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139251 (n + 1) - A160762 (n + 1)

end

end A255049.P5866716539341916714

/-! ## A255049.P17407611162521949860

`A169707(n+1)-A187220(n+1)`
-/

namespace A255049.P17407611162521949860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169707 (n + 1) - A187220 (n + 1)

end

end A255049.P17407611162521949860

/-!
# A255050: G.f.: Product_{j>=1} 1/(1-x^j)^binomial(j+3,3).

The programs for A255050, there is no canonical definition to state claims against.
-/

/-! ## A255050.P2548044601188552074

`record[gcd(A049600(n+9), A075196(n+6))]`
-/

namespace A255050.P2548044601188552074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049600 (n + 9)) (A075196 (n + 6))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255050.P2548044601188552074

/-! ## A255050.P1105055973889045183

`A075196(A055998(n+1))-C(2, n+2)`
-/

namespace A255050.P1105055973889045183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A055998 (n + 1)).toNat - (Nat.choose 2 (n + 2) : ℤ)

end

end A255050.P1105055973889045183

/-! ## A255050.P12863458562295465306

`A075196(A253145(n)+A103517(n))`
-/

namespace A255050.P12863458562295465306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A253145 n + A103517 n).toNat

end

end A255050.P12863458562295465306

/-! ## A255050.P12375235657245991588

`A075196(A055998(n+1))-A000007(n)`
-/

namespace A255050.P12375235657245991588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A055998 (n + 1)).toNat - A000007 n

end

end A255050.P12375235657245991588

/-! ## A255050.P2862020459923420508

`A075196(A055998(n+1))-A036987(2*n)`
-/

namespace A255050.P2862020459923420508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A055998 (n + 1)).toNat - A036987 (2 * n)

end

end A255050.P2862020459923420508

/-! ## A255050.P17522139108138116035

`A075196(A055998(n+1))-A199398(A008574(n))`
-/

namespace A255050.P17522139108138116035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A055998 (n + 1)).toNat - A199398 (A008574 n).toNat

end

end A255050.P17522139108138116035

/-! ## A255050.P5030836645816377865

`A075196(A055998(n+1))-A199398(A022144(n))`
-/

namespace A255050.P5030836645816377865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A055998 (n + 1)).toNat - A199398 (A022144 n).toNat

end

end A255050.P5030836645816377865

/-! ## A255050.P8671251286983336274

`A075196(A055998(n+1))/A014963(A016825(n))`
-/

namespace A255050.P8671251286983336274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075196 (A055998 (n + 1)).toNat : ℚ) / (A014963 (A016825 n).toNat : ℚ)

end

end A255050.P8671251286983336274

/-! ## A255050.P717766346621385423

`A075196(A055998(n+1))/A014963(A017545(n))`
-/

namespace A255050.P717766346621385423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075196 (A055998 (n + 1)).toNat : ℚ) / (A014963 (A017545 n).toNat : ℚ)

end

end A255050.P717766346621385423

/-!
# A255051: a(1)=1, a(n+1) = a(n)/gcd(a(n),n) if this GCD is > 1, else a(n+1) = a(n) + n + 1.

The programs for A255051, the canonical program `A255051.P9234050435951478928` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255051 has offset 1).

The definition of A255051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255051.P9234050435951478928

`ogf((1+3x+6x^2+2x^3-x^4+x^5+2x^6-2x^7)/(1-2x^4+x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255051

/-- `ogf((1+3x+6x^2+2x^3-x^4+x^5+2x^6-2x^7)/(1-2x^4+x^8))` -/
def P9234050435951478928.Spec : Prop :=
  ∀ n, P9234050435951478928.a n = A255051 (n + 1)

theorem P9234050435951478928.correct : P9234050435951478928.Spec := by
  intro n
  simp only [A255051, Nat.add_sub_cancel]

end A255051

/-! ## A255051.P17806579451308869438

`gcd(2*or(3, n), ∑[n+1])`
-/

namespace A255051.P17806579451308869438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * Nat.lor 3 n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A255051.P17806579451308869438

namespace A255051

/-- `gcd(2*or(3, n), ∑[n+1])` -/
def P17806579451308869438.Spec : Prop :=
  ∀ n, (P17806579451308869438.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P17489730003160552276

`gcd(xor(3, n)+n+3, ∑[n+1]²)`
-/

namespace A255051.P17489730003160552276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.xor 3 n + (n + 3)) ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A255051.P17489730003160552276

namespace A255051

/-- `gcd(xor(3, n)+n+3, ∑[n+1]²)` -/
def P17489730003160552276.Spec : Prop :=
  ∀ n, (P17489730003160552276.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P5874004121234115839

`2*or(3, n-1)/a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A255051.P5874004121234115839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * ((Int.lor 3 ((n : ℤ) - 1) : ℚ) / a (n - 2))

end

end A255051.P5874004121234115839

namespace A255051

/-- `2*or(3, n-1)/a(n-2)` -/
def P5874004121234115839.Spec : Prop :=
  ∀ n, P5874004121234115839.a n = (A255051 (n + 1) : ℚ)

end A255051

/-! ## A255051.P18148630481107327486

`(1-xor(3, -n)+n)/a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A255051.P18148630481107327486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (1 - Int.xor 3 (-(n : ℤ)) + (n : ℤ) : ℚ) / a (n - 2)

end

end A255051.P18148630481107327486

namespace A255051

/-- `(1-xor(3, -n)+n)/a(n-2)` -/
def P18148630481107327486.Spec : Prop :=
  ∀ n, P18148630481107327486.a n = (A255051 (n + 1) : ℚ)

end A255051

/-! ## A255051.P1749914172650737998

`gcd(a(n-1)+n+1, and(2, n-1))` with `a(0)=1`
-/

namespace A255051.P1749914172650737998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (a (n - 1) + (n + 1) : ℤ) (Int.land 2 ((n : ℤ) - 1))

end

end A255051.P1749914172650737998

namespace A255051

/-- `gcd(a(n-1)+n+1, and(2, n-1))` -/
def P1749914172650737998.Spec : Prop :=
  ∀ n, (P1749914172650737998.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P24213072799993203

`(1-(xor(3, -n)-n))/a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A255051.P24213072799993203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (1 - (Int.xor 3 (-(n : ℤ)) - (n : ℤ)) : ℚ) / a (n - 2)

end

end A255051.P24213072799993203

namespace A255051

/-- `(1-(xor(3, -n)-n))/a(n-2)` -/
def P24213072799993203.Spec : Prop :=
  ∀ n, P24213072799993203.a n = (A255051 (n + 1) : ℚ)

end A255051

/-! ## A255051.P9910998900210263907

`gcd(a(n-1)+1+n, 2%a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A255051.P9910998900210263907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.gcd (a (n - 1) + 1 + n) (2 % a (n - 2))

end

end A255051.P9910998900210263907

namespace A255051

/-- `gcd(a(n-1)+1+n, 2%a(n-2))` -/
def P9910998900210263907.Spec : Prop :=
  ∀ n, (P9910998900210263907.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P17718659985790806696

`lcm(2, a(n-2)%n+n)/a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A255051.P17718659985790806696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Int.lcm 2 (Int.tmod (SequenceMachineLib.roundAway (a (n - 2))) (n : ℤ) + (n : ℤ)) : ℚ) / a (n - 2)

end

end A255051.P17718659985790806696

namespace A255051

/-- `lcm(2, a(n-2)%n+n)/a(n-2)` -/
def P17718659985790806696.Spec : Prop :=
  ∀ n, P17718659985790806696.a n = (A255051 (n + 1) : ℚ)

end A255051

/-! ## A255051.P4156718989475876688

`gcd(a(n-1)+n+1, 1-gcd(n, a(n-1)))` with `a(0)=1`
-/

namespace A255051.P4156718989475876688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (a (n - 1) + n + 1 : ℤ) (1 - (Nat.gcd n (a (n - 1)) : ℤ))

end

end A255051.P4156718989475876688

namespace A255051

/-- `gcd(a(n-1)+n+1, 1-gcd(n, a(n-1)))` -/
def P4156718989475876688.Spec : Prop :=
  ∀ n, (P4156718989475876688.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P10561618202168772931

`gcd(or(6, n+n), A000217(n+1))`
-/

namespace A255051.P10561618202168772931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.lor 6 (n + n) : ℤ) (A000217 (n + 1))

end

end A255051.P10561618202168772931

namespace A255051

/-- `gcd(or(6, n+n), A000217(n+1))` -/
def P10561618202168772931.Spec : Prop :=
  ∀ n, (P10561618202168772931.a n : ℤ) = A255051 (n + 1)

end A255051

/-! ## A255051.P8481934963283465726

`gcd(∑[n+1], A017137(A002265(n)))`
-/

namespace A255051.P8481934963283465726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A017137 (A002265 n).toNat)

end

end A255051.P8481934963283465726

namespace A255051

/-- `gcd(∑[n+1], A017137(A002265(n)))` -/
def P8481934963283465726.Spec : Prop :=
  ∀ n, (P8481934963283465726.a n : ℤ) = A255051 (n + 1)

end A255051

/-!
# A255052: G.f.: Product_{j>=1} 1/(1-x^j)^binomial(j+4,4).

The programs for A255052, there is no canonical definition to state claims against.
-/

/-! ## A255052.P7281660668601533588

`record[gcd(A049600(n+14), A075196(n+10))]`
-/

namespace A255052.P7281660668601533588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049600 (n + 14)) (A075196 (n + 10))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255052.P7281660668601533588

/-! ## A255052.P44698706786378087

`A075196(A052905(n+1)+1)-A000038(n)`
-/

namespace A255052.P44698706786378087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075196 (A052905 (n + 1) + 1).toNat - A000038 n

end

end A255052.P44698706786378087

/-! ## A255052.P3627694098708007945

`A075196(A052905(n+1)+1)%A074601(n)`
-/

namespace A255052.P3627694098708007945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075196 (A052905 (n + 1) + 1).toNat) (A074601 n)

end

end A255052.P3627694098708007945

/-! ## A255052.P16788696034144366575

`gcd(A123108(2*n)-n, A075196(A052905(n+1)+1))`
-/

namespace A255052.P16788696034144366575
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A123108 (2 * n) - (n : ℤ)) (A075196 (A052905 (n + 1) + 1).toNat)

end

end A255052.P16788696034144366575

/-! ## A255052.P3079885285896647664

`record[gcd(A075196(n+7), A255903(n+11))]`
-/

namespace A255052.P3079885285896647664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A075196 (n + 7)) (A255903 (n + 11))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255052.P3079885285896647664

/-!
# A255053: Least inverse of A255072; a(n) = smallest k such that A255072(k) = n.

The programs for A255053, there is no canonical definition to state claims against.
-/

/-! ## A255053.P1888387603018601426

`a(n-1)+A255054(n-1)` with `a(0)=0`
-/

namespace A255053.P1888387603018601426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A255054 (n - 1)

end

end A255053.P1888387603018601426

/-! ## A255053.P885839782887365330

`A255056(n)-A255123(n)`
-/

namespace A255053.P885839782887365330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255056 n - A255123 n

end

end A255053.P885839782887365330

/-! ## A255053.P3433257342666096743

`∑[A255054(abs(n-1))]-2`
-/

namespace A255053.P3433257342666096743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255054 |(n : ℤ) - 1|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A255053.P3433257342666096743

/-! ## A255053.P7988798851943004299

`A255055(n)+1-A255054(n)`
-/

namespace A255053.P7988798851943004299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255055 n + (1 - A255054 n)

end

end A255053.P7988798851943004299

/-! ## A255053.P6260299488807463063

`A255055(n)-(A255124(n)+A255123(n))`
-/

namespace A255053.P6260299488807463063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255055 n - (A255124 n + A255123 n)

end

end A255053.P6260299488807463063

/-! ## A255053.P13087389496782652455

`∑[A255336(n)]-A255123(n)`
-/

namespace A255053.P13087389496782652455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255336 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A255123 n

end

end A255053.P13087389496782652455

/-! ## A255053.P4805374909807855466

`eq[0, A255327(n)]-A255123(n)`
-/

namespace A255053.P4805374909807855466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255327 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - A255123 n

end

end A255053.P4805374909807855466

/-! ## A255053.P12742459507546658166

`fp[A255072(n)+1]`
-/

namespace A255053.P12742459507546658166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255053.P12742459507546658166

/-!
# A255054: Run lengths in A255072.

The programs for A255054, there is no canonical definition to state claims against.
-/

/-! ## A255054.P9945189370978381930

`1+A255123(n)+A255124(n)`
-/

namespace A255054.P9945189370978381930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A255123 n + A255124 n

end

end A255054.P9945189370978381930

/-! ## A255054.P14468259869196117293

`A255053(n+1)-A255053(n)`
-/

namespace A255054.P14468259869196117293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 (n + 1) - A255053 n

end

end A255054.P14468259869196117293

/-! ## A255054.P18364802154165804826

`Δ[A255053(n)]`
-/

namespace A255054.P18364802154165804826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255054.P18364802154165804826

/-! ## A255054.P14342461472815087154

`Δ[A255056(n)-A255123(n)]`
-/

namespace A255054.P14342461472815087154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255056 n - A255123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255054.P14342461472815087154

/-! ## A255054.P12907578490544756441

`runs[A255072(n)]`
-/

namespace A255054.P12907578490544756441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A255054.P12907578490544756441

/-!
# A255055: Greatest inverse of A255072; a(n) = largest k such that A255072(k) = n.

The programs for A255055, there is no canonical definition to state claims against.
-/

/-! ## A255055.P15921312956725562327

`A255054(n)+a(n-1)` with `a(0)=0`
-/

namespace A255055.P15921312956725562327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A255054 n + a (n - 1)

end

end A255055.P15921312956725562327

/-! ## A255055.P1082600623679203604

`A255056(n)+A255124(n)`
-/

namespace A255055.P1082600623679203604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255056 n + A255124 n

end

end A255055.P1082600623679203604

/-! ## A255055.P3734668400322837125

`A255053(n)+A255054(n)-1`
-/

namespace A255055.P3734668400322837125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 n + A255054 n - 1

end

end A255055.P3734668400322837125

/-! ## A255055.P15920231707130759474

`∑[A255054(n)]-1`
-/

namespace A255055.P15920231707130759474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A255055.P15920231707130759474

/-! ## A255055.P3245157295423073914

`A255053(n+1)-1`
-/

namespace A255055.P3245157295423073914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 (n + 1) - 1

end

end A255055.P3245157295423073914

/-! ## A255055.P13624853033116393227

`Δ[∑[A255053(n)]-n]`
-/

namespace A255055.P13624853033116393227
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255055.P13624853033116393227

/-! ## A255055.P11642465424680534885

`∑[A255054(n)%A005899(n)]`
-/

namespace A255055.P11642465424680534885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255054 n) (A005899 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255055.P11642465424680534885

/-! ## A255055.P8184711492932622903

`A255056(n+1)-(A255123(n+1)+1)`
-/

namespace A255055.P8184711492932622903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255056 (n + 1) - (A255123 (n + 1) + 1)

end

end A255055.P8184711492932622903

/-! ## A255055.P426952259208761465

`A255124(n)+A255123(n)+A255053(n)`
-/

namespace A255055.P426952259208761465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255124 n + A255123 n + A255053 n

end

end A255055.P426952259208761465

/-! ## A255055.P3688051501804768684

`A023443(A255053(n+1))`
-/

namespace A255055.P3688051501804768684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A255053 (n + 1)).toNat

end

end A255055.P3688051501804768684

/-! ## A255055.P4841263839533832661

`fp[A255072(n+1)]`
-/

namespace A255055.P4841263839533832661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255055.P4841263839533832661

/-! ## A255055.P682161486314374117

`fp[A255072(n)]-1`
-/

namespace A255055.P682161486314374117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A255055.P682161486314374117

/-!
# A255056: Trunk of number-of-runs beanstalk: The unique infinite sequence such that a(n-1) = a(n) - number of runs in binary representation of a(n).

The programs for A255056, there is no canonical definition to state claims against.
-/

/-! ## A255056.P4045038518135089475

`2*A255057(n)`
-/

namespace A255056.P4045038518135089475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255057 n

end

end A255056.P4045038518135089475

/-! ## A255056.P3963496681216464044

`A255066(A255122(n))`
-/

namespace A255056.P3963496681216464044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255066 (A255122 n).toNat

end

end A255056.P3963496681216464044

/-! ## A255056.P14155640713186797676

`A255123(n)+A255053(n)`
-/

namespace A255056.P14155640713186797676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255123 n + A255053 n

end

end A255056.P14155640713186797676

/-! ## A255056.P6216630451572200152

`A255055(n)-A255124(n)`
-/

namespace A255056.P6216630451572200152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255055 n - A255124 n

end

end A255056.P6216630451572200152

/-! ## A255056.P15499916550484489125

`A255057(A005843(n)/2)+A255057(n)`
-/

namespace A255056.P15499916550484489125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255057 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A255057 n

end

end A255056.P15499916550484489125

/-! ## A255056.P7923407383394524065

`A255057(A023443(n+1))+A255057(n)`
-/

namespace A255056.P7923407383394524065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255057 (A023443 (n + 1)).toNat + A255057 n

end

end A255056.P7923407383394524065

/-! ## A255056.P6581680309400018217

`∑[A255336(n)]`
-/

namespace A255056.P6581680309400018217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255336 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255056.P6581680309400018217

/-! ## A255056.P8285668814501079485

`∑[2*A255337(n)]`
-/

namespace A255056.P8285668814501079485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255337 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255056.P8285668814501079485

/-! ## A255056.P3701932813144514799

`A255057(n+1)+A255057(n)-A255337(n+1)`
-/

namespace A255056.P3701932813144514799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255057 (n + 1) + (A255057 n - A255337 (n + 1))

end

end A255056.P3701932813144514799

/-! ## A255056.P15674257751603843977

`A255057(n+1)+A255057(n+1)-A255336(n+1)`
-/

namespace A255056.P15674257751603843977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255057 (n + 1) + (A255057 (n + 1) - A255336 (n + 1))

end

end A255056.P15674257751603843977

/-! ## A255056.P13516255567883864962

`A005843(A255057(n))`
-/

namespace A255056.P13516255567883864962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A255057 n).toNat

end

end A255056.P13516255567883864962

/-! ## A255056.P14626177466102191586

`2*eq[1, A255339(n)]`
-/

namespace A255056.P14626177466102191586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255339 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255056.P14626177466102191586

/-! ## A255056.P7844016644776436714

`2*eq[1, Δ[A255338(n)]]`
-/

namespace A255056.P7844016644776436714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255338 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255056.P7844016644776436714

/-! ## A255056.P16844863695715161157

`A236840(A255057(n+1)+A255057(n+1))`
-/

namespace A255056.P16844863695715161157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236840 (A255057 (n + 1) + A255057 (n + 1)).toNat

end

end A255056.P16844863695715161157

/-! ## A255056.P5283782159208491083

`eq[0, A255327(n)]`
-/

namespace A255056.P5283782159208491083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255327 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255056.P5283782159208491083

/-! ## A255056.P15202391505844190550

`∑[A001222(A278532(n))]`
-/

namespace A255056.P15202391505844190550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A278532 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255056.P15202391505844190550

/-! ## A255056.P13438574095912056550

`A255067(A255122(n))+A255057(n)`
-/

namespace A255056.P13438574095912056550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 (A255122 n).toNat + A255057 n

end

end A255056.P13438574095912056550

/-!
# A255057: The trunk of number-of-runs beanstalk, halved: a(n) = A255056(n)/2.

The programs for A255057, there is no canonical definition to state claims against.
-/

/-! ## A255057.P11934704704745180275

`A255056(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255057.P11934704704745180275
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255056 n : ℚ) / 2

end

end A255057.P11934704704745180275

/-! ## A255057.P8877601563616071995

`A255067(A255122(n))`
-/

namespace A255057.P8877601563616071995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 (A255122 n).toNat

end

end A255057.P8877601563616071995

/-! ## A255057.P5271816526494680835

`(A255123(n)+A255053(n))/2`
-/

namespace A255057.P5271816526494680835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255123 n + A255053 n : ℚ) / 2

end

end A255057.P5271816526494680835

/-! ## A255057.P9186629462449283876

`(A255055(n)-A255124(n))/2`
-/

namespace A255057.P9186629462449283876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255055 n - A255124 n : ℚ) / 2

end

end A255057.P9186629462449283876

/-! ## A255057.P7190644876321727990

`∑[A255337(n)]`
-/

namespace A255057.P7190644876321727990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255337 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255057.P7190644876321727990

/-! ## A255057.P15160436386751480267

`∑[A255336(n)/2]`
-/

namespace A255057.P15160436386751480267
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255336 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255057.P15160436386751480267

/-! ## A255057.P1413697730569168832

`∑[A001281(A255336(n))]`
-/

namespace A255057.P1413697730569168832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A255336 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255057.P1413697730569168832

/-! ## A255057.P12962454127123663140

`∑[A004526(A255336(n)+1)]`
-/

namespace A255057.P12962454127123663140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A255336 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255057.P12962454127123663140

/-! ## A255057.P6770456890892241067

`eq[1, A255339(n)]`
-/

namespace A255057.P6770456890892241067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255339 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255057.P6770456890892241067

/-! ## A255057.P692686249407188584

`fp[A255338(n+1)]`
-/

namespace A255057.P692686249407188584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255338 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255057.P692686249407188584

/-! ## A255057.P6904201141866394938

`eq[1, Δ[A255338(n)]]`
-/

namespace A255057.P6904201141866394938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255338 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255057.P6904201141866394938

/-! ## A255057.P11144256404113537855

`A001281(A255056(n))`
-/

namespace A255057.P11144256404113537855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A255056 n).toNat

end

end A255057.P11144256404113537855

/-! ## A255057.P18259585221822228763

`A004526(∑[A255336(n)])`
-/

namespace A255057.P18259585221822228763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255336 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A255057.P18259585221822228763

/-! ## A255057.P9025899068413620798

`A008619(A255056(n)+1)-1`
-/

namespace A255057.P9025899068413620798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A255056 n + 1).toNat - 1

end

end A255057.P9025899068413620798

/-! ## A255057.P17800942628785058083

`A255070(A255056(n+1))`
-/

namespace A255057.P17800942628785058083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255070 (A255056 (n + 1)).toNat

end

end A255057.P17800942628785058083

/-! ## A255057.P5164221668072731470

`eq[0, A255327(2*n)]`
-/

namespace A255057.P5164221668072731470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255327 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255057.P5164221668072731470

/-! ## A255057.P2589943541097125090

`eq[0, A255327(n)]/2`
-/

namespace A255057.P2589943541097125090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255327 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A255057.P2589943541097125090

/-! ## A255057.P3794280381570683189

`∑[A001222(A278532(n))/2]`
-/

namespace A255057.P3794280381570683189
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001222 (A278532 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255057.P3794280381570683189

/-!
# A255058: Branching degree of node n in the trunk of number-of-runs beanstalk: a(n) = A106836(1+A255057(n)).

The programs for A255058, there is no canonical definition to state claims against.
-/

/-! ## A255058.P1190375584178613180

`A106836(1+A255057(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255058.P1190375584178613180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106836 (1 + A255057 n).toNat

end

end A255058.P1190375584178613180

/-!
# A255059: Positions n where A255054(n) is odd.

The programs for A255059, there is no canonical definition to state claims against.
-/

/-! ## A255059.P15540107707455105757

`comp[A255060(1+n)]`
-/

namespace A255059.P15540107707455105757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255060 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A255059.P15540107707455105757

/-! ## A255059.P3447372735856091353

`eq[1, A255054(n)%2]`
-/

namespace A255059.P3447372735856091353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255054 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P3447372735856091353

/-! ## A255059.P9061064626079014302

`eq[0, A007814(A255054(n))]`
-/

namespace A255059.P9061064626079014302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A255054 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P9061064626079014302

/-! ## A255059.P14734814627681226996

`eq[2, A171977(A255054(n)²)]`
-/

namespace A255059.P14734814627681226996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171977 (A255054 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P14734814627681226996

/-! ## A255059.P14540664530519467066

`eq[1, A059841(A255054(n)+1)]`
-/

namespace A255059.P14540664530519467066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A255054 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P14540664530519467066

/-! ## A255059.P14146461123126769153

`eq[2, A020639(A255054(n)+1)]`
-/

namespace A255059.P14146461123126769153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A255054 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P14146461123126769153

/-! ## A255059.P18207627538289167982

`eq[2, A171977(A255054(n)+2)]`
-/

namespace A255059.P18207627538289167982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171977 (A255054 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P18207627538289167982

/-! ## A255059.P146995263790551986

`eq[1, A000007(val(A255054(n), 2))]`
-/

namespace A255059.P146995263790551986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (SequenceMachineLib.valuation (A255054 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255059.P146995263790551986

/-!
# A255060: Positions n where A255054(n) is even.

The programs for A255060, there is no canonical definition to state claims against.
-/

/-! ## A255060.P17247139793913949023

`comp[A255059(n+1)]`
-/

namespace A255060.P17247139793913949023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A255060.P17247139793913949023

/-! ## A255060.P3728611352651427697

`eq[0, A255054(n)%2]`
-/

namespace A255060.P3728611352651427697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255054 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P3728611352651427697

/-! ## A255060.P2560845066245300969

`eq[1, A000034(A255054(n))]`
-/

namespace A255060.P2560845066245300969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A255054 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P2560845066245300969

/-! ## A255060.P3072474988343007422

`eq[1, A230850(A255054(n)²)]`
-/

namespace A255060.P3072474988343007422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230850 (A255054 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P3072474988343007422

/-! ## A255060.P13288322173042865516

`eq[2, A020639(A255054(n)²)]`
-/

namespace A255060.P13288322173042865516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A255054 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P13288322173042865516

/-! ## A255060.P9877227912298599815

`eq[1, A010169(A255054(n)+1)]`
-/

namespace A255060.P9877227912298599815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010169 (A255054 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P9877227912298599815

/-! ## A255060.P1102540832037858825

`eq[2, A171977(A255054(n)+1)]`
-/

namespace A255060.P1102540832037858825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171977 (A255054 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P1102540832037858825

/-! ## A255060.P16709466442468807928

`lt[A122574(A255053(n+1)-A255053(n)+1), 1]`
-/

namespace A255060.P16709466442468807928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122574 (A255053 (n + 1) - A255053 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A255060.P16709466442468807928

/-! ## A255060.P6839529103589881276

`eq[1, A019427(A255053(n+1)+A255053(n))]`
-/

namespace A255060.P6839529103589881276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019427 (A255053 (n + 1) + A255053 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255060.P6839529103589881276

/-!
# A255061: Number of steps to reach 0 when starting from (2^n)-2 and iterating the map x -> x - (number of runs in binary representation of x): a(n) = A255072(A000918(n)).

The programs for A255061, the canonical program `A255061.P11875405185225927149` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255061 has offset 1).

The definition of A255061 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255061.P7629695950664305716

`A255062(n+1)-1`
-/

namespace A255061.P7629695950664305716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255062 (n + 1) - 1

end

end A255061.P7629695950664305716

namespace A255061

/-- `A255062(n+1)-1` -/
def P7629695950664305716.Spec : Prop :=
  ∀ n, P7629695950664305716.a n = A255061 (n + 1)

end A255061

/-! ## A255061.P78187987265227645

`a(n-1)+A255071(n)` with `a(0)=0, a(1)=1`
-/

namespace A255061.P78187987265227645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + A255071 n

end

end A255061.P78187987265227645

namespace A255061

/-- `a(n-1)+A255071(n)` -/
def P78187987265227645.Spec : Prop :=
  ∀ n, P78187987265227645.a n = A255061 (n + 1)

end A255061

/-! ## A255061.P11875405185225927149

`A255072(A000918(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A255061

/-- `A255072(A000918(n+1))` -/
def P11875405185225927149.Spec : Prop :=
  ∀ n, P11875405185225927149.a n = A255061 (n + 1)

theorem P11875405185225927149.correct : P11875405185225927149.Spec := by
  intro n
  simp only [A255061, Nat.add_sub_cancel]

end A255061

/-! ## A255061.P3695064314498166475

`Δ[∑[A255062(n)]-n]`
-/

namespace A255061.P3695064314498166475
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255062 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255061.P3695064314498166475

namespace A255061

/-- `Δ[∑[A255062(n)]-n]` -/
def P3695064314498166475.Spec : Prop :=
  ∀ n, P3695064314498166475.a n = A255061 (n + 1)

end A255061

/-! ## A255061.P543433734511046602

`eq[A255054(n), A375706(n+1)]`
-/

namespace A255061.P543433734511046602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375706 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A255061.P543433734511046602

namespace A255061

/-- `eq[A255054(n), A375706(n+1)]` -/
def P543433734511046602.Spec : Prop :=
  ∀ n, (P543433734511046602.a n : ℤ) = A255061 (n + 1)

end A255061

/-!
# A255062: Number of steps to reach 0 when starting from (2^n)-1 and iterating the map x -> x - (number of runs in binary representation of x): a(n) = A255072(A000225(n)).

The programs for A255062, the canonical program `A255062.P10358150081938219572` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255062 has offset 0).

The definition of A255062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255062.P4993196327898688425

`a(n-1)+A255071(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A255062.P4993196327898688425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + A255071 (n - 1)

end

end A255062.P4993196327898688425

namespace A255062

/-- `a(n-1)+A255071(n-1)` -/
def P4993196327898688425.Spec : Prop :=
  ∀ n, P4993196327898688425.a n = A255062 n

end A255062

/-! ## A255062.P10358150081938219572

`A255072(A000225(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A255062

/-- `A255072(A000225(n))` -/
def P10358150081938219572.Spec : Prop :=
  ∀ n, P10358150081938219572.a n = A255062 n

theorem P10358150081938219572.correct : P10358150081938219572.Spec := by
  intro n
  simp only [A255062]

end A255062

/-! ## A255062.P6281999390131684928

`A255061(A028310(n))+ceil(sin(n)²)`
-/

namespace A255062.P6281999390131684928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (A028310 n).toNat + ⌈Real.sin (n : ℝ) ^ 2⌉

end

end A255062.P6281999390131684928

namespace A255062

/-- `A255061(A028310(n))+ceil(sin(n)²)` -/
def P6281999390131684928.Spec : Prop :=
  ∀ n, P6281999390131684928.a n = A255062 n

end A255062

/-! ## A255062.P4813084794555969743

`A255061(A028310(n))+A057427(n)`
-/

namespace A255062.P4813084794555969743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (A028310 n).toNat + A057427 n

end

end A255062.P4813084794555969743

namespace A255062

/-- `A255061(A028310(n))+A057427(n)` -/
def P4813084794555969743.Spec : Prop :=
  ∀ n, P4813084794555969743.a n = A255062 n

end A255062

/-! ## A255062.P3693897948045479997

`A255061(A028310(n))+char[A002260(n+4)]`
-/

namespace A255062.P3693897948045479997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (A028310 n).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A255062.P3693897948045479997

namespace A255062

/-- `A255061(A028310(n))+char[A002260(n+4)]` -/
def P3693897948045479997.Spec : Prop :=
  ∀ n, P3693897948045479997.a n = A255062 n

end A255062

/-!
# A255063: Number of times an evil number is encountered when iterating from 2^(n+1)-2 to (2^n)-2 with the map x -> x - (number of runs in binary representation of x).

The programs for A255063, there is no canonical definition to state claims against.
-/

/-! ## A255063.P18440166112400528751

`∑{#}[A255061(n+1)-A255062(n), A254113(#+A255062(n))]`
-/

namespace A255063.P18440166112400528751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (n + 1) - A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A254113 ((k : ℤ) + A255062 n).toNat

end

end A255063.P18440166112400528751

/-! ## A255063.P2881603457564123775

`∑{#}[A255061(n+1)-A255062(n), A010059(A255066(#+A255062(n)))]`
-/

namespace A255063.P2881603457564123775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (n + 1) - A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A010059 (A255066 ((k : ℤ) + A255062 n).toNat).toNat

end

end A255063.P2881603457564123775

/-! ## A255063.P14296282681116477450

`Δ[A255062(n)]-A255064(n)`
-/

namespace A255063.P14296282681116477450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A255064 n

end

end A255063.P14296282681116477450

/-! ## A255063.P1735265726397270167

`A255071(round(sqrt(n²+1)))-A255064(n)`
-/

namespace A255063.P1735265726397270167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - A255064 n

end

end A255063.P1735265726397270167

/-! ## A255063.P7670844005476456630

`A255062(n+1)-(A255064(n)+A255062(n))`
-/

namespace A255063.P7670844005476456630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255062 (n + 1) - (A255064 n + A255062 n)

end

end A255063.P7670844005476456630

/-!
# A255064: Number of times an odious number is encountered when iterating from 2^(n+1)-2 to (2^n)-2 with the map x -> x - (number of runs in binary representation of x).

The programs for A255064, there is no canonical definition to state claims against.
-/

/-! ## A255064.P1828848889680386707

`∑{#}[A255061(n+1)-A255062(n), A254114(#+A255062(n))]`
-/

namespace A255064.P1828848889680386707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (n + 1) - A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A254114 ((k : ℤ) + A255062 n).toNat

end

end A255064.P1828848889680386707

/-! ## A255064.P7748053399496255186

`∑{#}[A255061(n+1)-A255062(n), A010060(A255066(#+A255062(n)))]`
-/

namespace A255064.P7748053399496255186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (n + 1) - A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A010060 (A255066 ((k : ℤ) + A255062 n).toNat).toNat

end

end A255064.P7748053399496255186

/-! ## A255064.P14670313196119815136

`Δ[A255062(n)]-A255063(n)`
-/

namespace A255064.P14670313196119815136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A255063 n

end

end A255064.P14670313196119815136

/-! ## A255064.P5880169398566451099

`A255071(round(sqrt(n²+1)))-A255063(n)`
-/

namespace A255064.P5880169398566451099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - A255063 n

end

end A255064.P5880169398566451099

/-! ## A255064.P14595550526961395259

`A255125(n)+A255126(n)-A255063(n)`
-/

namespace A255064.P14595550526961395259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255125 n + (A255126 n - A255063 n)

end

end A255064.P14595550526961395259

/-!
# A255065: Expansion of x * psi(x^5) * f(-x^10) / f(-x^4, -x^6) in powers of x where psi(), f() are Ramanujan theta functions.

The programs for A255065, there is no canonical definition to state claims against.
-/

/-! ## A255065.P1398572813615218515

`A053266(n+1)-A053264(n+1)`
-/

namespace A255065.P1398572813615218515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053266 (n + 1) - A053264 (n + 1)

end

end A255065.P1398572813615218515

/-! ## A255065.P10460196025504937264

`A053266(n+1)-A053260(2*(n+1))`
-/

namespace A255065.P10460196025504937264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053266 (n + 1) - A053260 (2 * (n + 1))

end

end A255065.P10460196025504937264

/-! ## A255065.P17800679401709150676

`A259910(n+1)-A259920(2*(n+1))`
-/

namespace A255065.P17800679401709150676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259910 (n + 1) - A259920 (2 * (n + 1))

end

end A255065.P17800679401709150676

/-! ## A255065.P11228919651095110840

`A279135(n+1)-A053264(n+1)`
-/

namespace A255065.P11228919651095110840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279135 (n + 1) - A053264 (n + 1)

end

end A255065.P11228919651095110840

/-! ## A255065.P3063900364881504734

`A279135(n+1)-A053260(2*(n+1))`
-/

namespace A255065.P3063900364881504734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279135 (n + 1) - A053260 (2 * (n + 1))

end

end A255065.P3063900364881504734

/-!
# A255066: The trunk of number-of-runs beanstalk (A255056) with reversed subsections.

The programs for A255066, there is no canonical definition to state claims against.
-/

/-! ## A255066.P651021980116076553

`A255056(A255122(n))`
-/

namespace A255066.P651021980116076553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255056 (A255122 n).toNat

end

end A255066.P651021980116076553

/-! ## A255066.P14233830110667264145

`2*A255067(n)`
-/

namespace A255066.P14233830110667264145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255067 n

end

end A255066.P14233830110667264145

/-! ## A255066.P14577928715374161801

`A255067(n)+A255067(n%(n+1))`
-/

namespace A255066.P14577928715374161801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 n + A255067 (n % (n + 1))

end

end A255066.P14577928715374161801

/-! ## A255066.P16600104068574838863

`A255067(A005843(n)/2)+A255067(n)`
-/

namespace A255066.P16600104068574838863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A255067 n

end

end A255066.P16600104068574838863

/-! ## A255066.P615921844338438335

`A005843(A255067(n))`
-/

namespace A255066.P615921844338438335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A255067 n).toNat

end

end A255066.P615921844338438335

/-! ## A255066.P17951646232945115025

`A255067(n)+A255057(A255122(n))`
-/

namespace A255066.P17951646232945115025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255067 n + A255057 (A255122 n).toNat

end

end A255066.P17951646232945115025

/-! ## A255066.P14135900730963944349

`and(2, A000918(n+1))*A255057(A255122(n))`
-/

namespace A255066.P14135900730963944349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000918 (n + 1)) * A255057 (A255122 n).toNat

end

end A255066.P14135900730963944349

/-!
# A255067: Terms of A255066 halved.

The programs for A255067, there is no canonical definition to state claims against.
-/

/-! ## A255067.P2169271444146604028

`A255066(n)/2`
-/

namespace A255067.P2169271444146604028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255066 n : ℚ) / 2

end

end A255067.P2169271444146604028

/-! ## A255067.P1933244212247998446

`A255057(A255122(n))`
-/

namespace A255067.P1933244212247998446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255057 (A255122 n).toNat

end

end A255067.P1933244212247998446

/-! ## A255067.P252876480278957471

`A038572(A255066(n))`
-/

namespace A255067.P252876480278957471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A255066 n).toNat

end

end A255067.P252876480278957471

/-! ## A255067.P13576096475137997956

`A001281(A255066(n))`
-/

namespace A255067.P13576096475137997956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A255066 n).toNat

end

end A255067.P13576096475137997956

/-! ## A255067.P16011728957917731354

`A004524(A255066(n)+1)`
-/

namespace A255067.P16011728957917731354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A255066 n + 1).toNat

end

end A255067.P16011728957917731354

/-! ## A255067.P16018430378763071320

`A004526(A255066(n)+1)`
-/

namespace A255067.P16018430378763071320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A255066 n + 1).toNat

end

end A255067.P16018430378763071320

/-! ## A255067.P11795685892468677503

`A123108(A255066(n)+1)`
-/

namespace A255067.P11795685892468677503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A255066 n + 1).toNat

end

end A255067.P11795685892468677503

/-! ## A255067.P10024943790217768483

`A026741(lcm(2, A255066(n)))`
-/

namespace A255067.P10024943790217768483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.lcm 2 (A255066 n))

end

end A255067.P10024943790217768483

/-! ## A255067.P15556642467962933849

`A008619(A255066(n)+1)-1`
-/

namespace A255067.P15556642467962933849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A255066 n + 1).toNat - 1

end

end A255067.P15556642467962933849

/-! ## A255067.P14205344478671244983

`A004525(A255066(n)+2)-1`
-/

namespace A255067.P14205344478671244983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A255066 n + 2).toNat - 1

end

end A255067.P14205344478671244983

/-! ## A255067.P13555001330940901490

`A026741(A255066(n)+2)-1`
-/

namespace A255067.P13555001330940901490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A255066 n + 2).toNat - 1

end

end A255067.P13555001330940901490

/-! ## A255067.P1851861758977474614

`A004525(2*A255066(n)-A255066(n))`
-/

namespace A255067.P1851861758977474614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (2 * A255066 n - A255066 n).toNat

end

end A255067.P1851861758977474614

/-! ## A255067.P2523616292817402159

`A008615(3*A255066(n))`
-/

namespace A255067.P2523616292817402159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (3 * A255066 n).toNat

end

end A255067.P2523616292817402159

/-!
# A255068: a(n) is the largest k such that A255070(k) = n.

The programs for A255068, the canonical program `A255068.P12646045524398561054` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255068 has offset 0).

The definition of A255068 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091067, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A255068.P12646045524398561054

`A091067(n+1)-1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A255068

/-- `A091067(n+1)-1` -/
def P12646045524398561054.Spec : Prop :=
  ∀ n, P12646045524398561054.a n = A255068 n

theorem P12646045524398561054.correct : P12646045524398561054.Spec := by
  intro n
  simp only [A255068]

end A255068

/-! ## A255068.P8414671642978108842

`comp[and(1+n, n)+n]`
-/

namespace A255068.P8414671642978108842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (1 + n) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A255068.P8414671642978108842

namespace A255068

/-- `comp[and(1+n, n)+n]` -/
def P8414671642978108842.Spec : Prop :=
  ∀ n, (P8414671642978108842.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P8519973231700748203

`∑[A106836(n+1)]-1`
-/

namespace A255068.P8519973231700748203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A255068.P8519973231700748203

namespace A255068

/-- `∑[A106836(n+1)]-1` -/
def P8519973231700748203.Spec : Prop :=
  ∀ n, P8519973231700748203.a n = A255068 n

end A255068

/-! ## A255068.P9245877897920379761

`comp[A269361(n+1)-1]`
-/

namespace A255068.P9245877897920379761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269361 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A255068.P9245877897920379761

namespace A255068

/-- `comp[A269361(n+1)-1]` -/
def P9245877897920379761.Spec : Prop :=
  ∀ n, (P9245877897920379761.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P5807092650996426516

`A246590(n+1)/2-1`
-/

namespace A255068.P5807092650996426516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A246590 (n + 1) : ℚ) / 2 - 1

end

end A255068.P5807092650996426516

namespace A255068

/-- `A246590(n+1)/2-1` -/
def P5807092650996426516.Spec : Prop :=
  ∀ n, P5807092650996426516.a n = (A255068 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5807092650996426516.correct : P5807092650996426516.Spec := by
  intro n
  simp only [A255068, Nat.add_sub_cancel, A255068.P5807092650996426516.a, A255068.P12646045524398561054.a, A091067, A091067.P11627584915333469325.a, A246590, A246590.P10952296055587311205.a, A060833, A060833.P4612277402793640164.f1, A060833.P4612277402793640164.f2, A060833.P4612277402793640164.a, A073089, A073089.P6746371190418764077.a, A382732, A382732.P8564990345405423015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A255068

/-! ## A255068.P6190796268194603534

`A269363(A269368(n+1))-1`
-/

namespace A255068.P6190796268194603534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269363 (A269368 (n + 1)).toNat - 1

end

end A255068.P6190796268194603534

namespace A255068

/-- `A269363(A269368(n+1))-1` -/
def P6190796268194603534.Spec : Prop :=
  ∀ n, P6190796268194603534.a n = A255068 n

end A255068

/-! ## A255068.P9622006816399282910

`lt[A003188(n+1), A003188(n)]`
-/

namespace A255068.P9622006816399282910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A255068.P9622006816399282910

namespace A255068

/-- `lt[A003188(n+1), A003188(n)]` -/
def P9622006816399282910.Spec : Prop :=
  ∀ n, (P9622006816399282910.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P9804507185061517989

`A060833(n+2)-2`
-/

namespace A255068.P9804507185061517989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060833 (n + 2) - 2

end

end A255068.P9804507185061517989

namespace A255068

/-- `A060833(n+2)-2` -/
def P9804507185061517989.Spec : Prop :=
  ∀ n, P9804507185061517989.a n = A255068 n

/-- Found by the tactic `unfold_references`. -/
theorem P9804507185061517989.correct : P9804507185061517989.Spec := by
  intro n
  simp only [A255068, Nat.add_sub_cancel, A255068.P9804507185061517989.a, A255068.P12646045524398561054.a, A060833, A060833.P4612277402793640164.f1, A060833.P4612277402793640164.f2, A060833.P4612277402793640164.a, A091067, A091067.P11627584915333469325.a, A073089, A073089.P6746371190418764077.a, A382732, A382732.P8564990345405423015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A255068

/-! ## A255068.P6608648346174698108

`lt[A317335(n+1), 0]`
-/

namespace A255068.P6608648346174698108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317335 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A255068.P6608648346174698108

namespace A255068

/-- `lt[A317335(n+1), 0]` -/
def P6608648346174698108.Spec : Prop :=
  ∀ n, (P6608648346174698108.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P8948775251043883021

`record[n-A317335(n+3)]`
-/

namespace A255068.P8948775251043883021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A317335 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255068.P8948775251043883021

namespace A255068

/-- `record[n-A317335(n+3)]` -/
def P8948775251043883021.Spec : Prop :=
  ∀ n, P8948775251043883021.a n = A255068 n

end A255068

/-! ## A255068.P7885677552981210097

`lt[0, A322015(n)]`
-/

namespace A255068.P7885677552981210097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A255068.P7885677552981210097

namespace A255068

/-- `lt[0, A322015(n)]` -/
def P7885677552981210097.Spec : Prop :=
  ∀ n, (P7885677552981210097.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P13302112785460432378

`lt[1, A089309(n+1)]`
-/

namespace A255068.P13302112785460432378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A255068.P13302112785460432378

namespace A255068

/-- `lt[1, A089309(n+1)]` -/
def P13302112785460432378.Spec : Prop :=
  ∀ n, (P13302112785460432378.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P5110078071762615823

`lt[1, A089309(n)]-1`
-/

namespace A255068.P5110078071762615823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A255068.P5110078071762615823

namespace A255068

/-- `lt[1, A089309(n)]-1` -/
def P5110078071762615823.Spec : Prop :=
  ∀ n, P5110078071762615823.a n = A255068 n

end A255068

/-! ## A255068.P438305511801636567

`comp[2*n-A135481(n)]`
-/

namespace A255068.P438305511801636567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A135481 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A255068.P438305511801636567

namespace A255068

/-- `comp[2*n-A135481(n)]` -/
def P438305511801636567.Spec : Prop :=
  ∀ n, (P438305511801636567.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P4659951157551927675

`lt[A286548(n+1), A286548(n)]`
-/

namespace A255068.P4659951157551927675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286548 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A255068.P4659951157551927675

namespace A255068

/-- `lt[A286548(n+1), A286548(n)]` -/
def P4659951157551927675.Spec : Prop :=
  ∀ n, (P4659951157551927675.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P16124448969706749415

`lt[0, Δ[and(n, 2*n)]]`
-/

namespace A255068.P16124448969706749415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A255068.P16124448969706749415

namespace A255068

/-- `lt[0, Δ[and(n, 2*n)]]` -/
def P16124448969706749415.Spec : Prop :=
  ∀ n, (P16124448969706749415.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P16685440301531194027

`lt[Δ[xor(n, 2*n)], 0]`
-/

namespace A255068.P16685440301531194027
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A255068.P16685440301531194027

namespace A255068

/-- `lt[Δ[xor(n, 2*n)], 0]` -/
def P16685440301531194027.Spec : Prop :=
  ∀ n, (P16685440301531194027.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P4436888728809242607

`lt[Δ[or(n, 2*n)], 2]`
-/

namespace A255068.P4436888728809242607
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A255068.P4436888728809242607

namespace A255068

/-- `lt[Δ[or(n, 2*n)], 2]` -/
def P4436888728809242607.Spec : Prop :=
  ∀ n, (P4436888728809242607.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P3997273830294826086

`lt[ratio[xor(n, 2*n+1)], 1]`
-/

namespace A255068.P3997273830294826086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n

end

end A255068.P3997273830294826086

namespace A255068

/-- `lt[ratio[xor(n, 2*n+1)], 1]` -/
def P3997273830294826086.Spec : Prop :=
  ∀ n, (P3997273830294826086.a n : ℤ) = A255068 n

end A255068

/-! ## A255068.P7666540958803214002

`eq[0, A014577(n)]`
-/

namespace A255068.P7666540958803214002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A255068.P7666540958803214002

namespace A255068

/-- `eq[0, A014577(n)]` -/
def P7666540958803214002.Spec : Prop :=
  ∀ n, (P7666540958803214002.a n : ℤ) = A255068 n

end A255068

/-!
# A255069: First differences of A255071.

The programs for A255069, the canonical program `A255069.P16990446007770203954` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255069 has offset 1).

The definition of A255069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255069.P16990446007770203954

`A255071(n+2)-A255071(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A255069

/-- `A255071(n+2)-A255071(n+1)` -/
def P16990446007770203954.Spec : Prop :=
  ∀ n, P16990446007770203954.a n = A255069 (n + 1)

theorem P16990446007770203954.correct : P16990446007770203954.Spec := by
  intro n
  simp only [A255069, Nat.add_sub_cancel]

end A255069

/-! ## A255069.P10806930254427073755

`Δ[A255071(n+1)]`
-/

namespace A255069.P10806930254427073755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255069.P10806930254427073755

namespace A255069

/-- `Δ[A255071(n+1)]` -/
def P10806930254427073755.Spec : Prop :=
  ∀ n, P10806930254427073755.a n = A255069 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P10806930254427073755.correct : P10806930254427073755.Spec := by
  intro n
  simp only [A255069, Nat.add_sub_cancel, A255069.P10806930254427073755.f1, A255069.P10806930254427073755.a, A255069.P16990446007770203954.a, SequenceMachineLib.memo_apply]

end A255069

/-! ## A255069.P6803234933204511293

`Δ[record[A255071(A022446(n))]]`
-/

namespace A255069.P6803234933204511293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (A022446 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255069.P6803234933204511293

namespace A255069

/-- `Δ[record[A255071(A022446(n))]]` -/
def P6803234933204511293.Spec : Prop :=
  ∀ n, P6803234933204511293.a n = A255069 (n + 1)

end A255069

/-! ## A255069.P15194390412628260494

`Δ[record[A255071(A028920(n))]]`
-/

namespace A255069.P15194390412628260494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255071 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255069.P15194390412628260494

namespace A255069

/-- `Δ[record[A255071(A028920(n))]]` -/
def P15194390412628260494.Spec : Prop :=
  ∀ n, P15194390412628260494.a n = A255069 (n + 1)

end A255069

/-! ## A255069.P3895278874486398448

`Δ[Δ[A255061(n+1)]]`
-/

namespace A255069.P3895278874486398448
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255061 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A255069.P3895278874486398448

namespace A255069

/-- `Δ[Δ[A255061(n+1)]]` -/
def P3895278874486398448.Spec : Prop :=
  ∀ n, P3895278874486398448.a n = A255069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3895278874486398448.correct : P3895278874486398448.Spec := by
  intro n
  simp only [A255069, Nat.add_sub_cancel, A255069.P3895278874486398448.f2, A255069.P3895278874486398448.f1, A255069.P3895278874486398448.a, A255069.P16990446007770203954.a, A255061, A255061.P11875405185225927149.a, A255071, A255071.P3876478389989175484.a, A000918, A000918.P14329454465793069288.a, A255072, A255072.P11066675909169792664.a, A236840, A236840.P5330150570220508668.a, A005811, A005811.P8696411420205566785.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A255069

/-!
# A255070: (1/2)*(n minus number of runs in the binary expansion of n): a(n) = (n - A005811(n)) / 2 = A236840(n)/2.

The programs for A255070, the canonical program `A255070.P12600322617074170858` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255070 has offset 0).

The definition of A255070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255070.P12600322617074170858

`A236840(n)/2`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A255070

/-- `A236840(n)/2` -/
def P12600322617074170858.Spec : Prop :=
  ∀ n, P12600322617074170858.a n = (A255070 n : ℚ)

end A255070

/-! ## A255070.P10787457214696114747

`(n-A005811(n))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A255070.P10787457214696114747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A005811 n : ℚ) / 2

end

end A255070.P10787457214696114747

namespace A255070

/-- `(n-A005811(n))/2` -/
def P10787457214696114747.Spec : Prop :=
  ∀ n, P10787457214696114747.a n = (A255070 n : ℚ)

end A255070

/-! ## A255070.P10119140443405466998

`∑[char[comp[and(n-1, n)+n]]]`
-/

namespace A255070.P10119140443405466998
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) (n : ℤ) + (n : ℤ)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P10119140443405466998

namespace A255070

/-- `∑[char[comp[and(n-1, n)+n]]]` -/
def P10119140443405466998.Spec : Prop :=
  ∀ n, (P10119140443405466998.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P17020661258505016008

`∑[1-char[and(n-1, n)+n]]`
-/

namespace A255070.P17020661258505016008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) (n : ℤ) + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P17020661258505016008

namespace A255070

/-- `∑[1-char[and(n-1, n)+n]]` -/
def P17020661258505016008.Spec : Prop :=
  ∀ n, P17020661258505016008.a n = A255070 n

end A255070

/-! ## A255070.P10956224663181590608

`∑[char[or(1+n, n)+2+n]]`
-/

namespace A255070.P10956224663181590608
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (1 + n) n + 2 + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P10956224663181590608

namespace A255070

/-- `∑[char[or(1+n, n)+2+n]]` -/
def P10956224663181590608.Spec : Prop :=
  ∀ n, (P10956224663181590608.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P15622492988272970672

`∑[char[or(n, -xor(n, -n))]]-1`
-/

namespace A255070.P15622492988272970672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-Int.xor (n : ℤ) (-(n : ℤ)))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A255070.P15622492988272970672

namespace A255070

/-- `∑[char[or(n, -xor(n, -n))]]-1` -/
def P15622492988272970672.Spec : Prop :=
  ∀ n, P15622492988272970672.a n = A255070 n

end A255070

/-! ## A255070.P8442471796387777081

`char[or(n, n+1)+2+n]+a(n-1)` with `a(0)=0`
-/

namespace A255070.P8442471796387777081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) + 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + a (n - 1)

end

end A255070.P8442471796387777081

namespace A255070

/-- `char[or(n, n+1)+2+n]+a(n-1)` -/
def P8442471796387777081.Spec : Prop :=
  ∀ n, (P8442471796387777081.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P876980064344573837

`∑[A038189(n)]`
-/

namespace A255070.P876980064344573837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P876980064344573837

namespace A255070

/-- `∑[A038189(n)]` -/
def P876980064344573837.Spec : Prop :=
  ∀ n, P876980064344573837.a n = A255070 n

end A255070

/-! ## A255070.P15560033141726635849

`∑[A089013(n)]-1`
-/

namespace A255070.P15560033141726635849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089013 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A255070.P15560033141726635849

namespace A255070

/-- `∑[A089013(n)]-1` -/
def P15560033141726635849.Spec : Prop :=
  ∀ n, P15560033141726635849.a n = A255070 n

end A255070

/-! ## A255070.P779357794430880998

`fp[A091067(n+1)]`
-/

namespace A255070.P779357794430880998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255070.P779357794430880998

namespace A255070

/-- `fp[A091067(n+1)]` -/
def P779357794430880998.Spec : Prop :=
  ∀ n, (P779357794430880998.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P7531583678625658916

`fp[A255068(n)+1]`
-/

namespace A255070.P7531583678625658916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255068 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255070.P7531583678625658916

namespace A255070

/-- `fp[A255068(n)+1]` -/
def P7531583678625658916.Spec : Prop :=
  ∀ n, (P7531583678625658916.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P11245049113885834675

`∑[A014707(abs(1-n))]`
-/

namespace A255070.P11245049113885834675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P11245049113885834675

namespace A255070

/-- `∑[A014707(abs(1-n))]` -/
def P11245049113885834675.Spec : Prop :=
  ∀ n, P11245049113885834675.a n = A255070 n

end A255070

/-! ## A255070.P3738306420200293913

`∑[char[A269363(n+1)]]`
-/

namespace A255070.P3738306420200293913
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269363 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P3738306420200293913

namespace A255070

/-- `∑[char[A269363(n+1)]]` -/
def P3738306420200293913.Spec : Prop :=
  ∀ n, (P3738306420200293913.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P4124574263020583679

`fp[∑[A106836(n+1)]]`
-/

namespace A255070.P4124574263020583679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106836 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255070.P4124574263020583679

namespace A255070

/-- `fp[∑[A106836(n+1)]]` -/
def P4124574263020583679.Spec : Prop :=
  ∀ n, (P4124574263020583679.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P7473755488868558053

`fp[record[A322015(n+2)]]`
-/

namespace A255070.P7473755488868558053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255070.P7473755488868558053

namespace A255070

/-- `fp[record[A322015(n+2)]]` -/
def P7473755488868558053.Spec : Prop :=
  ∀ n, (P7473755488868558053.a n : ℤ) = A255070 n

end A255070

/-! ## A255070.P6420685617277973616

`∑[(1-A121238(n))/2]`
-/

namespace A255070.P6420685617277973616
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A121238 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P6420685617277973616

namespace A255070

/-- `∑[(1-A121238(n))/2]` -/
def P6420685617277973616.Spec : Prop :=
  ∀ n, P6420685617277973616.a n = (A255070 n : ℚ)

end A255070

/-! ## A255070.P1540454719087546880

`∑[and(2, A300867(n))/2]`
-/

namespace A255070.P1540454719087546880
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land 2 (A300867 n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P1540454719087546880

namespace A255070

/-- `∑[and(2, A300867(n))/2]` -/
def P1540454719087546880.Spec : Prop :=
  ∀ n, P1540454719087546880.a n = (A255070 n : ℚ)

end A255070

/-! ## A255070.P11033042993391273211

`A239904(n)-floor(n/2)`
-/

namespace A255070.P11033042993391273211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239904 n - ⌊(n : ℚ) / 2⌋

end

end A255070.P11033042993391273211

namespace A255070

/-- `A239904(n)-floor(n/2)` -/
def P11033042993391273211.Spec : Prop :=
  ∀ n, P11033042993391273211.a n = A255070 n

end A255070

/-! ## A255070.P13595484661211789546

`ceil(n/2-A069010(n))`
-/

namespace A255070.P13595484661211789546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2 - (A069010 n : ℚ)⌉

end

end A255070.P13595484661211789546

namespace A255070

/-- `ceil(n/2-A069010(n))` -/
def P13595484661211789546.Spec : Prop :=
  ∀ n, P13595484661211789546.a n = A255070 n

end A255070

/-! ## A255070.P1006850479083374999

`n-∑[A082410(n+1)]`
-/

namespace A255070.P1006850479083374999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255070.P1006850479083374999

namespace A255070

/-- `n-∑[A082410(n+1)]` -/
def P1006850479083374999.Spec : Prop :=
  ∀ n, P1006850479083374999.a n = A255070 n

end A255070

/-!
# A255071: Number of steps required to reach (2^n)-2 from 2^(n+1)-2 by iterating the map x -> x - (number of runs in binary representation of x).

The programs for A255071, the canonical program `A255071.P3876478389989175484` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255071 has offset 1).

The definition of A255071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255071.P9076240168051915985

`A255125(n+1)+A255126(n+1)`
-/

namespace A255071.P9076240168051915985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255125 (n + 1) + A255126 (n + 1)

end

end A255071.P9076240168051915985

namespace A255071

/-- `A255125(n+1)+A255126(n+1)` -/
def P9076240168051915985.Spec : Prop :=
  ∀ n, P9076240168051915985.a n = A255071 (n + 1)

end A255071

/-! ## A255071.P5043715497705428563

`A255063(n+1)+A255064(n+1)`
-/

namespace A255071.P5043715497705428563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255063 (n + 1) + A255064 (n + 1)

end

end A255071.P5043715497705428563

namespace A255071

/-- `A255063(n+1)+A255064(n+1)` -/
def P5043715497705428563.Spec : Prop :=
  ∀ n, P5043715497705428563.a n = A255071 (n + 1)

end A255071

/-! ## A255071.P3876478389989175484

`A255061(n+2)-A255061(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A255071

/-- `A255061(n+2)-A255061(n+1)` -/
def P3876478389989175484.Spec : Prop :=
  ∀ n, P3876478389989175484.a n = A255071 (n + 1)

theorem P3876478389989175484.correct : P3876478389989175484.Spec := by
  intro n
  simp only [A255071, Nat.add_sub_cancel]

end A255071

/-! ## A255071.P13079684253514542456

`A255072(2^(n+2)-2)-A255072(2^(n+1)-2)`
-/

namespace A255071.P13079684253514542456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 (2 ^ (n + 2) - 2) - A255072 (2 ^ (n + 1) - 2)

end

end A255071.P13079684253514542456

namespace A255071

/-- `A255072(2^(n+2)-2)-A255072(2^(n+1)-2)` -/
def P13079684253514542456.Spec : Prop :=
  ∀ n, P13079684253514542456.a n = A255071 (n + 1)

end A255071

/-! ## A255071.P14692203150152221288

`∑[A255069(round(acot(n)+n))]`
-/

namespace A255071.P14692203150152221288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255069 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A255071.P14692203150152221288

namespace A255071

/-- `∑[A255069(round(acot(n)+n))]` -/
def P14692203150152221288.Spec : Prop :=
  ∀ n, P14692203150152221288.a n = A255071 (n + 1)

end A255071

/-!
# A255072: Number of steps to reach 0 starting with n and using the iterated process: x -> x - (number of runs in binary representation of x).

The programs for A255072, the canonical program `A255072.P11066675909169792664` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255072 has offset 0).

The definition of A255072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A255072.P11066675909169792664

`1+a(A236840(n))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A255072

/-- `1+a(A236840(n))` -/
def P11066675909169792664.Spec : Prop :=
  ∀ n, (P11066675909169792664.a n : ℤ) = A255072 n

theorem P11066675909169792664.correct : P11066675909169792664.Spec := by
  intro n
  simp only [A255072]

end A255072

/-! ## A255072.P13194871142307243874

`1+a(n-A005811(n))` with `a(0)=0`
-/

namespace A255072.P13194871142307243874
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ((n : ℤ) - A005811 n).toNat

end

end A255072.P13194871142307243874

namespace A255072

/-- `1+a(n-A005811(n))` -/
def P13194871142307243874.Spec : Prop :=
  ∀ n, (P13194871142307243874.a n : ℤ) = A255072 n

end A255072

/-! ## A255072.P15664643561649550870

`fp[∑[A255054(n)]]`
-/

namespace A255072.P15664643561649550870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255054 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255072.P15664643561649550870

namespace A255072

/-- `fp[∑[A255054(n)]]` -/
def P15664643561649550870.Spec : Prop :=
  ∀ n, (P15664643561649550870.a n : ℤ) = A255072 n

end A255072

/-! ## A255072.P7329036873225137882

`fp[A255053(n+1)]`
-/

namespace A255072.P7329036873225137882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255072.P7329036873225137882

namespace A255072

/-- `fp[A255053(n+1)]` -/
def P7329036873225137882.Spec : Prop :=
  ∀ n, (P7329036873225137882.a n : ℤ) = A255072 n

end A255072

/-! ## A255072.P11715927183204250169

`fp[A255055(n)+1]`
-/

namespace A255072.P11715927183204250169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255055 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A255072.P11715927183204250169

namespace A255072

/-- `fp[A255055(n)+1]` -/
def P11715927183204250169.Spec : Prop :=
  ∀ n, (P11715927183204250169.a n : ℤ) = A255072 n

end A255072

/-! ## A255072.P9004008161584198846

`fp[A255053(n)]-1`
-/

namespace A255072.P9004008161584198846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255053 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A255072.P9004008161584198846

namespace A255072

/-- `fp[A255053(n)]-1` -/
def P9004008161584198846.Spec : Prop :=
  ∀ n, P9004008161584198846.a n = A255072 n

end A255072

/-!
# A255073: Primes that remain prime after each digit is replaced by the power of its position.

The programs for A255073, there is no canonical definition to state claims against.
-/

/-! ## A255073.P7552332212103216649

`A075239(lt[A350844(n), A276633(2*n+1)])`
-/

namespace A255073.P7552332212103216649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350844 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276633 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075239 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A255073.P7552332212103216649

/-! ## A255073.P8253976044440322831

`∩[A028809(n+1), A075239(n+1)]`
-/

namespace A255073.P8253976044440322831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075239 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255073.P8253976044440322831

/-! ## A255073.P15831038338880876515

`∩[A075239(n+1), A322547(n+1)]`
-/

namespace A255073.P15831038338880876515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A255073.P15831038338880876515

/-!
# A255074: Number of (n+2)X(n+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255074, there is no canonical definition to state claims against.
-/

/-! ## A255074.P2117059629278342535

`A255082(∑[4*n]+1)`
-/

namespace A255074.P2117059629278342535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255074.P2117059629278342535

/-! ## A255074.P9749266015340987283

`record[A003982(n)*A255082(n+1)]`
-/

namespace A255074.P9749266015340987283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A255082 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255074.P9749266015340987283

/-! ## A255074.P14547619369233792688

`record[gcd(A003987(n), A255082(n+1))]`
-/

namespace A255074.P14547619369233792688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A255082 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255074.P14547619369233792688

/-! ## A255074.P10062191901420007872

`record[A255082(A057028(A185868(n+1)))]`
-/

namespace A255074.P10062191901420007872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A057028 (A185868 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255074.P10062191901420007872

/-!
# A255075: Number of (n+2) X (1+2) 0..1 arrays with no 3 x 3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255075, there is no canonical definition to state claims against.
-/

/-! ## A255075.P18263042693220929210

`A255082(∑[n]+1)`
-/

namespace A255075.P18263042693220929210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255075.P18263042693220929210

/-! ## A255075.P15161130544706963338

`record[A010054(n)*A255082(n+1)]`
-/

namespace A255075.P15161130544706963338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255082 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255075.P15161130544706963338

/-! ## A255075.P13071571510960400629

`record[A103451(n)*A255082(n+1)]`
-/

namespace A255075.P13071571510960400629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n * A255082 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255075.P13071571510960400629

/-! ## A255075.P15975802890848516620

`record[gcd(A002262(n), A255082(n+1))]`
-/

namespace A255075.P15975802890848516620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255082 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255075.P15975802890848516620

/-!
# A255076: Number of (n+2)X(2+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255076, there is no canonical definition to state claims against.
-/

/-! ## A255076.P9926910132674184413

`A255082(∑[n+1]+2)`
-/

namespace A255076.P9926910132674184413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255076.P9926910132674184413

/-! ## A255076.P9099528062056338043

`record[A010054(n)*A255082(n+2)]`
-/

namespace A255076.P9099528062056338043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255082 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255076.P9099528062056338043

/-! ## A255076.P10539098526587280834

`record[gcd(A002262(n), A255082(n+2))]`
-/

namespace A255076.P10539098526587280834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255082 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255076.P10539098526587280834

/-! ## A255076.P17967120063096778809

`record[A255082(Δ[A003453(n+5)])]`
-/

namespace A255076.P17967120063096778809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255076.P17967120063096778809

/-!
# A255077: Number of (n+2)X(3+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255077, there is no canonical definition to state claims against.
-/

/-! ## A255077.P7505340252506091676

`A255082(∑[n+2]+4)`
-/

namespace A255077.P7505340252506091676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255077.P7505340252506091676

/-!
# A255078: Number of (n+2)X(4+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255078, there is no canonical definition to state claims against.
-/

/-! ## A255078.P13397266282793293879

`A255082(A374004(n+1))`
-/

namespace A255078.P13397266282793293879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A374004 (n + 1)).toNat

end

end A255078.P13397266282793293879

/-! ## A255078.P6463600901009889987

`A255082(A141214(n+1))`
-/

namespace A255078.P6463600901009889987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A141214 (n + 1)).toNat

end

end A255078.P6463600901009889987

/-!
# A255079: Number of (n+2)X(5+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255079, there is no canonical definition to state claims against.
-/

/-! ## A255079.P4916084715537313877

`A255082(A374005(n+1))`
-/

namespace A255079.P4916084715537313877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A374005 (n + 1)).toNat

end

end A255079.P4916084715537313877

/-!
# A255080: Number of (n+2)X(6+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255080, there is no canonical definition to state claims against.
-/

/-! ## A255080.P56951590514077595

`A255082(A374007(n+1))`
-/

namespace A255080.P56951590514077595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A374007 (n + 1)).toNat

end

end A255080.P56951590514077595

/-!
# A255081: Number of (n+2)X(7+2) 0..1 arrays with no 3x3 subblock diagonal sum one and no antidiagonal sum one.

The programs for A255081, there is no canonical definition to state claims against.
-/

/-! ## A255081.P16159077567518375769

`A255082(A374008(n+1))`
-/

namespace A255081.P16159077567518375769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255082 (A374008 (n + 1)).toNat

end

end A255081.P16159077567518375769

/-!
# A255083: Number of (n+2)X(n+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255083, there is no canonical definition to state claims against.
-/

/-! ## A255083.P17251440948006987001

`A255091(∑[4*n]+1)`
-/

namespace A255083.P17251440948006987001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255083.P17251440948006987001

/-! ## A255083.P6843410510689408025

`record[A003982(n)*A255091(n+1)]`
-/

namespace A255083.P6843410510689408025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A255091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255083.P6843410510689408025

/-! ## A255083.P16986333632392934476

`record[gcd(A114327(n), A255091(n+1))]`
-/

namespace A255083.P16986333632392934476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A255091 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255083.P16986333632392934476

/-!
# A255084: Number of (n+2)X(1+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255084, there is no canonical definition to state claims against.
-/

/-! ## A255084.P18293883785886240468

`A255091(∑[n]+1)`
-/

namespace A255084.P18293883785886240468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255084.P18293883785886240468

/-! ## A255084.P4920978840344551931

`record[A010054(n)*A255091(n+1)]`
-/

namespace A255084.P4920978840344551931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255084.P4920978840344551931

/-! ## A255084.P7590252871943492098

`record[A255091(n+1)/A086645(n)]`
-/

namespace A255084.P7590252871943492098
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255091 (n + 1) : ℚ) / (A086645 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255084.P7590252871943492098

/-! ## A255084.P14942242052121423818

`record[A255091(n+1)/A144303(n)]`
-/

namespace A255084.P14942242052121423818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255091 (n + 1) : ℚ) / (A144303 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255084.P14942242052121423818

/-! ## A255084.P9526549477806838181

`record[gcd(A002262(n), A255091(n+1))]`
-/

namespace A255084.P9526549477806838181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255091 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255084.P9526549477806838181

/-!
# A255085: Number of (n+2)X(2+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255085, there is no canonical definition to state claims against.
-/

/-! ## A255085.P15282363275161753287

`A255091(∑[n+1]+2)`
-/

namespace A255085.P15282363275161753287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255085.P15282363275161753287

/-! ## A255085.P7721164133515409557

`record[A010054(n)*A255091(n+2)]`
-/

namespace A255085.P7721164133515409557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255085.P7721164133515409557

/-! ## A255085.P1080226960433444295

`record[gcd(A002262(n), A255091(n+2))]`
-/

namespace A255085.P1080226960433444295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255091 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255085.P1080226960433444295

/-!
# A255086: Number of (n+2)X(3+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255086, there is no canonical definition to state claims against.
-/

/-! ## A255086.P11504586982474798281

`A255091(∑[n+2]+4)`
-/

namespace A255086.P11504586982474798281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255086.P11504586982474798281

/-!
# A255087: Number of (n+2)X(4+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255087, there is no canonical definition to state claims against.
-/

/-! ## A255087.P5974635981592321581

`A255091(A055999(n)+10)`
-/

namespace A255087.P5974635981592321581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A055999 n + 10).toNat

end

end A255087.P5974635981592321581

/-! ## A255087.P894740918072931304

`A255091(A374004(n+1))`
-/

namespace A255087.P894740918072931304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A374004 (n + 1)).toNat

end

end A255087.P894740918072931304

/-!
# A255088: Number of (n+2)X(5+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255088, there is no canonical definition to state claims against.
-/

/-! ## A255088.P15917414835191556392

`A255091(A167499(n+3))`
-/

namespace A255088.P15917414835191556392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A167499 (n + 3)).toNat

end

end A255088.P15917414835191556392

/-! ## A255088.P2366369273564290583

`A255091(A374005(n+1))`
-/

namespace A255088.P2366369273564290583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A374005 (n + 1)).toNat

end

end A255088.P2366369273564290583

/-!
# A255089: Number of (n+2)X(6+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255089, there is no canonical definition to state claims against.
-/

/-! ## A255089.P15188109041821147593

`A255091(A166136(n+4))`
-/

namespace A255089.P15188109041821147593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A166136 (n + 4)).toNat

end

end A255089.P15188109041821147593

/-! ## A255089.P16228569618002455719

`A255091(A374007(n+1))`
-/

namespace A255089.P16228569618002455719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A374007 (n + 1)).toNat

end

end A255089.P16228569618002455719

/-!
# A255090: Number of (n+2)X(7+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 2 and no row sum 0 and no column sum 0.

The programs for A255090, there is no canonical definition to state claims against.
-/

/-! ## A255090.P1792900061311745677

`A255091(A000124(n+6)+6)`
-/

namespace A255090.P1792900061311745677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A000124 (n + 6) + 6).toNat

end

end A255090.P1792900061311745677

/-! ## A255090.P2073409971803581635

`A255091(A374008(n+1))`
-/

namespace A255090.P2073409971803581635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255091 (A374008 (n + 1)).toNat

end

end A255090.P2073409971803581635

/-!
# A255092: Least prime p such that p+n is product of (n+1) primes (with multiplicity).

The programs for A255092, there is no canonical definition to state claims against.
-/

/-! ## A255092.P5576451129966013255

`A156615(A293621(n+1))`
-/

namespace A255092.P5576451129966013255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156615 (A293621 (n + 1)).toNat

end

end A255092.P5576451129966013255

/-!
# A255093: Number of (n+2) X (n+2) 0..1 arrays with no 3 X 3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255093, there is no canonical definition to state claims against.
-/

/-! ## A255093.P6759747800004530664

`A255101(∑[4*n]+1)`
-/

namespace A255093.P6759747800004530664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255093.P6759747800004530664

/-! ## A255093.P6827214680383539975

`record[A003982(n)*A255101(n+1)]`
-/

namespace A255093.P6827214680383539975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A255101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255093.P6827214680383539975

/-! ## A255093.P11850071060721390261

`record[root(A255101(n+1), A113881(n+1))]`
-/

namespace A255093.P11850071060721390261
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A255101 (n + 1) : ℝ) ^ (1 / (A113881 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255093.P11850071060721390261

/-!
# A255094: Number of (n+2) X (1+2) 0..1 arrays with no 3 x 3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255094, the canonical program `A255094.P13211215144136688778` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A255094 has offset 1).

The definition of A255094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 263 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A255094.P13211215144136688778

`ogf((36+5x+61x^2-42x^3+19x^4-67x^5-58x^6-52x^7-26x^8+24x^9+38x^10-2x^11)/(1-2x+x^2-5x^3+2x^4-3x^5+2x^6+2x^7+2x^8+2x^9-2x^11))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A255094

/-- `ogf((36+5x+61x^2-42x^3+19x^4-67x^5-58x^6-52x^7-26x^8+24x^9+38x^10-2x^11)/(1-2x+x^2-5x^3+2x^4-3x^5+2x^6+2x^7+2x^8+2x^9-2x^11))` -/
def P13211215144136688778.Spec : Prop :=
  ∀ n, P13211215144136688778.a n = A255094 (n + 1)

theorem P13211215144136688778.correct : P13211215144136688778.Spec := by
  intro n
  simp only [A255094, Nat.add_sub_cancel]

end A255094

/-! ## A255094.P1296848208905295254

`A255101(∑[n]+1)`
-/

namespace A255094.P1296848208905295254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A255094.P1296848208905295254

namespace A255094

/-- `A255101(∑[n]+1)` -/
def P1296848208905295254.Spec : Prop :=
  ∀ n, P1296848208905295254.a n = A255094 (n + 1)

end A255094

/-! ## A255094.P10237353915187463103

`record[A010054(n)*A255101(n+1)]`
-/

namespace A255094.P10237353915187463103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255094.P10237353915187463103

namespace A255094

/-- `record[A010054(n)*A255101(n+1)]` -/
def P10237353915187463103.Spec : Prop :=
  ∀ n, P10237353915187463103.a n = A255094 (n + 1)

end A255094

/-! ## A255094.P8508850931053964084

`record[root(A255101(n+1), A007318(n))]`
-/

namespace A255094.P8508850931053964084
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A255101 (n + 1) : ℝ) ^ (1 / (A007318 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255094.P8508850931053964084

namespace A255094

/-- `record[root(A255101(n+1), A007318(n))]` -/
def P8508850931053964084.Spec : Prop :=
  ∀ n, P8508850931053964084.a n = (A255094 (n + 1) : ℝ)

end A255094

/-! ## A255094.P6444415773334191908

`record[gcd(A002262(n), A255101(n+1))]`
-/

namespace A255094.P6444415773334191908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255101 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255094.P6444415773334191908

namespace A255094

/-- `record[gcd(A002262(n), A255101(n+1))]` -/
def P6444415773334191908.Spec : Prop :=
  ∀ n, (P6444415773334191908.a n : ℤ) = A255094 (n + 1)

end A255094

/-!
# A255095: Number of (n+2)X(2+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255095, there is no canonical definition to state claims against.
-/

/-! ## A255095.P2318377634772672526

`A255101(∑[n+1]+2)`
-/

namespace A255095.P2318377634772672526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A255095.P2318377634772672526

/-! ## A255095.P13524768187597006767

`record[A010054(n)*A255101(n+2)]`
-/

namespace A255095.P13524768187597006767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A255101 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255095.P13524768187597006767

/-! ## A255095.P3876313338804562738

`record[gcd(A002262(n), A255101(n+2))]`
-/

namespace A255095.P3876313338804562738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A255101 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255095.P3876313338804562738

/-!
# A255096: Number of (n+2)X(3+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255096, there is no canonical definition to state claims against.
-/

/-! ## A255096.P3601601278437914745

`A255101(∑[n+2]+4)`
-/

namespace A255096.P3601601278437914745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A255096.P3601601278437914745

/-! ## A255096.P8233751087223852779

`record[A255101(n+4)/A126075(n)^4]`
-/

namespace A255096.P8233751087223852779
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255101 (n + 4) : ℚ) / (A126075 n ^ 4 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A255096.P8233751087223852779

/-!
# A255097: Number of (n+2)X(4+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255097, there is no canonical definition to state claims against.
-/

/-! ## A255097.P12483727361508147302

`A255101(A374004(n+1))`
-/

namespace A255097.P12483727361508147302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (A374004 (n + 1)).toNat

end

end A255097.P12483727361508147302

/-! ## A255097.P4967550204408471443

`A255101(A141214(n+1))`
-/

namespace A255097.P4967550204408471443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (A141214 (n + 1)).toNat

end

end A255097.P4967550204408471443

/-!
# A255098: Number of (n+2)X(5+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255098, there is no canonical definition to state claims against.
-/

/-! ## A255098.P15979354673553509546

`A255101(A374005(n+1))`
-/

namespace A255098.P15979354673553509546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (A374005 (n + 1)).toNat

end

end A255098.P15979354673553509546

/-!
# A255099: Number of (n+2)X(6+2) 0..1 arrays with no 3x3 subblock diagonal sum 1 and no antidiagonal sum 1 and no row sum 1 and no column sum 1.

The programs for A255099, there is no canonical definition to state claims against.
-/

/-! ## A255099.P14138801273146003208

`A255101(A374007(n+1))`
-/

namespace A255099.P14138801273146003208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255101 (A374007 (n + 1)).toNat

end

end A255099.P14138801273146003208

