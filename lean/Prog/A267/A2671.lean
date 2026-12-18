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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C011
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A267100: Self-inverse permutation of natural numbers: a(1) = 1, a(A080147(n)) = A080148(n), a(A080148(n)) = A080147(n).

The programs for A267100, there is no canonical definition to state claims against.
-/

/-! ## A267100.P13424936176769912963

`A000720(A267101(n+1))`
-/

namespace A267100.P13424936176769912963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A267101 (n + 1)).toNat

end

end A267100.P13424936176769912963

/-! ## A267100.P7285209637753327848

`∑{p}[A267101(n+1), A066328(#)]`
-/

namespace A267100.P7285209637753327848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A066328 p

end

end A267100.P7285209637753327848

/-! ## A267100.P5546465324517169625

`∑{d}[A267101(n+1), A344616(#)]`
-/

namespace A267100.P5546465324517169625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344616 d

end

end A267100.P5546465324517169625

/-! ## A267100.P15074633969251399045

`A049084(p?[A267099(n+1)])`
-/

namespace A267100.P15074633969251399045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A267100.P15074633969251399045

/-! ## A267100.P13413428994212369290

`A036234(A267101(n+1)-1)`
-/

namespace A267100.P13413428994212369290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A267101 (n + 1) - 1).toNat

end

end A267100.P13413428994212369290

/-! ## A267100.P13380172490864935975

`∏{p}[A267101(n+1), A055396(#)]`
-/

namespace A267100.P13380172490864935975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A055396 p

end

end A267100.P13380172490864935975

/-!
# A267101: 2 followed by permutation of odd primes, where each n-th prime of the form 4k+1 (A002144) has been replaced with the n-th prime of the form 4k+3 (A002145) and vice versa.

The programs for A267101, there is no canonical definition to state claims against.
-/

/-! ## A267101.P1561137535279295446

`A000040(A267100(n+1))`
-/

namespace A267101.P1561137535279295446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A267100 (n + 1)).toNat

end

end A267101.P1561137535279295446

/-! ## A267101.P14610355470220917515

`A267099(A000040(n+1))`
-/

namespace A267101.P14610355470220917515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (A000040 (n + 1)).toNat

end

end A267101.P14610355470220917515

/-! ## A267101.P12811104264073320865

`A332806(A332807(A267100(A332805(A332807(n+1)))))`
-/

namespace A267101.P12811104264073320865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A332807 (A267100 (A332805 (A332807 (n + 1)).toNat).toNat).toNat).toNat

end

end A267101.P12811104264073320865

/-! ## A267101.P17257499203175453121

`A108546(A332805(A267100(A332807(A332805(n+1)))))`
-/

namespace A267101.P17257499203175453121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108546 (A332805 (A267100 (A332807 (A332805 (n + 1)).toNat).toNat).toNat).toNat

end

end A267101.P17257499203175453121

/-! ## A267101.P3860413063178630791

`A354102(Δ[A007504(n)])+1`
-/

namespace A267101.P3860413063178630791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354102 (f1 (n + 1) - f1 n).toNat + 1

end

end A267101.P3860413063178630791

/-! ## A267101.P232457172643975074

`p?[A267099(n+1)]`
-/

namespace A267101.P232457172643975074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267101.P232457172643975074

/-! ## A267101.P2797621202036347298

`p?[∑{d}[n, A354102(#)]]`
-/

namespace A267101.P2797621202036347298
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A354102 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267101.P2797621202036347298

/-! ## A267101.P846897498292438035

`A267099(Δ[A007504(n)])`
-/

namespace A267101.P846897498292438035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (f1 (n + 1) - f1 n).toNat

end

end A267101.P846897498292438035

/-! ## A267101.P231727489341715207

`filter[A267099(n+1), A010051(#)]`
-/

namespace A267101.P231727489341715207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A267101.P231727489341715207

/-! ## A267101.P4275736656065353781

`filter[A267099(n+2), A080339(#)]`
-/

namespace A267101.P4275736656065353781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A267101.P4275736656065353781

/-!
# A267102: Inverse permutation to A265901.

The programs for A267102, there is no canonical definition to state claims against.
-/

/-! ## A267102.P1998267847908996131

`A162598(n+1)+A267104(n+1)-A265332(n+1)`
-/

namespace A267102.P1998267847908996131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162598 (n + 1) + (A267104 (n + 1) - A265332 (n + 1))

end

end A267102.P1998267847908996131

/-! ## A267102.P13797040157292392896

`A038722(A267104(1+n))`
-/

namespace A267102.P13797040157292392896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A267104 (1 + n)).toNat

end

end A267102.P13797040157292392896

/-! ## A267102.P2109515495369176826

`fo[A265901(n+1)-1]+1`
-/

namespace A267102.P2109515495369176826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265901 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267102.P2109515495369176826

/-! ## A267102.P14706525918210819519

`A267104(A265901(A267104(n+1)))`
-/

namespace A267102.P14706525918210819519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267104 (A265901 (A267104 (n + 1)).toNat).toNat

end

end A267102.P14706525918210819519

/-!
# A267103: Row 3 of A265903; numbers that occur exactly three times in A004001.

The programs for A267103, the canonical program `A267103.P16478775800267878693` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267103 has offset 1).

The definition of A267103 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A087686, A266109, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A267103.P16478775800267878693

`A087686(1+A266109(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A267103

/-- `A087686(1+A266109(n+1))` -/
def P16478775800267878693.Spec : Prop :=
  ∀ n, P16478775800267878693.a n = A267103 (n + 1)

theorem P16478775800267878693.correct : P16478775800267878693.Spec := by
  intro n
  simp only [A267103, Nat.add_sub_cancel]

end A267103

/-! ## A267103.P4685765527238194079

`A087686(1+A087686(1+A188163(n+1)))`
-/

namespace A267103.P4685765527238194079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087686 (1 + A087686 (1 + A188163 (n + 1)).toNat).toNat

end

end A267103.P4685765527238194079

namespace A267103

/-- `A087686(1+A087686(1+A188163(n+1)))` -/
def P4685765527238194079.Spec : Prop :=
  ∀ n, P4685765527238194079.a n = A267103 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4685765527238194079.correct : P4685765527238194079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267103] [A267103.P4685765527238194079.a, A267103.P16478775800267878693.a] [A087686, A087686.P3585357864765935205.a, A188163, A188163.P13573488480480723443.f1, A188163.P13573488480480723443.a, A266109, A266109.P2256653544982279907.a, A004001, A004001.P15027099775036681873.a]

end A267103

/-! ## A267103.P17088277353025058902

`A266188(A087686(A088359(A188163(n+1))))`
-/

namespace A267103.P17088277353025058902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266188 (A087686 (A088359 (A188163 (n + 1)).toNat).toNat).toNat

end

end A267103.P17088277353025058902

namespace A267103

/-- `A266188(A087686(A088359(A188163(n+1))))` -/
def P17088277353025058902.Spec : Prop :=
  ∀ n, P17088277353025058902.a n = A267103 (n + 1)

end A267103

/-! ## A267103.P13371327656956249109

`eq[3, A051135(n+1)]+1`
-/

namespace A267103.P13371327656956249109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051135 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A267103.P13371327656956249109

namespace A267103

/-- `eq[3, A051135(n+1)]+1` -/
def P13371327656956249109.Spec : Prop :=
  ∀ n, (P13371327656956249109.a n : ℤ) = A267103 (n + 1)

end A267103

/-! ## A267103.P12296439521660787100

`eq[3, A265332(n+1)]+1`
-/

namespace A267103.P12296439521660787100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A267103.P12296439521660787100

namespace A267103

/-- `eq[3, A265332(n+1)]+1` -/
def P12296439521660787100.Spec : Prop :=
  ∀ n, (P12296439521660787100.a n : ℤ) = A267103 (n + 1)

end A267103

/-! ## A267103.P9716131827239378727

`lt[A001221(5*(A051135(n+1)+2)), 2]+1`
-/

namespace A267103.P9716131827239378727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (5 * (A051135 (n + 1) + 2)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A267103.P9716131827239378727

namespace A267103

/-- `lt[A001221(5*(A051135(n+1)+2)), 2]+1` -/
def P9716131827239378727.Spec : Prop :=
  ∀ n, (P9716131827239378727.a n : ℤ) = A267103 (n + 1)

end A267103

/-! ## A267103.P16967897241276090153

`A004001(A266109(A266109(n+1)))`
-/

namespace A267103.P16967897241276090153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004001 (A266109 (A266109 (n + 1)).toNat).toNat

end

end A267103.P16967897241276090153

namespace A267103

/-- `A004001(A266109(A266109(n+1)))` -/
def P16967897241276090153.Spec : Prop :=
  ∀ n, P16967897241276090153.a n = A267103 (n + 1)

end A267103

/-!
# A267104: Inverse permutation to A265903.

The programs for A267104, there is no canonical definition to state claims against.
-/

/-! ## A267104.P5834706564287692371

`A265332(n+1)+A267102(n+1)-A162598(n+1)`
-/

namespace A267104.P5834706564287692371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265332 (n + 1) + (A267102 (n + 1) - A162598 (n + 1))

end

end A267104.P5834706564287692371

/-! ## A267104.P7093917921743019960

`A038722(A267102(n+1))`
-/

namespace A267104.P7093917921743019960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A267102 (n + 1)).toNat

end

end A267104.P7093917921743019960

/-! ## A267104.P9637320120230275670

`A061579(A267102(1+n)-1)+1`
-/

namespace A267104.P9637320120230275670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061579 (A267102 (1 + n) - 1).toNat + 1

end

end A267104.P9637320120230275670

/-! ## A267104.P9120392856563883729

`fo[A265903(n+1)-1]+1`
-/

namespace A267104.P9120392856563883729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265903 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267104.P9120392856563883729

/-!
# A267105: Permutation of natural numbers: a(1) = 1, a(A080147(n)) = 1+(2*a(n)), a(A080148(n)) = 2*a(n).

The programs for A267105, there is no canonical definition to state claims against.
-/

/-! ## A267105.P6878175274877996391

`fo[A267106(n+1)-1]+1`
-/

namespace A267105.P6878175274877996391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267106 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267105.P6878175274877996391

/-! ## A267105.P1794639927298630939

`A352725(A328869(n+1)%A330846(2*n+5))`
-/

namespace A267105.P1794639927298630939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352725 (Int.tmod (A328869 (n + 1)) (A330846 (2 * n + 5))).toNat

end

end A267105.P1794639927298630939

/-!
# A267106: Permutation of natural numbers: a(1) = 1, a(2n) = A080148(a(n)), a(2n+1) = A080147(a(n)).

The programs for A267106, there is no canonical definition to state claims against.
-/

/-! ## A267106.P18072748884013496603

`fo[A267105(n+1)-1]+1`
-/

namespace A267106.P18072748884013496603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267105 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267106.P18072748884013496603

/-!
# A267108: a(n) = A000120(A267111(n)).

The programs for A267108, there is no canonical definition to state claims against.
-/

/-! ## A267108.P716708678723193473

`A000120(A267111(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A267108.P716708678723193473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A267111 (n + 1)).toNat

end

end A267108.P716708678723193473

/-! ## A267108.P16126523469440513218

`A070939(n+1)-A267109(n+1)`
-/

namespace A267108.P16126523469440513218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A267109 (n + 1)

end

end A267108.P16126523469440513218

/-! ## A267108.P10416901580449323470

`∑{e}[A286538(1+n), #]`
-/

namespace A267108.P10416901580449323470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286538 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A267108.P10416901580449323470

/-! ## A267108.P6897121508568524379

`A113473(n+1)-A267109(n+1)`
-/

namespace A267108.P6897121508568524379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (n + 1) - A267109 (n + 1)

end

end A267108.P6897121508568524379

/-! ## A267108.P12560812983036161951

`A000120(n+1)+A080791(n+1)-A267109(n+1)`
-/

namespace A267108.P12560812983036161951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) + (A080791 (n + 1) - A267109 (n + 1))

end

end A267108.P12560812983036161951

/-! ## A267108.P8162972929200752933

`A256478(A276345(n+1))`
-/

namespace A267108.P8162972929200752933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256478 (A276345 (n + 1)).toNat

end

end A267108.P8162972929200752933

/-! ## A267108.P17616667934287663082

`A257249(A276343(n+1))`
-/

namespace A267108.P17616667934287663082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257249 (A276343 (n + 1)).toNat

end

end A267108.P17616667934287663082

/-! ## A267108.P10385534601242338751

`A290251(A276441(n+1))`
-/

namespace A267108.P10385534601242338751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290251 (A276441 (n + 1)).toNat

end

end A267108.P10385534601242338751

/-! ## A267108.P415639152229466106

`A001222(A286538(n+1)/2)+1`
-/

namespace A267108.P415639152229466106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A286538 (n + 1) : ℚ) / 2)).toNat + 1

end

end A267108.P415639152229466106

/-! ## A267108.P12771138379735442327

`A001222(A286538(n+1))`
-/

namespace A267108.P12771138379735442327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A286538 (n + 1)).toNat

end

end A267108.P12771138379735442327

/-! ## A267108.P17649455980527286592

`A080791(A233275(A276345(A088359(n+1))))`
-/

namespace A267108.P17649455980527286592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A233275 (A276345 (A088359 (n + 1)).toNat).toNat).toNat

end

end A267108.P17649455980527286592

/-! ## A267108.P2345041050653299718

`A253558(A269851(n+1))`
-/

namespace A267108.P2345041050653299718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253558 (A269851 (n + 1)).toNat

end

end A267108.P2345041050653299718

/-!
# A267109: a(n) = A080791(A267111(n)).

The programs for A267109, there is no canonical definition to state claims against.
-/

/-! ## A267109.P3640944555586077724

`A080791(A267111(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A267109.P3640944555586077724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A267111 (n + 1)).toNat

end

end A267109.P3640944555586077724

/-! ## A267109.P16435537293716403641

`A070939(n+1)-A267108(n+1)`
-/

namespace A267109.P16435537293716403641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A267108 (n + 1)

end

end A267109.P16435537293716403641

/-! ## A267109.P2650991231290472710

`A023416(A267111(1+n))`
-/

namespace A267109.P2650991231290472710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A267111 (1 + n)).toNat

end

end A267109.P2650991231290472710

/-! ## A267109.P7162772917791401684

`A113473(n+1)-A267108(n+1)`
-/

namespace A267109.P7162772917791401684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (n + 1) - A267108 (n + 1)

end

end A267109.P7162772917791401684

/-! ## A267109.P5180597603139081089

`A070939(n+1)-A000120(A267111(n+1))`
-/

namespace A267109.P5180597603139081089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (n + 1) - A000120 (A267111 (n + 1)).toNat

end

end A267109.P5180597603139081089

/-! ## A267109.P12784401574692352705

`A000120(n+1)+A080791(n+1)-A267108(n+1)`
-/

namespace A267109.P12784401574692352705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (n + 1) + (A080791 (n + 1) - A267108 (n + 1))

end

end A267109.P12784401574692352705

/-! ## A267109.P10401638449960932502

`A256479(A276345(n+1))`
-/

namespace A267109.P10401638449960932502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256479 (A276345 (n + 1)).toNat

end

end A267109.P10401638449960932502

/-! ## A267109.P16097295971269665913

`A257248(A276343(n+1))`
-/

namespace A267109.P16097295971269665913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257248 (A276343 (n + 1)).toNat

end

end A267109.P16097295971269665913

/-! ## A267109.P14239532167345955546

`A346633(A276445(n+1))`
-/

namespace A267109.P14239532167345955546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 (A276445 (n + 1)).toNat

end

end A267109.P14239532167345955546

/-! ## A267109.P2155951406461968455

`A253559(A269851(n+1))`
-/

namespace A267109.P2155951406461968455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253559 (A269851 (n + 1)).toNat

end

end A267109.P2155951406461968455

/-!
# A267110: If A051135(n) = 1, then a(n) = A004001(n) - 1, otherwise a(n) = n - A004001(n).

The programs for A267110, there is no canonical definition to state claims against.
-/

/-! ## A267110.P15679239703901679650

`A008676(A003056(A313754(n)²))`
-/

namespace A267110.P15679239703901679650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A003056 (A313754 n ^ 2).toNat).toNat

end

end A267110.P15679239703901679650

/-! ## A267110.P13445794685453345394

`Δ[A327932(A059966(n+1))+A002620(n)]`
-/

namespace A267110.P13445794685453345394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327932 (A059966 (n + 1)).toNat + A002620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A267110.P13445794685453345394

/-! ## A267110.P9733352388574805407

`A008615(lt[A064415(n+1), A124944(2*n+3)])`
-/

namespace A267110.P9733352388574805407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124944 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A267110.P9733352388574805407

/-! ## A267110.P2632408959541983408

`A252736(A355078(n+2))`
-/

namespace A267110.P2632408959541983408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A355078 (n + 2)).toNat

end

end A267110.P2632408959541983408

/-!
# A267111: Permutation of natural numbers: a(1) = 1, a(A087686(n)) = 2*a(n-1), a(A088359(n)) = 1+2*a(n), where A088359 and A087686 = numbers that occur only once (resp. more than once) in A004001, the Hofstadter-Conway $10000 sequence.

The programs for A267111, there is no canonical definition to state claims against.
-/

/-! ## A267111.P7774216819386273613

`A006068(A276445(n+1))`
-/

namespace A267111.P7774216819386273613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006068 (A276445 (n + 1)).toNat

end

end A267111.P7774216819386273613

/-! ## A267111.P10021183395125843589

`A054429(A276441(n+1))`
-/

namespace A267111.P10021183395125843589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054429 (A276441 (n + 1)).toNat

end

end A267111.P10021183395125843589

/-! ## A267111.P14078548282669953901

`A233275(A276343(n+1))`
-/

namespace A267111.P14078548282669953901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233275 (A276343 (n + 1)).toNat

end

end A267111.P14078548282669953901

/-! ## A267111.P10194826724328267052

`A233277(A276345(n+1))`
-/

namespace A267111.P10194826724328267052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233277 (A276345 (n + 1)).toNat

end

end A267111.P10194826724328267052

/-! ## A267111.P792433120046274924

`fo[A267112(n+1)-1]+1`
-/

namespace A267111.P792433120046274924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267112 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267111.P792433120046274924

/-! ## A267111.P9264334859724588363

`A233279(A276443(n+1))`
-/

namespace A267111.P9264334859724588363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233279 (A276443 (n + 1)).toNat

end

end A267111.P9264334859724588363

/-! ## A267111.P12953167645587759603

`xor(A092323(n+1), A276441(n+1))`
-/

namespace A267111.P12953167645587759603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A092323 (n + 1)) (A276441 (n + 1))

end

end A267111.P12953167645587759603

/-! ## A267111.P5373768480234221898

`A276441(A267112(A276441(A276441(A276442(n+1)))))`
-/

namespace A267111.P5373768480234221898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276441 (A267112 (A276441 (A276441 (A276442 (n + 1)).toNat).toNat).toNat).toNat

end

end A267111.P5373768480234221898

/-! ## A267111.P792584867540637748

`A276441(A267112(A276441(A267110(A088359(n+1)))))`
-/

namespace A267111.P792584867540637748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276441 (A267112 (A276441 (A267110 (A088359 (n + 1)).toNat).toNat).toNat).toNat

end

end A267111.P792584867540637748

/-! ## A267111.P4993387579164310929

`A252756(A269851(n+1))`
-/

namespace A267111.P4993387579164310929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252756 (A269851 (n + 1)).toNat

end

end A267111.P4993387579164310929

/-!
# A267112: Permutation of natural numbers: a(1) = 1; a(2n) = A087686(1+a(n)), a(2n+1) = A088359(a(n)), where A088359 and A087686 = numbers that occur only once (resp. more than once) in A004001.

The programs for A267112, there is no canonical definition to state claims against.
-/

/-! ## A267112.P118232400804065811

`A276446(A003188(n+1))`
-/

namespace A267112.P118232400804065811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276446 (A003188 (n + 1)).toNat

end

end A267112.P118232400804065811

/-! ## A267112.P13826015620507281363

`A276442(A054429(n+1))`
-/

namespace A267112.P13826015620507281363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276442 (A054429 (n + 1)).toNat

end

end A267112.P13826015620507281363

/-! ## A267112.P6530810997291288814

`A276344(A233276(n+1))`
-/

namespace A267112.P6530810997291288814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276344 (A233276 (n + 1)).toNat

end

end A267112.P6530810997291288814

/-! ## A267112.P5990558046484929966

`A276346(A233278(n+1))`
-/

namespace A267112.P5990558046484929966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276346 (A233278 (n + 1)).toNat

end

end A267112.P5990558046484929966

/-! ## A267112.P5882885797670942462

`fo[A267111(n+1)-1]+1`
-/

namespace A267112.P5882885797670942462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267111 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A267112.P5882885797670942462

/-! ## A267112.P12644597986222214719

`A276444(A233280(n+1))`
-/

namespace A267112.P12644597986222214719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276444 (A233280 (n + 1)).toNat

end

end A267112.P12644597986222214719

/-!
# A267113: Bitwise-OR of the exponents of all 4k+1 primes in the prime factorization of n.

The programs for A267113, the canonical program `A267113.P11830865160452597695` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267113 has offset 1).

The definition of A267113 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A170818, A267116, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A267113.P11830865160452597695

`A267116(A170818(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A267113

/-- `A267116(A170818(n+1))` -/
def P11830865160452597695.Spec : Prop :=
  ∀ n, P11830865160452597695.a n = A267113 (n + 1)

theorem P11830865160452597695.correct : P11830865160452597695.Spec := by
  intro n
  simp only [A267113, Nat.add_sub_cancel]

end A267113

/-! ## A267113.P12965876032314304517

`A260728(A332819(1+n))`
-/

namespace A267113.P12965876032314304517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 (A332819 (1 + n)).toNat

end

end A267113.P12965876032314304517

namespace A267113

/-- `A260728(A332819(1+n))` -/
def P12965876032314304517.Spec : Prop :=
  ∀ n, P12965876032314304517.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P11948674538429897031

`A260728(A267099(n+1))`
-/

namespace A267113.P11948674538429897031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260728 (A267099 (n + 1)).toNat

end

end A267113.P11948674538429897031

namespace A267113

/-- `A260728(A267099(n+1))` -/
def P11948674538429897031.Spec : Prop :=
  ∀ n, P11948674538429897031.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P13968117570726423276

`A000005(A170818(n+1)²)%A000005(A170818(n+1))`
-/

namespace A267113.P13968117570726423276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (A170818 (n + 1) ^ 2).toNat) (A000005 (A170818 (n + 1)).toNat)

end

end A267113.P13968117570726423276

namespace A267113

/-- `A000005(A170818(n+1)²)%A000005(A170818(n+1))` -/
def P13968117570726423276.Spec : Prop :=
  ∀ n, P13968117570726423276.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P15667327033907249262

`A046080(n+1)%A053670(A316074(n+1))`
-/

namespace A267113.P15667327033907249262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046080 (n + 1)) (A053670 (A316074 (n + 1)).toNat)

end

end A267113.P15667327033907249262

namespace A267113

/-- `A046080(n+1)%A053670(A316074(n+1))` -/
def P15667327033907249262.Spec : Prop :=
  ∀ n, P15667327033907249262.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P5884196782731820073

`A181391(A002654((n+1)²))`
-/

namespace A267113.P5884196782731820073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181391 (A002654 ((n + 1) ^ 2)).toNat

end

end A267113.P5884196782731820073

namespace A267113

/-- `A181391(A002654((n+1)²))` -/
def P5884196782731820073.Spec : Prop :=
  ∀ n, P5884196782731820073.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P8596981127401087888

`A023506(A286361((n+1)²))`
-/

namespace A267113.P8596981127401087888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023506 (A286361 ((n + 1) ^ 2)).toNat

end

end A267113.P8596981127401087888

namespace A267113

/-- `A023506(A286361((n+1)²))` -/
def P8596981127401087888.Spec : Prop :=
  ∀ n, P8596981127401087888.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P6538263571384108952

`A317682(A000925((n+1)²))`
-/

namespace A267113.P6538263571384108952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317682 (A000925 ((n + 1) ^ 2)).toNat

end

end A267113.P6538263571384108952

namespace A267113

/-- `A317682(A000925((n+1)²))` -/
def P6538263571384108952.Spec : Prop :=
  ∀ n, P6538263571384108952.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P13303285410113305431

`A124010(A256452((n+1)²)²)`
-/

namespace A267113.P13303285410113305431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A256452 ((n + 1) ^ 2) ^ 2).toNat

end

end A267113.P13303285410113305431

namespace A267113

/-- `A124010(A256452((n+1)²)²)` -/
def P13303285410113305431.Spec : Prop :=
  ∀ n, P13303285410113305431.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P8408678196980857536

`val(A000010(A000925((n+1)²)-1), 2)`
-/

namespace A267113.P8408678196980857536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000010 (A000925 ((n + 1) ^ 2) - 1).toNat).toNat 2

end

end A267113.P8408678196980857536

namespace A267113

/-- `val(A000010(A000925((n+1)²)-1), 2)` -/
def P8408678196980857536.Spec : Prop :=
  ∀ n, (P8408678196980857536.a n : ℤ) = A267113 (n + 1)

end A267113

/-! ## A267113.P4963228065534243622

`A001221(A000203(A000925((n+1)²)-1))`
-/

namespace A267113.P4963228065534243622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A000203 (A000925 ((n + 1) ^ 2) - 1).toNat).toNat

end

end A267113.P4963228065534243622

namespace A267113

/-- `A001221(A000203(A000925((n+1)²)-1))` -/
def P4963228065534243622.Spec : Prop :=
  ∀ n, P4963228065534243622.a n = A267113 (n + 1)

end A267113

/-! ## A267113.P16578405206380111457

`A000005(A170818((n+1)²))%A000005(A170818(n+1))`
-/

namespace A267113.P16578405206380111457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (A170818 ((n + 1) ^ 2)).toNat) (A000005 (A170818 (n + 1)).toNat)

end

end A267113.P16578405206380111457

namespace A267113

/-- `A000005(A170818((n+1)²))%A000005(A170818(n+1))` -/
def P16578405206380111457.Spec : Prop :=
  ∀ n, P16578405206380111457.a n = A267113 (n + 1)

end A267113

/-!
# A267114: Numbers n for which A001222(n) = A267115(n) + A267116(n).

The programs for A267114, the canonical program `A267114.P4443725254918860643` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267114 has offset 1).

The definition of A267114 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 171 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267114.P4443725254918860643

`eq[A052409(n²+1), A297155(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A267114

/-- `eq[A052409(n²+1), A297155(n+1)]+1` -/
def P4443725254918860643.Spec : Prop :=
  ∀ n, (P4443725254918860643.a n : ℤ) = A267114 (n + 1)

theorem P4443725254918860643.correct : P4443725254918860643.Spec := by
  intro n
  simp only [A267114, Nat.add_sub_cancel]

end A267114

/-! ## A267114.P10982636422145292526

`record[A008683(A066048(n+1))*A304233(n+1)]`
-/

namespace A267114.P10982636422145292526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A066048 (n + 1)).toNat * A304233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267114.P10982636422145292526

namespace A267114

/-- `record[A008683(A066048(n+1))*A304233(n+1)]` -/
def P10982636422145292526.Spec : Prop :=
  ∀ n, P10982636422145292526.a n = A267114 (n + 1)

end A267114

/-! ## A267114.P9268164488657101034

`record[gcd(A003418(n), A304233(n+3))]`
-/

namespace A267114.P9268164488657101034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003418 n) (A304233 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267114.P9268164488657101034

namespace A267114

/-- `record[gcd(A003418(n), A304233(n+3))]` -/
def P9268164488657101034.Spec : Prop :=
  ∀ n, (P9268164488657101034.a n : ℤ) = A267114 (n + 1)

end A267114

/-!
# A267115: Bitwise-AND of the exponents of primes in the prime factorization of n, a(1) = 0.

The programs for A267115, the canonical program `A267115.P12193593330384661215` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267115 has offset 1).

The definition of A267115 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267115.P12193593330384661215

`A329615(A238745(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A267115

/-- `A329615(A238745(1+n))` -/
def P12193593330384661215.Spec : Prop :=
  ∀ n, P12193593330384661215.a n = A267115 (n + 1)

theorem P12193593330384661215.correct : P12193593330384661215.Spec := by
  intro n
  simp only [A267115, Nat.add_sub_cancel]

end A267115

/-! ## A267115.P2562814088103924289

`and(A051904(n+1), A051904(A304180(n+1)))`
-/

namespace A267115.P2562814088103924289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051904 (n + 1)) (A051904 (A304180 (n + 1)).toNat)

end

end A267115.P2562814088103924289

namespace A267115

/-- `and(A051904(n+1), A051904(A304180(n+1)))` -/
def P2562814088103924289.Spec : Prop :=
  ∀ n, P2562814088103924289.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P17427483914724033232

`and(A051903(n+1), A051904(A105119(n+1)))`
-/

namespace A267115.P17427483914724033232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051903 (n + 1)) (A051904 (A105119 (n + 1)).toNat)

end

end A267115.P17427483914724033232

namespace A267115

/-- `and(A051903(n+1), A051904(A105119(n+1)))` -/
def P17427483914724033232.Spec : Prop :=
  ∀ n, P17427483914724033232.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P8897451842318838179

`and(A051903(n+1), A051904(A137502(n+1)))`
-/

namespace A267115.P8897451842318838179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051903 (n + 1)) (A051904 (A137502 (n + 1)).toNat)

end

end A267115.P8897451842318838179

namespace A267115

/-- `and(A051903(n+1), A051904(A137502(n+1)))` -/
def P8897451842318838179.Spec : Prop :=
  ∀ n, P8897451842318838179.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P16641287093989872390

`and(A051904(n+1), A051904(A066638(n+1)))`
-/

namespace A267115.P16641287093989872390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051904 (n + 1)) (A051904 (A066638 (n + 1)).toNat)

end

end A267115.P16641287093989872390

namespace A267115

/-- `and(A051904(n+1), A051904(A066638(n+1)))` -/
def P16641287093989872390.Spec : Prop :=
  ∀ n, P16641287093989872390.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P17154313027314700497

`and(A037916(A085079(n+1)), A051904(n+1))`
-/

namespace A267115.P17154313027314700497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037916 (A085079 (n + 1)).toNat) (A051904 (n + 1))

end

end A267115.P17154313027314700497

namespace A267115

/-- `and(A037916(A085079(n+1)), A051904(n+1))` -/
def P17154313027314700497.Spec : Prop :=
  ∀ n, P17154313027314700497.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P8207909805735796505

`and(A051903(n+1), A067029(A085079(n+1)))`
-/

namespace A267115.P8207909805735796505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051903 (n + 1)) (A067029 (A085079 (n + 1)).toNat)

end

end A267115.P8207909805735796505

namespace A267115

/-- `and(A051903(n+1), A067029(A085079(n+1)))` -/
def P8207909805735796505.Spec : Prop :=
  ∀ n, P8207909805735796505.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P2716027268919511246

`and(A001221(A124859(n+1)), A051904(n+1))`
-/

namespace A267115.P2716027268919511246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001221 (A124859 (n + 1)).toNat) (A051904 (n + 1))

end

end A267115.P2716027268919511246

namespace A267115

/-- `and(A001221(A124859(n+1)), A051904(n+1))` -/
def P2716027268919511246.Spec : Prop :=
  ∀ n, P2716027268919511246.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P13775950340948027372

`and(A051904(n+1), A135587(A069626(n+1)))`
-/

namespace A267115.P13775950340948027372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A051904 (n + 1)) (A135587 (A069626 (n + 1)).toNat)

end

end A267115.P13775950340948027372

namespace A267115

/-- `and(A051904(n+1), A135587(A069626(n+1)))` -/
def P13775950340948027372.Spec : Prop :=
  ∀ n, P13775950340948027372.a n = A267115 (n + 1)

end A267115

/-! ## A267115.P10706470948962030120

`and(A000030(A320390(n+1)), A052409(n+1))`
-/

namespace A267115.P10706470948962030120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000030 (A320390 (n + 1)).toNat) (A052409 (n + 1))

end

end A267115.P10706470948962030120

namespace A267115

/-- `and(A000030(A320390(n+1)), A052409(n+1))` -/
def P10706470948962030120.Spec : Prop :=
  ∀ n, P10706470948962030120.a n = A267115 (n + 1)

end A267115

/-!
# A267116: Bitwise-OR of the exponents of primes in the prime factorization of n.

The programs for A267116, the canonical program `A267116.P12094908723726519830` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267116 has offset 1).

The definition of A267116 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267116.P13229400404775587869

`A001222(n+1)-A268374(n+1)`
-/

namespace A267116.P13229400404775587869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A268374 (n + 1)

end

end A267116.P13229400404775587869

namespace A267116

/-- `A001222(n+1)-A268374(n+1)` -/
def P13229400404775587869.Spec : Prop :=
  ∀ n, P13229400404775587869.a n = A267116 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13229400404775587869.correct : P13229400404775587869.Spec := by
  intro n
  simp only [A267116, Nat.add_sub_cancel, A267116.P13229400404775587869.a, A267116.P12094908723726519830.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A087207, A087207.P11502774318173954539.a, A268374, A268374.P9921754921464293632.a, A293442, A293442.P10456637239250951956.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162642, A162642.P6212984874729219521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A162641, A162641.P7922189454188814525.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A267116

/-! ## A267116.P12094908723726519830

`A087207(A293442(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A267116

/-- `A087207(A293442(1+n))` -/
def P12094908723726519830.Spec : Prop :=
  ∀ n, P12094908723726519830.a n = A267116 (n + 1)

theorem P12094908723726519830.correct : P12094908723726519830.Spec := by
  intro n
  simp only [A267116, Nat.add_sub_cancel]

end A267116

/-! ## A267116.P5484407942504602728

`A329616(A238745(n+1))`
-/

namespace A267116.P5484407942504602728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329616 (A238745 (n + 1)).toNat

end

end A267116.P5484407942504602728

namespace A267116

/-- `A329616(A238745(n+1))` -/
def P5484407942504602728.Spec : Prop :=
  ∀ n, P5484407942504602728.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P6514673945081375056

`∑{p}[A293442(n+1), A048675(#)]`
-/

namespace A267116.P6514673945081375056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A048675 p

end

end A267116.P6514673945081375056

namespace A267116

/-- `∑{p}[A293442(n+1), A048675(#)]` -/
def P6514673945081375056.Spec : Prop :=
  ∀ n, P6514673945081375056.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P4189694047685488257

`A048675(∏{p}[A293442(n+1), #])`
-/

namespace A267116.P4189694047685488257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A267116.P4189694047685488257

namespace A267116

/-- `A048675(∏{p}[A293442(n+1), #])` -/
def P4189694047685488257.Spec : Prop :=
  ∀ n, P4189694047685488257.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P17845370718952225338

`Δ[A022559(n)]-A268374(n+1)`
-/

namespace A267116.P17845370718952225338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A268374 (n + 1)

end

end A267116.P17845370718952225338

namespace A267116

/-- `Δ[A022559(n)]-A268374(n+1)` -/
def P17845370718952225338.Spec : Prop :=
  ∀ n, P17845370718952225338.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P17020290021127751452

`A327041(A297404(n+1))`
-/

namespace A267116.P17020290021127751452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327041 (A297404 (n + 1)).toNat

end

end A267116.P17020290021127751452

namespace A267116

/-- `A327041(A297404(n+1))` -/
def P17020290021127751452.Spec : Prop :=
  ∀ n, P17020290021127751452.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P6974989853583594326

`or(A052409(n+1), A061395(A293514(n+1)))`
-/

namespace A267116.P6974989853583594326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A052409 (n + 1)) (A061395 (A293514 (n + 1)).toNat)

end

end A267116.P6974989853583594326

namespace A267116

/-- `or(A052409(n+1), A061395(A293514(n+1)))` -/
def P6974989853583594326.Spec : Prop :=
  ∀ n, P6974989853583594326.a n = A267116 (n + 1)

end A267116

/-! ## A267116.P4889129534802873465

`A051903((n+1)*A066636(A356191(n+1)))`
-/

namespace A267116.P4889129534802873465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 ((n + 1 : ℤ) * A066636 (A356191 (n + 1)).toNat).toNat

end

end A267116.P4889129534802873465

namespace A267116

/-- `A051903((n+1)*A066636(A356191(n+1)))` -/
def P4889129534802873465.Spec : Prop :=
  ∀ n, P4889129534802873465.a n = A267116 (n + 1)

end A267116

/-!
# A267117: Numbers m such that in their prime factorization m = p_1^e_1 * ... * p_k^e_k, there is no digit-position in the base-2 representation of the exponents e_1 .. e_k such that in that position all those exponents would have 1-bit.

The programs for A267117, the canonical program `A267117.P6292166155790615252` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267117 has offset 1).

The definition of A267117 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2824 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267117.P6292166155790615252

`eq[0, A267115(1+n)]+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A267117

/-- `eq[0, A267115(1+n)]+1` -/
def P6292166155790615252.Spec : Prop :=
  ∀ n, (P6292166155790615252.a n : ℤ) = A267117 (n + 1)

theorem P6292166155790615252.correct : P6292166155790615252.Spec := by
  intro n
  simp only [A267117, Nat.add_sub_cancel]

end A267117

/-! ## A267117.P18276478049545818098

`lt[A267115(n+1), 1]+1`
-/

namespace A267117.P18276478049545818098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267115 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A267117.P18276478049545818098

namespace A267117

/-- `lt[A267115(n+1), 1]+1` -/
def P18276478049545818098.Spec : Prop :=
  ∀ n, (P18276478049545818098.a n : ℤ) = A267117 (n + 1)

end A267117

/-! ## A267117.P4987699285668213403

`record[n+1-A166444(9*A267115(n+1))]`
-/

namespace A267117.P4987699285668213403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A166444 (9 * A267115 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267117.P4987699285668213403

namespace A267117

/-- `record[n+1-A166444(9*A267115(n+1))]` -/
def P4987699285668213403.Spec : Prop :=
  ∀ n, P4987699285668213403.a n = A267117 (n + 1)

end A267117

/-! ## A267117.P18399634488117000301

`record[(n+1)/A256483(6*A267115(n+1)+1)]`
-/

namespace A267117.P18399634488117000301
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A256483 (6 * A267115 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267117.P18399634488117000301

namespace A267117

/-- `record[(n+1)/A256483(6*A267115(n+1)+1)]` -/
def P18399634488117000301.Spec : Prop :=
  ∀ n, P18399634488117000301.a n = (A267117 (n + 1) : ℚ)

end A267117

/-! ## A267117.P2262795716555163322

`record[gcd(n+1, A267115(6*A267115(n+1)+1))]`
-/

namespace A267117.P2262795716555163322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A267115 (6 * A267115 (n + 1) + 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267117.P2262795716555163322

namespace A267117

/-- `record[gcd(n+1, A267115(6*A267115(n+1)+1))]` -/
def P2262795716555163322.Spec : Prop :=
  ∀ n, (P2262795716555163322.a n : ℤ) = A267117 (n + 1)

end A267117

/-! ## A267117.P17051836021536911246

`record[n+1-A000040(n+1)*A267115(n+1)]`
-/

namespace A267117.P17051836021536911246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A000040 (n + 1) * A267115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267117.P17051836021536911246

namespace A267117

/-- `record[n+1-A000040(n+1)*A267115(n+1)]` -/
def P17051836021536911246.Spec : Prop :=
  ∀ n, P17051836021536911246.a n = A267117 (n + 1)

end A267117

/-! ## A267117.P13561031026369336340

`record[(n+1)*A010816(A267115(n+1)²²)]`
-/

namespace A267117.P13561031026369336340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A010816 ((A267115 (n + 1) ^ 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267117.P13561031026369336340

namespace A267117

/-- `record[(n+1)*A010816(A267115(n+1)²²)]` -/
def P13561031026369336340.Spec : Prop :=
  ∀ n, P13561031026369336340.a n = A267117 (n + 1)

end A267117

/-!
# A267121: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with x*y*z*(x+9*y+11*z+10*w) a square, where x is a positive integer and y,z,w are nonnegative integers.

The programs for A267121, there is no canonical definition to state claims against.
-/

/-! ## A267121.P3972292045273618555

`∑{e}[A335934(A261876(n+1)), #]`
-/

namespace A267121.P3972292045273618555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335934 (A261876 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A267121.P3972292045273618555

/-! ## A267121.P18321654067660911227

`A351715(A261876(n+1))%A235815(3*(n+1))`
-/

namespace A267121.P18321654067660911227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351715 (A261876 (n + 1)).toNat) (A235815 (3 * (n + 1)))

end

end A267121.P18321654067660911227

/-! ## A267121.P6375338260044090629

`A258996(A261876(n+1))%A153724(n+2)`
-/

namespace A267121.P6375338260044090629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A258996 (A261876 (n + 1)).toNat) (A153724 (n + 2))

end

end A267121.P6375338260044090629

/-!
# A267124: Primitive practical numbers: practical numbers that are squarefree or practical numbers that when divided by any of its prime factors whose factorization exponent is greater than 1 is no longer practical.

The programs for A267124, there is no canonical definition to state claims against.
-/

/-! ## A267124.P4086863878179666623

`filter[A094229(1+n), A378454(#)]`
-/

namespace A267124.P4086863878179666623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094229 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P4086863878179666623

/-! ## A267124.P8156272518225497763

`filter[A305810(n+1), A378454(#)]`
-/

namespace A267124.P8156272518225497763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P8156272518225497763

/-! ## A267124.P5782544086374820159

`filter[A305904(n+1), A378454(#)]`
-/

namespace A267124.P5782544086374820159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P5782544086374820159

/-! ## A267124.P10207102981921570519

`filter[A305903(n+1), A378454(#)]`
-/

namespace A267124.P10207102981921570519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P10207102981921570519

/-! ## A267124.P16685589385114085156

`filter[A305801(n+1), A378454(#)]`
-/

namespace A267124.P16685589385114085156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P16685589385114085156

/-! ## A267124.P1398736059834133364

`filter[A305900(n+1), A378454(#)]`
-/

namespace A267124.P1398736059834133364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P1398736059834133364

/-! ## A267124.P16495313241181905285

`filter[A319704(n+1), A378454(#)]`
-/

namespace A267124.P16495313241181905285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P16495313241181905285

/-! ## A267124.P16168381179174258421

`filter[A319707(n+1), A378454(#)]`
-/

namespace A267124.P16168381179174258421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P16168381179174258421

/-! ## A267124.P12857822088525933643

`filter[A331304(n+1), A378454(#)]`
-/

namespace A267124.P12857822088525933643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P12857822088525933643

/-! ## A267124.P16086195911831280369

`filter[A379000(n+1), A378454(#)]`
-/

namespace A267124.P16086195911831280369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P16086195911831280369

/-! ## A267124.P8587745238754002427

`filter[A305890(n+1), A378454(#)]`
-/

namespace A267124.P8587745238754002427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P8587745238754002427

/-! ## A267124.P959233218352164676

`record[A378202(1+n)]`
-/

namespace A267124.P959233218352164676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378202 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267124.P959233218352164676

/-! ## A267124.P13706676630313154938

`record[A379325(1+n)]`
-/

namespace A267124.P13706676630313154938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379325 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267124.P13706676630313154938

/-! ## A267124.P9577360613963816726

`filter[A005153(n+1), A378454(#)]`
-/

namespace A267124.P9577360613963816726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P9577360613963816726

/-! ## A267124.P5784360659294502151

`record[A005153(n+1)/A377377(n+1)]`
-/

namespace A267124.P5784360659294502151
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005153 (n + 1) : ℚ) / (A377377 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267124.P5784360659294502151

/-! ## A267124.P7861503664494543289

`filter[A305901(n+1), A378454(#)]`
-/

namespace A267124.P7861503664494543289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P7861503664494543289

/-! ## A267124.P212916957211085803

`filter[A093891(n+1), A378454(#)]`
-/

namespace A267124.P212916957211085803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P212916957211085803

/-! ## A267124.P14335154939219563188

`filter[A318500(n+1), A378454(#)]`
-/

namespace A267124.P14335154939219563188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P14335154939219563188

/-! ## A267124.P6561258923446827139

`filter[A324401(n+1), A378454(#)]`
-/

namespace A267124.P6561258923446827139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P6561258923446827139

/-! ## A267124.P11637928218616097172

`filter[A305902(n+1), A378454(#)]`
-/

namespace A267124.P11637928218616097172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378454 (f1 j).toNat = 1) n)

end

end A267124.P11637928218616097172

/-!
# A267126: Triangle read by rows giving successive states of cellular automaton generated by "Rule 99" initiated with a single ON (black) cell.

The programs for A267126, there is no canonical definition to state claims against.
-/

/-! ## A267126.P15388546434110769024

`A266672(A020703(1+n)-1)`
-/

namespace A267126.P15388546434110769024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266672 (A020703 (1 + n) - 1).toNat

end

end A267126.P15388546434110769024

/-! ## A267126.P15235763357220333854

`A288473(A266786(2*n)+A135318(n))`
-/

namespace A267126.P15235763357220333854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288473 (A266786 (2 * n) + A135318 n).toNat

end

end A267126.P15235763357220333854

/-! ## A267126.P3337435869394128390

`A010060(and(A022706(n), A070865(3*(n+1))))`
-/

namespace A267126.P3337435869394128390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Int.land (A022706 n) (A070865 (3 * (n + 1)))).toNat

end

end A267126.P3337435869394128390

/-! ## A267126.P8721060619439140819

`A004585(A287915(n+2))`
-/

namespace A267126.P8721060619439140819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004585 (A287915 (n + 2)).toNat

end

end A267126.P8721060619439140819

/-! ## A267126.P5820727178039675686

`A114482(A275444(n))`
-/

namespace A267126.P5820727178039675686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114482 (A275444 n).toNat

end

end A267126.P5820727178039675686

/-!
# A267127: Binary representation of the n-th iteration of the "Rule 99" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267127, there is no canonical definition to state claims against.
-/

/-! ## A267127.P15971874008963148590

`A007088(A267128(n))`
-/

namespace A267127.P15971874008963148590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267128 n).toNat

end

end A267127.P15971874008963148590

/-! ## A267127.P4899621742317673849

`A185544(2*A267128(n))`
-/

namespace A267127.P4899621742317673849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267128 n).toNat

end

end A267127.P4899621742317673849

/-!
# A267129: Triangle read by rows giving successive states of cellular automaton generated by "Rule 101" initiated with a single ON (black) cell.

The programs for A267129, there is no canonical definition to state claims against.
-/

/-! ## A267129.P11280491504535234105

`A266619(A020703(1+n)-1)`
-/

namespace A267129.P11280491504535234105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266619 (A020703 (1 + n) - 1).toNat

end

end A267129.P11280491504535234105

/-! ## A267129.P18233411750560855638

`char[A020703(n+2)*A266619(n)]`
-/

namespace A267129.P18233411750560855638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020703 (n + 2) * A266619 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A267129.P18233411750560855638

/-! ## A267129.P8886644395833019720

`A071986(A302988(n+2))`
-/

namespace A267129.P8886644395833019720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071986 (A302988 (n + 2)).toNat

end

end A267129.P8886644395833019720

/-! ## A267129.P10427105528103332152

`A285196(A315271(n))`
-/

namespace A267129.P10427105528103332152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285196 (A315271 n).toNat

end

end A267129.P10427105528103332152

/-! ## A267129.P1204905946290334378

`A347312(A154353(n+5))`
-/

namespace A267129.P1204905946290334378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347312 (A154353 (n + 5)).toNat

end

end A267129.P1204905946290334378

/-!
# A267130: Binary representation of the n-th iteration of the "Rule 101" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267130, there is no canonical definition to state claims against.
-/

/-! ## A267130.P3183490411866709601

`A007088(A267131(n))`
-/

namespace A267130.P3183490411866709601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267131 n).toNat

end

end A267130.P3183490411866709601

/-! ## A267130.P11470952106900899355

`A185544(2*A267131(n))`
-/

namespace A267130.P11470952106900899355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267131 n).toNat

end

end A267130.P11470952106900899355

/-!
# A267131: Decimal representation of the n-th iteration of the "Rule 101" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267131, there is no canonical definition to state claims against.
-/

/-! ## A267131.P8098190289495271548

`A393320(A245062(n+1)+row(n))`
-/

namespace A267131.P8098190289495271548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393320 (A245062 (n + 1) + (SequenceMachineLib.triRow n : ℤ)).toNat

end

end A267131.P8098190289495271548

/-!
# A267133: a(n) = (1/n)(2/n)(3/n)...((n-1)/n) where (k/n) is the Kronecker symbol, n >= 1.

The programs for A267133, the canonical program `A267133.P17409310186168175534` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267133 has offset 1).

The definition of A267133 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A080339, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A267133.P17409310186168175534

`A057077(n+4)*A080339(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267133

/-- `A057077(n+4)*A080339(n+1)` -/
def P17409310186168175534.Spec : Prop :=
  ∀ n, P17409310186168175534.a n = A267133 (n + 1)

theorem P17409310186168175534.correct : P17409310186168175534.Spec := by
  intro n
  simp only [A267133, Nat.add_sub_cancel]

end A267133

/-! ## A267133.P11047771791682323556

`round((-1)^C(n, 2)/(1+∑{e}[n+1, #]))`
-/

namespace A267133.P11047771791682323556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((-1) ^ Nat.choose n 2 : ℚ) / ((1 + ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ))

end

end A267133.P11047771791682323556

namespace A267133

/-- `round((-1)^C(n, 2)/(1+∑{e}[n+1, #]))` -/
def P11047771791682323556.Spec : Prop :=
  ∀ n, P11047771791682323556.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P4867778005559600776

`(-1)^C(n, 2)*∑{e}[1+n, #]!%2`
-/

namespace A267133.P4867778005559600776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.choose n 2 * ((Nat.factorial (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) % 2 : ℕ) : ℤ)

end

end A267133.P4867778005559600776

namespace A267133

/-- `(-1)^C(n, 2)*∑{e}[1+n, #]!%2` -/
def P4867778005559600776.Spec : Prop :=
  ∀ n, P4867778005559600776.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P4582029134583770444

`(-C(C(2, ∑{e}[n+1, #]), 2))^floor(n/2)`
-/

namespace A267133.P4582029134583770444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-(Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2 : ℤ) : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A267133.P4582029134583770444

namespace A267133

/-- `(-C(C(2, ∑{e}[n+1, #]), 2))^floor(n/2)` -/
def P4582029134583770444.Spec : Prop :=
  ∀ n, P4582029134583770444.a n = (A267133 (n + 1) : ℚ)

end A267133

/-! ## A267133.P12540044973959637737

`((-(floor(n/∏{e}[n+1, n*#])%2))^∑[n])^abs(1-n)`
-/

namespace A267133.P12540044973959637737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-Int.tmod ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), n * Nat.factorization (f1 n) p : ℕ) : ℚ)⌋ 2) ^ (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) ^ (|1 - (n : ℤ)| : ℤ)

end

end A267133.P12540044973959637737

namespace A267133

/-- `((-(floor(n/∏{e}[n+1, n*#])%2))^∑[n])^abs(1-n)` -/
def P12540044973959637737.Spec : Prop :=
  ∀ n, P12540044973959637737.a n = (A267133 (n + 1) : ℚ)

end A267133

/-! ## A267133.P10446602631915746950

`A151763(n+1)^C(n, 2)`
-/

namespace A267133.P10446602631915746950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151763 (n + 1) ^ Nat.choose n 2

end

end A267133.P10446602631915746950

namespace A267133

/-- `A151763(n+1)^C(n, 2)` -/
def P10446602631915746950.Spec : Prop :=
  ∀ n, P10446602631915746950.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P7132198725336707546

`(-A010051(n+1))^C(n, 2)`
-/

namespace A267133.P7132198725336707546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-A010051 (n + 1)) ^ Nat.choose n 2

end

end A267133.P7132198725336707546

namespace A267133

/-- `(-A010051(n+1))^C(n, 2)` -/
def P7132198725336707546.Spec : Prop :=
  ∀ n, P7132198725336707546.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P12029679433015090992

`(A066247(n+1)-1)^C(n, 2)`
-/

namespace A267133.P12029679433015090992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066247 (n + 1) - 1) ^ Nat.choose n 2

end

end A267133.P12029679433015090992

namespace A267133

/-- `(A066247(n+1)-1)^C(n, 2)` -/
def P12029679433015090992.Spec : Prop :=
  ∀ n, P12029679433015090992.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P394484499063678864

`round((1-and(2, n))/A000005(n+1))`
-/

namespace A267133.P394484499063678864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A000005 (n + 1) : ℚ))

end

end A267133.P394484499063678864

namespace A267133

/-- `round((1-and(2, n))/A000005(n+1))` -/
def P394484499063678864.Spec : Prop :=
  ∀ n, P394484499063678864.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P10960137564362033086

`round((1-and(2, n))/A015999(n+1))`
-/

namespace A267133.P10960137564362033086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A015999 (n + 1) : ℚ))

end

end A267133.P10960137564362033086

namespace A267133

/-- `round((1-and(2, n))/A015999(n+1))` -/
def P10960137564362033086.Spec : Prop :=
  ∀ n, P10960137564362033086.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P5744696587865054890

`round((1-and(2, n))/A016007(n+1))`
-/

namespace A267133.P5744696587865054890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A016007 (n + 1) : ℚ))

end

end A267133.P5744696587865054890

namespace A267133

/-- `round((1-and(2, n))/A016007(n+1))` -/
def P5744696587865054890.Spec : Prop :=
  ∀ n, P5744696587865054890.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P10939123583064543300

`round((1-and(2, n))/A046523(n+1))`
-/

namespace A267133.P10939123583064543300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A046523 (n + 1) : ℚ))

end

end A267133.P10939123583064543300

namespace A267133

/-- `round((1-and(2, n))/A046523(n+1))` -/
def P10939123583064543300.Spec : Prop :=
  ∀ n, P10939123583064543300.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P2742002392528941729

`round((1-and(2, n))/A101296(n+1))`
-/

namespace A267133.P2742002392528941729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A101296 (n + 1) : ℚ))

end

end A267133.P2742002392528941729

namespace A267133

/-- `round((1-and(2, n))/A101296(n+1))` -/
def P2742002392528941729.Spec : Prop :=
  ∀ n, P2742002392528941729.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P8040073861673735991

`round((1-and(2, n))/(A001222(n+1)+1))`
-/

namespace A267133.P8040073861673735991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - (Nat.land 2 n : ℤ) : ℚ) / (A001222 (n + 1) + 1 : ℚ))

end

end A267133.P8040073861673735991

namespace A267133

/-- `round((1-and(2, n))/(A001222(n+1)+1))` -/
def P8040073861673735991.Spec : Prop :=
  ∀ n, P8040073861673735991.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P15689079003476782720

`A009001(n)*A080339(n+1)`
-/

namespace A267133.P15689079003476782720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009001 n * A080339 (n + 1)

end

end A267133.P15689079003476782720

namespace A267133

/-- `A009001(n)*A080339(n+1)` -/
def P15689079003476782720.Spec : Prop :=
  ∀ n, P15689079003476782720.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P14843022206048675354

`A080339(n+1)*A253414(n)`
-/

namespace A267133.P14843022206048675354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (n + 1) * A253414 n

end

end A267133.P14843022206048675354

namespace A267133

/-- `A080339(n+1)*A253414(n)` -/
def P14843022206048675354.Spec : Prop :=
  ∀ n, P14843022206048675354.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P13085154685839265751

`round(A057077(n)/A280583(n+1))`
-/

namespace A267133.P13085154685839265751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A057077 n : ℚ) / (A280583 (n + 1) : ℚ))

end

end A267133.P13085154685839265751

namespace A267133

/-- `round(A057077(n)/A280583(n+1))` -/
def P13085154685839265751.Spec : Prop :=
  ∀ n, P13085154685839265751.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P10605671673910095556

`A151763(n+1)+char[A151811(n)]`
-/

namespace A267133.P10605671673910095556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151811 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151763 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A267133.P10605671673910095556

namespace A267133

/-- `A151763(n+1)+char[A151811(n)]` -/
def P10605671673910095556.Spec : Prop :=
  ∀ n, P10605671673910095556.a n = A267133 (n + 1)

end A267133

/-! ## A267133.P15870456569199322962

`A151763(n+1)+char[A151812(n)]`
-/

namespace A267133.P15870456569199322962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151812 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151763 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A267133.P15870456569199322962

namespace A267133

/-- `A151763(n+1)+char[A151812(n)]` -/
def P15870456569199322962.Spec : Prop :=
  ∀ n, P15870456569199322962.a n = A267133 (n + 1)

end A267133

/-!
# A267134: a(n) = n minus the number of primes of form 6m + 1 that are less than n-th prime of form 6m - 1.

The programs for A267134, the canonical program `A267134.P15213870686594157141` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267134 has offset 1).

The definition of A267134 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267134.P9435828188973461770

`∑[2-Δ[A138969(n+1)]]`
-/

namespace A267134.P9435828188973461770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138969 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267134.P9435828188973461770

namespace A267134

/-- `∑[2-Δ[A138969(n+1)]]` -/
def P9435828188973461770.Spec : Prop :=
  ∀ n, P9435828188973461770.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P7705075627374925180

`∑[2-Δ[A133677(2+n)]]`
-/

namespace A267134.P7705075627374925180
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133677 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267134.P7705075627374925180

namespace A267134

/-- `∑[2-Δ[A133677(2+n)]]` -/
def P7705075627374925180.Spec : Prop :=
  ∀ n, P7705075627374925180.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P14055813537221986269

`∑[2-runs[A086360(2+n)]]`
-/

namespace A267134.P14055813537221986269
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086360 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267134.P14055813537221986269

namespace A267134

/-- `∑[2-runs[A086360(2+n)]]` -/
def P14055813537221986269.Spec : Prop :=
  ∀ n, P14055813537221986269.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P10429048577820567232

`2*(n+2)-A091177(n+2)`
-/

namespace A267134.P10429048577820567232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) - A091177 (n + 2)

end

end A267134.P10429048577820567232

namespace A267134

/-- `2*(n+2)-A091177(n+2)` -/
def P10429048577820567232.Spec : Prop :=
  ∀ n, P10429048577820567232.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P1505331594472693760

`2*(n+2)-A133677(n+3)`
-/

namespace A267134.P1505331594472693760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) - A133677 (n + 3)

end

end A267134.P1505331594472693760

namespace A267134

/-- `2*(n+2)-A133677(n+3)` -/
def P1505331594472693760.Spec : Prop :=
  ∀ n, P1505331594472693760.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P15213870686594157141

`Δ[n²]-eq[5, A039704(n+3)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267134

/-- `Δ[n²]-eq[5, A039704(n+3)]` -/
def P15213870686594157141.Spec : Prop :=
  ∀ n, P15213870686594157141.a n = A267134 (n + 1)

theorem P15213870686594157141.correct : P15213870686594157141.Spec := by
  intro n
  simp only [A267134, Nat.add_sub_cancel]

end A267134

/-! ## A267134.P16230980214108358965

`(2*n+3)%eq[5, A039704(n+1)]`
-/

namespace A267134.P16230980214108358965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 3) % SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267134.P16230980214108358965

namespace A267134

/-- `(2*n+3)%eq[5, A039704(n+1)]` -/
def P16230980214108358965.Spec : Prop :=
  ∀ n, (P16230980214108358965.a n : ℤ) = A267134 (n + 1)

end A267134

/-! ## A267134.P9031424983586944928

`a(n-1)+2-Δ[A091177(n+1)]` with `a(0)=1`
-/

namespace A267134.P9031424983586944928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 - (f1 (n + 1) - f1 n)

end

end A267134.P9031424983586944928

namespace A267134

/-- `a(n-1)+2-Δ[A091177(n+1)]` -/
def P9031424983586944928.Spec : Prop :=
  ∀ n, P9031424983586944928.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P8940937633548101856

`2*(n+1)-eq[2, A000040(n+2)%3]`
-/

namespace A267134.P8940937633548101856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 2)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A267134.P8940937633548101856

namespace A267134

/-- `2*(n+1)-eq[2, A000040(n+2)%3]` -/
def P8940937633548101856.Spec : Prop :=
  ∀ n, P8940937633548101856.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P17862156511315292902

`A112632(A138969(n+2))`
-/

namespace A267134.P17862156511315292902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112632 (A138969 (n + 2)).toNat

end

end A267134.P17862156511315292902

namespace A267134

/-- `A112632(A138969(n+2))` -/
def P17862156511315292902.Spec : Prop :=
  ∀ n, P17862156511315292902.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P13188141599164406827

`A174695(A091177(n+2))`
-/

namespace A267134.P13188141599164406827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174695 (A091177 (n + 2)).toNat

end

end A267134.P13188141599164406827

namespace A267134

/-- `A174695(A091177(n+2))` -/
def P13188141599164406827.Spec : Prop :=
  ∀ n, P13188141599164406827.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P3438807515766204797

`A321856(A003627(n+2)-1)`
-/

namespace A267134.P3438807515766204797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321856 (A003627 (n + 2) - 1).toNat

end

end A267134.P3438807515766204797

namespace A267134

/-- `A321856(A003627(n+2)-1)` -/
def P3438807515766204797.Spec : Prop :=
  ∀ n, P3438807515766204797.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P879298196623281538

`1-A340763(A007528(n+1))+n`
-/

namespace A267134.P879298196623281538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A340763 (A007528 (n + 1)).toNat + (n : ℤ)

end

end A267134.P879298196623281538

namespace A267134

/-- `1-A340763(A007528(n+1))+n` -/
def P879298196623281538.Spec : Prop :=
  ∀ n, P879298196623281538.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P16216567321000413127

`n+1-A340763(A045309(n+3))`
-/

namespace A267134.P16216567321000413127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A340763 (A045309 (n + 3)).toNat

end

end A267134.P16216567321000413127

namespace A267134

/-- `n+1-A340763(A045309(n+3))` -/
def P16216567321000413127.Spec : Prop :=
  ∀ n, P16216567321000413127.a n = A267134 (n + 1)

end A267134

/-! ## A267134.P6861819027599193399

`A065475(2*(n+1))-A138969(n+2)`
-/

namespace A267134.P6861819027599193399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (2 * (n + 1)) - A138969 (n + 2)

end

end A267134.P6861819027599193399

namespace A267134

/-- `A065475(2*(n+1))-A138969(n+2)` -/
def P6861819027599193399.Spec : Prop :=
  ∀ n, P6861819027599193399.a n = A267134 (n + 1)

end A267134

/-!
# A267135: a(n) = n minus the number of primes of form 4m + 1 that are less than n-th prime of form 4m + 3.

The programs for A267135, the canonical program `A267135.P1163518685697158345` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267135 has offset 1).

The definition of A267135 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267135.P9312930344826350847

`∑[2-runs[A267098(n+1)]]`
-/

namespace A267135.P9312930344826350847
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267098 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267135.P9312930344826350847

namespace A267135

/-- `∑[2-runs[A267098(n+1)]]` -/
def P9312930344826350847.Spec : Prop :=
  ∀ n, P9312930344826350847.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P1163518685697158345

`2*(n+1)-A138971(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A267135

/-- `2*(n+1)-A138971(n+1)` -/
def P1163518685697158345.Spec : Prop :=
  ∀ n, P1163518685697158345.a n = A267135 (n + 1)

theorem P1163518685697158345.correct : P1163518685697158345.Spec := by
  intro n
  simp only [A267135, Nat.add_sub_cancel]

end A267135

/-! ## A267135.P13113214462464343320

`2*n+3-A080148(n+1)`
-/

namespace A267135.P13113214462464343320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (3 - A080148 (n + 1))

end

end A267135.P13113214462464343320

namespace A267135

/-- `2*n+3-A080148(n+1)` -/
def P13113214462464343320.Spec : Prop :=
  ∀ n, P13113214462464343320.a n = A267135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13113214462464343320.correct : P13113214462464343320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267135] [A267135.P13113214462464343320.a, A267135.P1163518685697158345.a] [A080148, A080148.P13293786807354433186.a, A138971, A138971.P9215069637274798657.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A267135

/-! ## A267135.P15590606715349666804

`A038698(A080148(n+1))`
-/

namespace A267135.P15590606715349666804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038698 (A080148 (n + 1)).toNat

end

end A267135.P15590606715349666804

namespace A267135

/-- `A038698(A080148(n+1))` -/
def P15590606715349666804.Spec : Prop :=
  ∀ n, P15590606715349666804.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P8569604659442004750

`A144396(n+1)-A080148(n+1)`
-/

namespace A267135.P8569604659442004750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1) - A080148 (n + 1)

end

end A267135.P8569604659442004750

namespace A267135

/-- `A144396(n+1)-A080148(n+1)` -/
def P8569604659442004750.Spec : Prop :=
  ∀ n, P8569604659442004750.a n = A267135 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8569604659442004750.correct : P8569604659442004750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267135] [A267135.P8569604659442004750.a, A267135.P1163518685697158345.a] [A080148, A080148.P13293786807354433186.a, A138971, A138971.P9215069637274798657.a, A144396, A144396.P18396969748453668116.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A267135

/-! ## A267135.P12898280273496206251

`A144396(n+1)-A332807(2*(n+1))`
-/

namespace A267135.P12898280273496206251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1) - A332807 (2 * (n + 1))

end

end A267135.P12898280273496206251

namespace A267135

/-- `A144396(n+1)-A332807(2*(n+1))` -/
def P12898280273496206251.Spec : Prop :=
  ∀ n, P12898280273496206251.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P12067701621499553226

`A317439(n+2)-A332807(2*(n+1))`
-/

namespace A267135.P12067701621499553226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 2) - A332807 (2 * (n + 1))

end

end A267135.P12067701621499553226

namespace A267135

/-- `A317439(n+2)-A332807(2*(n+1))` -/
def P12067701621499553226.Spec : Prop :=
  ∀ n, P12067701621499553226.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P4630828794067588968

`A020725(n+1)-A138971(n+1)+n`
-/

namespace A267135.P4630828794067588968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (n + 1) - A138971 (n + 1) + (n : ℤ)

end

end A267135.P4630828794067588968

namespace A267135

/-- `A020725(n+1)-A138971(n+1)+n` -/
def P4630828794067588968.Spec : Prop :=
  ∀ n, P4630828794067588968.a n = A267135 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4630828794067588968.correct : P4630828794067588968.Spec := by
  intro n
  simp only [A267135, Nat.add_sub_cancel, A267135.P4630828794067588968.a, A267135.P1163518685697158345.a, A020725, A020725.P9662279067013051637.a, A138971, A138971.P9215069637274798657.a, A080148, A080148.P13293786807354433186.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A267135

/-! ## A267135.P7754605094217552602

`A004277(n+1)+1-A332807(2*(n+1))`
-/

namespace A267135.P7754605094217552602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) + (1 - A332807 (2 * (n + 1)))

end

end A267135.P7754605094217552602

namespace A267135

/-- `A004277(n+1)+1-A332807(2*(n+1))` -/
def P7754605094217552602.Spec : Prop :=
  ∀ n, P7754605094217552602.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P2534623718792169692

`A005843(n+1)+1-A332807(2*(n+1))`
-/

namespace A267135.P2534623718792169692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) + (1 - A332807 (2 * (n + 1)))

end

end A267135.P2534623718792169692

namespace A267135

/-- `A005843(n+1)+1-A332807(2*(n+1))` -/
def P2534623718792169692.Spec : Prop :=
  ∀ n, P2534623718792169692.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P17603986365641652344

`A317440(n+2)-(A332807(2*(n+1))+1)`
-/

namespace A267135.P17603986365641652344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 2) - (A332807 (2 * (n + 1)) + 1)

end

end A267135.P17603986365641652344

namespace A267135

/-- `A317440(n+2)-(A332807(2*(n+1))+1)` -/
def P17603986365641652344.Spec : Prop :=
  ∀ n, P17603986365641652344.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P8374383700109794378

`A317440(n+1)+1-A332807(A317440(n+1))`
-/

namespace A267135.P8374383700109794378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) + (1 - A332807 (A317440 (n + 1)).toNat)

end

end A267135.P8374383700109794378

namespace A267135

/-- `A317440(n+1)+1-A332807(A317440(n+1))` -/
def P8374383700109794378.Spec : Prop :=
  ∀ n, P8374383700109794378.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P8767724368661256574

`2*n-eq[1, A023506(n+1)]+2`
-/

namespace A267135.P8767724368661256574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023506 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) + 2

end

end A267135.P8767724368661256574

namespace A267135

/-- `2*n-eq[1, A023506(n+1)]+2` -/
def P8767724368661256574.Spec : Prop :=
  ∀ n, P8767724368661256574.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P6468527408009227748

`2*(n+1)-lt[2, A039702(n+1)]`
-/

namespace A267135.P6468527408009227748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ)

end

end A267135.P6468527408009227748

namespace A267135

/-- `2*(n+1)-lt[2, A039702(n+1)]` -/
def P6468527408009227748.Spec : Prop :=
  ∀ n, P6468527408009227748.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P16205429554661689871

`2*n+1-eq[2, and(2, A000040(n+2))]`
-/

namespace A267135.P16205429554661689871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A000040 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A267135.P16205429554661689871

namespace A267135

/-- `2*n+1-eq[2, and(2, A000040(n+2))]` -/
def P16205429554661689871.Spec : Prop :=
  ∀ n, P16205429554661689871.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P15971085156296598409

`A005408(n+1)-A000720(p?[4*n-1])`
-/

namespace A267135.P15971085156296598409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (n + 1) - A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A267135.P15971085156296598409

namespace A267135

/-- `A005408(n+1)-A000720(p?[4*n-1])` -/
def P15971085156296598409.Spec : Prop :=
  ∀ n, P15971085156296598409.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P7963451814571399760

`A066520(A002145(n+1))`
-/

namespace A267135.P7963451814571399760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066520 (A002145 (n + 1)).toNat

end

end A267135.P7963451814571399760

namespace A267135

/-- `A066520(A002145(n+1))` -/
def P7963451814571399760.Spec : Prop :=
  ∀ n, P7963451814571399760.a n = A267135 (n + 1)

end A267135

/-! ## A267135.P17887601171854462440

`A292378(A045326(n+2))`
-/

namespace A267135.P17887601171854462440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292378 (A045326 (n + 2)).toNat

end

end A267135.P17887601171854462440

namespace A267135

/-- `A292378(A045326(n+2))` -/
def P17887601171854462440.Spec : Prop :=
  ∀ n, P17887601171854462440.a n = A267135 (n + 1)

end A267135

/-!
# A267136: Triangle read by rows giving successive states of cellular automaton generated by "Rule 103" initiated with a single ON (black) cell.

The programs for A267136, there is no canonical definition to state claims against.
-/

/-! ## A267136.P334933395704388428

`A266786(A020703(n+1)-1)`
-/

namespace A267136.P334933395704388428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266786 (A020703 (n + 1) - 1).toNat

end

end A267136.P334933395704388428

/-! ## A267136.P4629300004191411558

`A030308(A000005(n+1)*A053282(2*n+1))`
-/

namespace A267136.P4629300004191411558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A000005 (n + 1) * A053282 (2 * n + 1)).toNat

end

end A267136.P4629300004191411558

/-! ## A267136.P6528403510359843141

`A328102(A328093(n+1)-A328084(n+2))`
-/

namespace A267136.P6528403510359843141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328102 (A328093 (n + 1) - A328084 (n + 2)).toNat

end

end A267136.P6528403510359843141

/-! ## A267136.P11310529899048336330

`and(A144406(n+1), A272680(A186726(n)))`
-/

namespace A267136.P11310529899048336330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A144406 (n + 1)) (A272680 (A186726 n).toNat)

end

end A267136.P11310529899048336330

/-! ## A267136.P1995053684264134316

`A127239(A199889(n+2))`
-/

namespace A267136.P1995053684264134316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127239 (A199889 (n + 2)).toNat

end

end A267136.P1995053684264134316

/-!
# A267137: Numbers of the form x^2 + x + x*y + y + y^2 where x and y are integers.

The programs for A267137, the canonical program `A267137.P18034840649141291006` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267137 has offset 1).

The definition of A267137 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267137.P18034840649141291006

`lt[0, A005882(n)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A267137

/-- `lt[0, A005882(n)]` -/
def P18034840649141291006.Spec : Prop :=
  ∀ n, (P18034840649141291006.a n : ℤ) = A267137 (n + 1)

theorem P18034840649141291006.correct : P18034840649141291006.Spec := by
  intro n
  simp only [A267137, Nat.add_sub_cancel]

end A267137

/-! ## A267137.P11751065632676740637

`lt[0, A033687(n)]`
-/

namespace A267137.P11751065632676740637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267137.P11751065632676740637

namespace A267137

/-- `lt[0, A033687(n)]` -/
def P11751065632676740637.Spec : Prop :=
  ∀ n, (P11751065632676740637.a n : ℤ) = A267137 (n + 1)

end A267137

/-! ## A267137.P6132919037408982193

`lt[0, abs(A000731(n))]`
-/

namespace A267137.P6132919037408982193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000731 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267137.P6132919037408982193

namespace A267137

/-- `lt[0, abs(A000731(n))]` -/
def P6132919037408982193.Spec : Prop :=
  ∀ n, (P6132919037408982193.a n : ℤ) = A267137 (n + 1)

end A267137

/-! ## A267137.P10652157415566833773

`lt[0, A129576(n)]`
-/

namespace A267137.P10652157415566833773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129576 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267137.P10652157415566833773

namespace A267137

/-- `lt[0, A129576(n)]` -/
def P10652157415566833773.Spec : Prop :=
  ∀ n, (P10652157415566833773.a n : ℤ) = A267137 (n + 1)

end A267137

/-! ## A267137.P4699945973199021162

`lt[0, abs(A227696(n))]`
-/

namespace A267137.P4699945973199021162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A227696 n|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267137.P4699945973199021162

namespace A267137

/-- `lt[0, abs(A227696(n))]` -/
def P4699945973199021162.Spec : Prop :=
  ∀ n, (P4699945973199021162.a n : ℤ) = A267137 (n + 1)

end A267137

/-! ## A267137.P8105265661924017603

`lt[0, A122861(n)²]`
-/

namespace A267137.P8105265661924017603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122861 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A267137.P8105265661924017603

namespace A267137

/-- `lt[0, A122861(n)²]` -/
def P8105265661924017603.Spec : Prop :=
  ∀ n, (P8105265661924017603.a n : ℤ) = A267137 (n + 1)

end A267137

/-! ## A267137.P11664947987771365528

`A002264(A202822(n+1))`
-/

namespace A267137.P11664947987771365528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A202822 (n + 1)).toNat

end

end A267137.P11664947987771365528

namespace A267137

/-- `A002264(A202822(n+1))` -/
def P11664947987771365528.Spec : Prop :=
  ∀ n, P11664947987771365528.a n = A267137 (n + 1)

end A267137

/-!
# A267138: Binary representation of the n-th iteration of the "Rule 103" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267138, there is no canonical definition to state claims against.
-/

/-! ## A267138.P9102017280179487932

`A007088(A267139(n))`
-/

namespace A267138.P9102017280179487932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267139 n).toNat

end

end A267138.P9102017280179487932

/-!
# A267141: Number of weeks in n! seconds, for n >= 10.

The programs for A267141, the canonical program `A267141.P9990484793633317975` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267141 has offset 10).

The definition of A267141 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A267141.P9990484793633317975

`6*A051431(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267141

/-- `6*A051431(n)` -/
def P9990484793633317975.Spec : Prop :=
  ∀ n, P9990484793633317975.a n = A267141 (n + 10)

theorem P9990484793633317975.correct : P9990484793633317975.Spec := by
  intro n
  simp only [A267141, Nat.add_sub_cancel]

end A267141

/-! ## A267141.P16705577101429004885

`∏[1+a(n-1)]` with `a(0)=6, a(1)=11`
-/

namespace A267141.P16705577101429004885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 11] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A267141.P16705577101429004885

namespace A267141

/-- `∏[1+a(n-1)]` -/
def P16705577101429004885.Spec : Prop :=
  ∀ n, (P16705577101429004885.a n : ℤ) = A267141 (n + 10)

end A267141

/-! ## A267141.P16636339669152642698

`(10+n)*a(n-1)` with `a(0)=6`
-/

namespace A267141.P16636339669152642698
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  (10 + n) * a (n - 1)

end

end A267141.P16636339669152642698

namespace A267141

/-- `(10+n)*a(n-1)` -/
def P16636339669152642698.Spec : Prop :=
  ∀ n, (P16636339669152642698.a n : ℤ) = A267141 (n + 10)

end A267141

/-! ## A267141.P7126509335627658103

`6*n!*C(n+10, 10)`
-/

namespace A267141.P7126509335627658103
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (Nat.factorial n * Nat.choose (n + 10) 10)

end

end A267141.P7126509335627658103

namespace A267141

/-- `6*n!*C(n+10, 10)` -/
def P7126509335627658103.Spec : Prop :=
  ∀ n, (P7126509335627658103.a n : ℤ) = A267141 (n + 10)

end A267141

/-! ## A267141.P17898109043658971134

`6*∏[3*3%(n+3)+n+1]`
-/

namespace A267141.P17898109043658971134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (3 % (n + 3)) + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A267141.P17898109043658971134

namespace A267141

/-- `6*∏[3*3%(n+3)+n+1]` -/
def P17898109043658971134.Spec : Prop :=
  ∀ n, (P17898109043658971134.a n : ℤ) = A267141 (n + 10)

end A267141

/-! ## A267141.P2547954266464091092

`∏[A008619(2*a(n-1))]` with `a(0)=6, a(1)=11`
-/

namespace A267141.P2547954266464091092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 11] fun n f1 =>
  A008619 (2 * f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A267141.P2547954266464091092

namespace A267141

/-- `∏[A008619(2*a(n-1))]` -/
def P2547954266464091092.Spec : Prop :=
  ∀ n, P2547954266464091092.a n = A267141 (n + 10)

end A267141

/-!
# A267142: The characteristic function of the multiples of 9.

The programs for A267142, the canonical program `A267142.P11373621394525276514` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267142 has offset 0).

The definition of A267142 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A267142.P11373621394525276514

`ogf(1/(1-x^9))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267142

/-- `ogf(1/(1-x^9))` -/
def P11373621394525276514.Spec : Prop :=
  ∀ n, P11373621394525276514.a n = A267142 n

theorem P11373621394525276514.correct : P11373621394525276514.Spec := by
  intro n
  simp only [A267142]

end A267142

/-!
# A267143: Primes q such that Sum_(q-1; i=1..m) e(i)/p(i) is an integer k, where the prime factorization of n is Product_(n; i=1..m) p(i)^e(i).

The programs for A267143, there is no canonical definition to state claims against.
-/

/-! ## A267143.P8816887060990234866

`p?[A072873(n+2)+1]`
-/

namespace A267143.P8816887060990234866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072873 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267143.P8816887060990234866

/-! ## A267143.P7708821677423086182

`p?[record[or(1, A327939(n+1))]]`
-/

namespace A267143.P7708821677423086182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A327939 (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A267143.P7708821677423086182

/-! ## A267143.P6873258336134618968

`record[A006530(A327939(4*(n+1))+1)]`
-/

namespace A267143.P6873258336134618968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A327939 (4 * (n + 1)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A267143.P6873258336134618968

/-!
# A267144: Octagonal numbers with prime indices.

The programs for A267144, the canonical program `A267144.P16510657683815295351` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267144 has offset 1).

The definition of A267144 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A267144.P8792832635362569857

`A000040(n+1)*(3*A000040(n+1)-2)`
-/

namespace A267144.P8792832635362569857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (3 * A000040 (n + 1) - 2)

end

end A267144.P8792832635362569857

namespace A267144

/-- `A000040(n+1)*(3*A000040(n+1)-2)` -/
def P8792832635362569857.Spec : Prop :=
  ∀ n, P8792832635362569857.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8792832635362569857.correct : P8792832635362569857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P8792832635362569857.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a]

end A267144

/-! ## A267144.P16510657683815295351

`A000567(A000040(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267144

/-- `A000567(A000040(n+1))` -/
def P16510657683815295351.Spec : Prop :=
  ∀ n, P16510657683815295351.a n = A267144 (n + 1)

theorem P16510657683815295351.correct : P16510657683815295351.Spec := by
  intro n
  simp only [A267144, Nat.add_sub_cancel]

end A267144

/-! ## A267144.P3357222606628821912

`floor((3*A006093(n+1)+2)²/3)`
-/

namespace A267144.P3357222606628821912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 * A006093 (n + 1) + 2) ^ 2 : ℚ) / 3⌋

end

end A267144.P3357222606628821912

namespace A267144

/-- `floor((3*A006093(n+1)+2)²/3)` -/
def P3357222606628821912.Spec : Prop :=
  ∀ n, P3357222606628821912.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P6411204996088377626

`2*((1-A001748(n+1))²-1)/6`
-/

namespace A267144.P6411204996088377626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * ((1 - A001748 (n + 1)) ^ 2 - 1) : ℚ) / 6

end

end A267144.P6411204996088377626

namespace A267144

/-- `2*((1-A001748(n+1))²-1)/6` -/
def P6411204996088377626.Spec : Prop :=
  ∀ n, P6411204996088377626.a n = (A267144 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6411204996088377626.correct : P6411204996088377626.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P6411204996088377626.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A001748, A001748.P16019639290970068825.a]

end A267144

/-! ## A267144.P12816455303012627973

`A117961(n+1)+A036689(n+1)`
-/

namespace A267144.P12816455303012627973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117961 (n + 1) + A036689 (n + 1)

end

end A267144.P12816455303012627973

namespace A267144

/-- `A117961(n+1)+A036689(n+1)` -/
def P12816455303012627973.Spec : Prop :=
  ∀ n, P12816455303012627973.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P6740900457675023484

`A179262(n+1)+A005722(n+1)`
-/

namespace A267144.P6740900457675023484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179262 (n + 1) + A005722 (n + 1)

end

end A267144.P6740900457675023484

namespace A267144

/-- `A179262(n+1)+A005722(n+1)` -/
def P6740900457675023484.Spec : Prop :=
  ∀ n, P6740900457675023484.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6740900457675023484.correct : P6740900457675023484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P6740900457675023484.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A005722, A005722.P9626108162633457683.a, A179262, A179262.P11823652442846910111.a]

end A267144

/-! ## A267144.P11177421847570586833

`A179545(n+1)+A116995(n+1)`
-/

namespace A267144.P11177421847570586833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179545 (n + 1) + A116995 (n + 1)

end

end A267144.P11177421847570586833

namespace A267144

/-- `A179545(n+1)+A116995(n+1)` -/
def P11177421847570586833.Spec : Prop :=
  ∀ n, P11177421847570586833.a n = A267144 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11177421847570586833.correct : P11177421847570586833.Spec := by
  intro n
  simp only [A267144, Nat.add_sub_cancel, A267144.P11177421847570586833.a, A267144.P16510657683815295351.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A116995, A116995.P12832703324765891542.a, A179545, A179545.P8571900986108654706.a, A000326, A000326.P15785277619453972366.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A267144

/-! ## A267144.P2658658993194859058

`A060429(n+1)-A110833(n+1)`
-/

namespace A267144.P2658658993194859058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060429 (n + 1) - A110833 (n + 1)

end

end A267144.P2658658993194859058

namespace A267144

/-- `A060429(n+1)-A110833(n+1)` -/
def P2658658993194859058.Spec : Prop :=
  ∀ n, P2658658993194859058.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2658658993194859058.correct : P2658658993194859058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P2658658993194859058.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A060429, A060429.P17554722288178337545.a, A110833, A110833.P2318291333998140493.a]

end A267144

/-! ## A267144.P3936552593471121378

`A079705(n+1)-A100484(n+1)`
-/

namespace A267144.P3936552593471121378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079705 (n + 1) - A100484 (n + 1)

end

end A267144.P3936552593471121378

namespace A267144

/-- `A079705(n+1)-A100484(n+1)` -/
def P3936552593471121378.Spec : Prop :=
  ∀ n, P3936552593471121378.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3936552593471121378.correct : P3936552593471121378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P3936552593471121378.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A079705, A079705.P5346247359754052354.a, A100484, A100484.P9678625670825099636.a, A001248, A001248.P16278241061688229202.a]

end A267144

/-! ## A267144.P2601207335037212792

`A267217(n+1)-A036689(n+1)`
-/

namespace A267144.P2601207335037212792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267217 (n + 1) - A036689 (n + 1)

end

end A267144.P2601207335037212792

namespace A267144

/-- `A267217(n+1)-A036689(n+1)` -/
def P2601207335037212792.Spec : Prop :=
  ∀ n, P2601207335037212792.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P2510627469832130690

`A179262(n+1)+A006093(n+1)²`
-/

namespace A267144.P2510627469832130690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179262 (n + 1) + A006093 (n + 1) ^ 2

end

end A267144.P2510627469832130690

namespace A267144

/-- `A179262(n+1)+A006093(n+1)²` -/
def P2510627469832130690.Spec : Prop :=
  ∀ n, P2510627469832130690.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2510627469832130690.correct : P2510627469832130690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P2510627469832130690.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A006093, A006093.P2906174024863549003.a, A179262, A179262.P11823652442846910111.a]

end A267144

/-! ## A267144.P18399125648108246236

`(A001748(n+1)-2)*Δ[A007504(n)]`
-/

namespace A267144.P18399125648108246236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001748 (n + 1) - 2) * (f1 (n + 1) - f1 n)

end

end A267144.P18399125648108246236

namespace A267144

/-- `(A001748(n+1)-2)*Δ[A007504(n)]` -/
def P18399125648108246236.Spec : Prop :=
  ∀ n, P18399125648108246236.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P17020429495929883044

`A001248(n+1)+2*A036689(n+1)`
-/

namespace A267144.P17020429495929883044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + 2 * A036689 (n + 1)

end

end A267144.P17020429495929883044

namespace A267144

/-- `A001248(n+1)+2*A036689(n+1)` -/
def P17020429495929883044.Spec : Prop :=
  ∀ n, P17020429495929883044.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P3248714180936524897

`A117961(n+1)+2*A008837(n+1)`
-/

namespace A267144.P3248714180936524897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117961 (n + 1) + 2 * A008837 (n + 1)

end

end A267144.P3248714180936524897

namespace A267144

/-- `A117961(n+1)+2*A008837(n+1)` -/
def P3248714180936524897.Spec : Prop :=
  ∀ n, P3248714180936524897.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P1924029132823380956

`A000040(n+1)+2*A179545(n+1)`
-/

namespace A267144.P1924029132823380956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A179545 (n + 1)

end

end A267144.P1924029132823380956

namespace A267144

/-- `A000040(n+1)+2*A179545(n+1)` -/
def P1924029132823380956.Spec : Prop :=
  ∀ n, P1924029132823380956.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P13753744049543725552

`(A001748(n+1)-2)*A000040(n+1)`
-/

namespace A267144.P13753744049543725552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001748 (n + 1) - 2) * A000040 (n + 1)

end

end A267144.P13753744049543725552

namespace A267144

/-- `(A001748(n+1)-2)*A000040(n+1)` -/
def P13753744049543725552.Spec : Prop :=
  ∀ n, P13753744049543725552.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13753744049543725552.correct : P13753744049543725552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P13753744049543725552.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A001748, A001748.P16019639290970068825.a]

end A267144

/-! ## A267144.P12343945236873600773

`A079705(n+1)-2*A000040(n+1)`
-/

namespace A267144.P12343945236873600773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079705 (n + 1) - 2 * A000040 (n + 1)

end

end A267144.P12343945236873600773

namespace A267144

/-- `A079705(n+1)-2*A000040(n+1)` -/
def P12343945236873600773.Spec : Prop :=
  ∀ n, P12343945236873600773.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12343945236873600773.correct : P12343945236873600773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P12343945236873600773.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A079705, A079705.P5346247359754052354.a, A001248, A001248.P16278241061688229202.a]

end A267144

/-! ## A267144.P7689116606400673799

`2*A116995(n+1)-A000040(n+1)`
-/

namespace A267144.P7689116606400673799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A116995 (n + 1) - A000040 (n + 1)

end

end A267144.P7689116606400673799

namespace A267144

/-- `2*A116995(n+1)-A000040(n+1)` -/
def P7689116606400673799.Spec : Prop :=
  ∀ n, P7689116606400673799.a n = A267144 (n + 1)

end A267144

/-! ## A267144.P15346264388725113136

`2*A117961(n+1)-A001248(n+1)`
-/

namespace A267144.P15346264388725113136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117961 (n + 1) - A001248 (n + 1)

end

end A267144.P15346264388725113136

namespace A267144

/-- `2*A117961(n+1)-A001248(n+1)` -/
def P15346264388725113136.Spec : Prop :=
  ∀ n, P15346264388725113136.a n = A267144 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15346264388725113136.correct : P15346264388725113136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267144] [A267144.P15346264388725113136.a, A267144.P16510657683815295351.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000567, A000567.P17850767079432249295.a, A001248, A001248.P16278241061688229202.a, A117961, A117961.P13445040666802526157.a, A000384, A000384.P5392390561999168282.a]

end A267144

/-! ## A267144.P1489862389266581579

`A000040(n+1)²+2*A036689(n+1)`
-/

namespace A267144.P1489862389266581579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 + 2 * A036689 (n + 1)

end

end A267144.P1489862389266581579

namespace A267144

/-- `A000040(n+1)²+2*A036689(n+1)` -/
def P1489862389266581579.Spec : Prop :=
  ∀ n, P1489862389266581579.a n = A267144 (n + 1)

end A267144

/-!
# A267145: Triangle read by rows giving successive states of cellular automaton generated by "Rule 105" initiated with a single ON (black) cell.

The programs for A267145, the canonical program `A267145.P8428845315151898512` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267145 has offset 0).

The definition of A267145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267145.P8428845315151898512

`(A027907(n)+A000196(n))%2`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A267145

/-- `(A027907(n)+A000196(n))%2` -/
def P8428845315151898512.Spec : Prop :=
  ∀ n, P8428845315151898512.a n = A267145 n

theorem P8428845315151898512.correct : P8428845315151898512.Spec := by
  intro n
  simp only [A267145]

end A267145

/-! ## A267145.P14390667335449124644

`(A027907(n)+A006218(n))%2`
-/

namespace A267145.P14390667335449124644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027907 n + A006218 n) 2

end

end A267145.P14390667335449124644

namespace A267145

/-- `(A027907(n)+A006218(n))%2` -/
def P14390667335449124644.Spec : Prop :=
  ∀ n, P14390667335449124644.a n = A267145 n

end A267145

/-! ## A267145.P5500128450078133029

`(A071036(n)+A000196(n))%2`
-/

namespace A267145.P5500128450078133029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071036 n + A000196 n) 2

end

end A267145.P5500128450078133029

namespace A267145

/-- `(A071036(n)+A000196(n))%2` -/
def P5500128450078133029.Spec : Prop :=
  ∀ n, P5500128450078133029.a n = A267145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5500128450078133029.correct : P5500128450078133029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267145] [A267145.P5500128450078133029.a, A267145.P8428845315151898512.a] [A000196, A000196.P15434771586934192083.a, A027907, A027907.P16049525766680264518.a, A071036, A071036.P11876364306411512199.a, A161983, A161983.P7486085872780093251.a, A169623, A169623.P16916263212126824614.a]

end A267145

/-! ## A267145.P8797581301563414465

`(A048760(n)+A027907(n))%2`
-/

namespace A267145.P8797581301563414465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048760 n + A027907 n) 2

end

end A267145.P8797581301563414465

namespace A267145

/-- `(A048760(n)+A027907(n))%2` -/
def P8797581301563414465.Spec : Prop :=
  ∀ n, P8797581301563414465.a n = A267145 n

end A267145

/-! ## A267145.P1860988290079765262

`and(1, A084610(n)+A000196(n))`
-/

namespace A267145.P1860988290079765262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A084610 n + A000196 n)

end

end A267145.P1860988290079765262

namespace A267145

/-- `and(1, A084610(n)+A000196(n))` -/
def P1860988290079765262.Spec : Prop :=
  ∀ n, P1860988290079765262.a n = A267145 n

end A267145

/-! ## A267145.P1415857070267859901

`and(1, A084610(n)+A006218(n))`
-/

namespace A267145.P1415857070267859901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A084610 n + A006218 n)

end

end A267145.P1415857070267859901

namespace A267145

/-- `and(1, A084610(n)+A006218(n))` -/
def P1415857070267859901.Spec : Prop :=
  ∀ n, P1415857070267859901.a n = A267145 n

end A267145

/-! ## A267145.P9353730062782508197

`A000035(A071036(n)+A000196(n))`
-/

namespace A267145.P9353730062782508197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A071036 n + A000196 n).toNat

end

end A267145.P9353730062782508197

namespace A267145

/-- `A000035(A071036(n)+A000196(n))` -/
def P9353730062782508197.Spec : Prop :=
  ∀ n, P9353730062782508197.a n = A267145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9353730062782508197.correct : P9353730062782508197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267145] [A267145.P9353730062782508197.a, A267145.P8428845315151898512.a] [A000035, A000035.P2023072528413494694.a, A000196, A000196.P15434771586934192083.a, A027907, A027907.P16049525766680264518.a, A071036, A071036.P11876364306411512199.a, A161983, A161983.P7486085872780093251.a, A169623, A169623.P16916263212126824614.a]

end A267145

/-! ## A267145.P7979541342508755727

`A000035(A027907(n)+A006218(n))`
-/

namespace A267145.P7979541342508755727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A027907 n + A006218 n).toNat

end

end A267145.P7979541342508755727

namespace A267145

/-- `A000035(A027907(n)+A006218(n))` -/
def P7979541342508755727.Spec : Prop :=
  ∀ n, P7979541342508755727.a n = A267145 n

end A267145

/-!
# A267146: Binary representation of the n-th iteration of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267146, there is no canonical definition to state claims against.
-/

/-! ## A267146.P4993688616539083436

`A007088(A267147(n))`
-/

namespace A267146.P4993688616539083436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267147 n).toNat

end

end A267146.P4993688616539083436

/-! ## A267146.P1457042683218290781

`A185544(2*A267147(n))`
-/

namespace A267146.P1457042683218290781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267147 n).toNat

end

end A267146.P1457042683218290781

/-!
# A267147: Decimal representation of the n-th iteration of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267147, there is no canonical definition to state claims against.
-/

/-! ## A267147.P12621432357231250779

`and((n^6-1)/(n+1), A002450(3^n))`
-/

namespace A267147.P12621432357231250779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway (((n ^ 6 : ℤ) - 1 : ℚ) / (n + 1 : ℚ))) (A002450 (3 ^ n))

end

end A267147.P12621432357231250779

/-!
# A267148: Number of ON (black) cells in the n-th iteration of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267148, there is no canonical definition to state claims against.
-/

/-! ## A267148.P14899375410086170792

`Δ[n²]-A267150(n)`
-/

namespace A267148.P14899375410086170792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267150 n

end

end A267148.P14899375410086170792

/-! ## A267148.P18162653853040804459

`2*n-A267150(n%(n+1))+1`
-/

namespace A267148.P18162653853040804459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A267150 (n % (n + 1)) + 1

end

end A267148.P18162653853040804459

/-! ## A267148.P5998982098351811988

`A005843(n)+1-A267150(n)`
-/

namespace A267148.P5998982098351811988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267150 n)

end

end A267148.P5998982098351811988

/-! ## A267148.P16259100574675088451

`A016777(n)-(A267150(n)+n)`
-/

namespace A267148.P16259100574675088451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n - (A267150 n + (n : ℤ))

end

end A267148.P16259100574675088451

/-! ## A267148.P8345221626091178589

`A024000(A267150(n))+A005843(n)`
-/

namespace A267148.P8345221626091178589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A267150 n).toNat + A005843 n

end

end A267148.P8345221626091178589

/-! ## A267148.P17301360029382562564

`A024000(A267150(n))-A024000(2*n+1)`
-/

namespace A267148.P17301360029382562564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A267150 n).toNat - A024000 (2 * n + 1)

end

end A267148.P17301360029382562564

/-! ## A267148.P13541274562123672114

`n-(A267150(n)-A003991(A000217(n)+1))`
-/

namespace A267148.P13541274562123672114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A267150 n - A003991 (A000217 n + 1).toNat)

end

end A267148.P13541274562123672114

/-!
# A267149: Total number of ON (black) cells after n iterations of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267149, there is no canonical definition to state claims against.
-/

/-! ## A267149.P1284803248648810682

`∑[A267148(n)]`
-/

namespace A267149.P1284803248648810682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267148 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267149.P1284803248648810682

/-! ## A267149.P9440541791276056522

`(1+n)²-A267151(n)`
-/

namespace A267149.P9440541791276056522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A267151 n

end

end A267149.P9440541791276056522

/-! ## A267149.P6204266971242028180

`∑[Δ[n²]-A267150(n)]`
-/

namespace A267149.P6204266971242028180
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267149.P6204266971242028180

/-! ## A267149.P15910653771614529863

`A267148(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A267149.P15910653771614529863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A267148 (n % (n + 1)) + a (n - 1)

end

end A267149.P15910653771614529863

/-! ## A267149.P7544800238702815759

`∑[A005843(n)+1-A267150(n)]`
-/

namespace A267149.P7544800238702815759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267150 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267149.P7544800238702815759

/-! ## A267149.P12255625341445650609

`A000217(n+1)+A000217(n)-A267151(n)`
-/

namespace A267149.P12255625341445650609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A000217 n - A267151 n)

end

end A267149.P12255625341445650609

/-! ## A267149.P13123777437849489090

`∑[∑{digits}[A267146(n), #]]`
-/

namespace A267149.P13123777437849489090
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267146 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267149.P13123777437849489090

/-!
# A267150: Number of OFF (white) cells in the n-th iteration of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267150, there is no canonical definition to state claims against.
-/

/-! ## A267150.P3745991804879270347

`Δ[n²]-A267148(n)`
-/

namespace A267150.P3745991804879270347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267148 n

end

end A267150.P3745991804879270347

/-! ## A267150.P15775243157594628586

`2*n-A267148(n%(n+1))+1`
-/

namespace A267150.P15775243157594628586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A267148 (n % (n + 1)) + 1

end

end A267150.P15775243157594628586

/-! ## A267150.P1730888102660110968

`abs(A267148(n)-A005408(n))`
-/

namespace A267150.P1730888102660110968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A267148 n - A005408 n|

end

end A267150.P1730888102660110968

/-! ## A267150.P10825854072245760536

`A005843(n)+1-A267148(n)`
-/

namespace A267150.P10825854072245760536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267148 n)

end

end A267150.P10825854072245760536

/-! ## A267150.P17627470018260947302

`A267158(n)+A267160(n)-A267148(n)`
-/

namespace A267150.P17627470018260947302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267158 n + (A267160 n - A267148 n)

end

end A267150.P17627470018260947302

/-!
# A267151: Total number of OFF (white) cells after n iterations of the "Rule 105" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267151, there is no canonical definition to state claims against.
-/

/-! ## A267151.P1264558550421141704

`∑[A267150(n)]`
-/

namespace A267151.P1264558550421141704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267151.P1264558550421141704

/-! ## A267151.P2550488720233611405

`(1+n)²-A267149(n)`
-/

namespace A267151.P2550488720233611405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A267149 n

end

end A267151.P2550488720233611405

/-! ## A267151.P14581303049890977109

`∑[Δ[n²]-A267148(n)]`
-/

namespace A267151.P14581303049890977109
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267148 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267151.P14581303049890977109

/-! ## A267151.P1265231104983675489

`A267150(n%(n+1))+a(n-1)` with `a(0)=0`
-/

namespace A267151.P1265231104983675489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A267150 (n % (n + 1)) + a (n - 1)

end

end A267151.P1265231104983675489

/-! ## A267151.P7793325832779718378

`∑[abs(A267148(n)-A005408(n))]`
-/

namespace A267151.P7793325832779718378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A267148 n - A005408 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267151.P7793325832779718378

/-! ## A267151.P2175567678406820797

`A267159(n)+A267161(n)-A267149(n)`
-/

namespace A267151.P2175567678406820797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267159 n + (A267161 n - A267149 n)

end

end A267151.P2175567678406820797

/-!
# A267152: Triangle read by rows giving successive states of cellular automaton generated by "Rule 107" initiated with a single ON (black) cell.

The programs for A267152, there is no canonical definition to state claims against.
-/

/-! ## A267152.P8029899763960603757

`A267292(A020703(n+1)-1)`
-/

namespace A267152.P8029899763960603757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267292 (A020703 (n + 1) - 1).toNat

end

end A267152.P8029899763960603757

/-! ## A267152.P14537489532412518758

`A267292(A020703(n+2))`
-/

namespace A267152.P14537489532412518758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267292 (A020703 (n + 2)).toNat

end

end A267152.P14537489532412518758

/-! ## A267152.P431848954555882940

`A292438(A004526(A131164(n))*A137512(n+1))`
-/

namespace A267152.P431848954555882940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 (A004526 (A131164 n).toNat * A137512 (n + 1)).toNat

end

end A267152.P431848954555882940

/-! ## A267152.P1730277358502190732

`A154957(A320787(n+2)+A311377(n))`
-/

namespace A267152.P1730277358502190732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154957 (A320787 (n + 2) + A311377 n).toNat

end

end A267152.P1730277358502190732

/-! ## A267152.P7050160639169491079

`A008966(A029904(n)+A024619(3*n+2))`
-/

namespace A267152.P7050160639169491079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A029904 n + A024619 (3 * n + 2)).toNat

end

end A267152.P7050160639169491079

/-!
# A267153: Binary representation of the n-th iteration of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267153, there is no canonical definition to state claims against.
-/

/-! ## A267153.P2457781877916621527

`A007088(A267154(n))`
-/

namespace A267153.P2457781877916621527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267154 n).toNat

end

end A267153.P2457781877916621527

/-! ## A267153.P7001288005437465931

`A185544(2*A267154(n))`
-/

namespace A267153.P7001288005437465931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267154 n).toNat

end

end A267153.P7001288005437465931

/-!
# A267154: Decimal representation of the n-th iteration of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267154, there is no canonical definition to state claims against.
-/

/-! ## A267154.P5445456658903670489

`A179856(a(n-2)+(2*and(1, n)+1)!)` with `a(0)=1, a(1)=4`
-/

namespace A267154.P5445456658903670489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A179856 (a (n - 2) + (Nat.factorial (2 * Nat.land 1 n + 1) : ℤ)).toNat

end

end A267154.P5445456658903670489

/-!
# A267155: Middle column of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267155, the canonical program `A267155.P15890589609803065448` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267155 has offset 0).

The definition of A267155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267155.P15890589609803065448

`a(a(n-1))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=1, a(6)=1, a(7)=1, a(8)=1, a(9)=1`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267155

/-- `a(a(n-1))` -/
def P15890589609803065448.Spec : Prop :=
  ∀ n, (P15890589609803065448.a n : ℤ) = A267155 n

theorem P15890589609803065448.correct : P15890589609803065448.Spec := by
  intro n
  simp only [A267155]

end A267155

/-!
# A267156: Binary representation of the middle column of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267156, the canonical program `A267156.P1314108514053458750` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267156 has offset 0).

The definition of A267156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267156.P14714684485376589070

`ogf((1-x^2+x^3+x^4-x^10)/(1-10x-x^2+10x^3))`
-/

namespace A267156.P14714684485376589070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1, 1, 0, 0, 0, 0, 0, -1] [1, -10, -1, 10] n

end

end A267156.P14714684485376589070

namespace A267156

/-- `ogf((1-x^2+x^3+x^4-x^10)/(1-10x-x^2+10x^3))` -/
def P14714684485376589070.Spec : Prop :=
  ∀ n, P14714684485376589070.a n = A267156 n

end A267156

/-! ## A267156.P1314108514053458750

`A267155(n)+10*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267156

/-- `A267155(n)+10*a(n-1)` -/
def P1314108514053458750.Spec : Prop :=
  ∀ n, P1314108514053458750.a n = A267156 n

theorem P1314108514053458750.correct : P1314108514053458750.Spec := by
  intro n
  simp only [A267156]

end A267156

/-! ## A267156.P13411268609801043987

`A007088(A267157(n))`
-/

namespace A267156.P13411268609801043987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A267157 n).toNat

end

end A267156.P13411268609801043987

namespace A267156

/-- `A007088(A267157(n))` -/
def P13411268609801043987.Spec : Prop :=
  ∀ n, P13411268609801043987.a n = A267156 n

end A267156

/-! ## A267156.P2393374292106689734

`A185544(2*A267157(n))`
-/

namespace A267156.P2393374292106689734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A267157 n).toNat

end

end A267156.P2393374292106689734

namespace A267156

/-- `A185544(2*A267157(n))` -/
def P2393374292106689734.Spec : Prop :=
  ∀ n, P2393374292106689734.a n = A267156 n

end A267156

/-!
# A267157: Decimal representation of the middle column of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267157, the canonical program `A267157.P5346846531904863656` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267157 has offset 0).

The definition of A267157 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267157.P16487188418227252186

`ogf((1-x^2+x^3+x^4-x^10)/(1-2x-x^2+2x^3))`
-/

namespace A267157.P16487188418227252186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1, 1, 0, 0, 0, 0, 0, -1] [1, -2, -1, 2] n

end

end A267157.P16487188418227252186

namespace A267157

/-- `ogf((1-x^2+x^3+x^4-x^10)/(1-2x-x^2+2x^3))` -/
def P16487188418227252186.Spec : Prop :=
  ∀ n, P16487188418227252186.a n = A267157 n

end A267157

/-! ## A267157.P5346846531904863656

`a(n-1)+A267155(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A267157

/-- `a(n-1)+A267155(n)+a(n-1)` -/
def P5346846531904863656.Spec : Prop :=
  ∀ n, P5346846531904863656.a n = A267157 n

theorem P5346846531904863656.correct : P5346846531904863656.Spec := by
  intro n
  simp only [A267157]

end A267157

/-! ## A267157.P11060107242818147790

`or(2*a(n-1), A267155(A028310(n)))` with `a(0)=1`
-/

namespace A267157.P11060107242818147790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A267155 (A028310 n).toNat)

end

end A267157.P11060107242818147790

namespace A267157

/-- `or(2*a(n-1), A267155(A028310(n)))` -/
def P11060107242818147790.Spec : Prop :=
  ∀ n, P11060107242818147790.a n = A267157 n

end A267157

/-! ## A267157.P10501385772934473618

`∑[A267155(n)/A000079(n)]*A000079(n)`
-/

namespace A267157.P10501385772934473618
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267155 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A267157.P10501385772934473618

namespace A267157

/-- `∑[A267155(n)/A000079(n)]*A000079(n)` -/
def P10501385772934473618.Spec : Prop :=
  ∀ n, P10501385772934473618.a n = (A267157 n : ℚ)

end A267157

/-! ## A267157.P7793479565938628641

`A003188(floor(sqrt(A065838(n+1))))`
-/

namespace A267157.P7793479565938628641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (Int.sqrt (A065838 (n + 1))).toNat

end

end A267157.P7793479565938628641

namespace A267157

/-- `A003188(floor(sqrt(A065838(n+1))))` -/
def P7793479565938628641.Spec : Prop :=
  ∀ n, P7793479565938628641.a n = A267157 n

end A267157

/-!
# A267158: Number of ON (black) cells in the n-th iteration of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267158, the canonical program `A267158.P4836818876988496179` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267158 has offset 0).

The definition of A267158 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267158.P4836818876988496179

`ogf((1+x+2x^2+4x^3+2x^4+2x^5-x^6+x^7-4x^8-x^9+x^10+x^11-x^12)/(1-x^2-x^4+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267158

/-- `ogf((1+x+2x^2+4x^3+2x^4+2x^5-x^6+x^7-4x^8-x^9+x^10+x^11-x^12)/(1-x^2-x^4+x^6))` -/
def P4836818876988496179.Spec : Prop :=
  ∀ n, P4836818876988496179.a n = A267158 n

theorem P4836818876988496179.correct : P4836818876988496179.Spec := by
  intro n
  simp only [A267158]

end A267158

/-! ## A267158.P16357995698345102612

`Δ[n²]-A267160(n)`
-/

namespace A267158.P16357995698345102612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267160 n

end

end A267158.P16357995698345102612

namespace A267158

/-- `Δ[n²]-A267160(n)` -/
def P16357995698345102612.Spec : Prop :=
  ∀ n, P16357995698345102612.a n = A267158 n

end A267158

/-! ## A267158.P15904610859918718912

`abs(Δ[A267159(abs(1-n))])`
-/

namespace A267158.P15904610859918718912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267159 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A267158.P15904610859918718912

namespace A267158

/-- `abs(Δ[A267159(abs(1-n))])` -/
def P15904610859918718912.Spec : Prop :=
  ∀ n, P15904610859918718912.a n = A267158 n

end A267158

/-! ## A267158.P17201187699522933285

`n+1-A267160(n%(n+1))+n`
-/

namespace A267158.P17201187699522933285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A267160 (n % (n + 1)) + (n : ℤ)

end

end A267158.P17201187699522933285

namespace A267158

/-- `n+1-A267160(n%(n+1))+n` -/
def P17201187699522933285.Spec : Prop :=
  ∀ n, P17201187699522933285.a n = A267158 n

end A267158

/-! ## A267158.P8857942491683714587

`A005843(n)+1-A267160(n)`
-/

namespace A267158.P8857942491683714587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A267160 n)

end

end A267158.P8857942491683714587

namespace A267158

/-- `A005843(n)+1-A267160(n)` -/
def P8857942491683714587.Spec : Prop :=
  ∀ n, P8857942491683714587.a n = A267158 n

end A267158

/-! ## A267158.P14433693524885902620

`1-A267160(n)+n-A001489(n)`
-/

namespace A267158.P14433693524885902620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A267160 n + (n : ℤ) - A001489 n

end

end A267158.P14433693524885902620

namespace A267158

/-- `1-A267160(n)+n-A001489(n)` -/
def P14433693524885902620.Spec : Prop :=
  ∀ n, P14433693524885902620.a n = A267158 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14433693524885902620.correct : P14433693524885902620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267158, Nat.add_sub_cancel, A267158.P14433693524885902620.a, A267158.P4836818876988496179.a, A001489, A001489.P15233530513763566776.a, A267160, A267160.P8449442974437856894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267158

/-! ## A267158.P8920478407719780791

`A000290(n+1)-(A267160(n)+A000290(n))`
-/

namespace A267158.P8920478407719780791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) - (A267160 n + A000290 n)

end

end A267158.P8920478407719780791

namespace A267158

/-- `A000290(n+1)-(A267160(n)+A000290(n))` -/
def P8920478407719780791.Spec : Prop :=
  ∀ n, P8920478407719780791.a n = A267158 n

end A267158

/-! ## A267158.P13482686814478035148

`A005408(n)+A001489(A267160(n))`
-/

namespace A267158.P13482686814478035148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n + A001489 (A267160 n).toNat

end

end A267158.P13482686814478035148

namespace A267158

/-- `A005408(n)+A001489(A267160(n))` -/
def P13482686814478035148.Spec : Prop :=
  ∀ n, P13482686814478035148.a n = A267158 n

end A267158

/-! ## A267158.P13117355880423448772

`abs(A267160(n)+A001489(2*n+1))`
-/

namespace A267158.P13117355880423448772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A267160 n + A001489 (2 * n + 1)|

end

end A267158.P13117355880423448772

namespace A267158

/-- `abs(A267160(n)+A001489(2*n+1))` -/
def P13117355880423448772.Spec : Prop :=
  ∀ n, P13117355880423448772.a n = A267158 n

end A267158

/-! ## A267158.P6303135373922860487

`A000196(A002378(n))+n+1-A267160(n)`
-/

namespace A267158.P6303135373922860487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A002378 n).toNat + ((n + 1 : ℤ) - A267160 n)

end

end A267158.P6303135373922860487

namespace A267158

/-- `A000196(A002378(n))+n+1-A267160(n)` -/
def P6303135373922860487.Spec : Prop :=
  ∀ n, P6303135373922860487.a n = A267158 n

end A267158

/-!
# A267159: Total number of ON (black) cells after n iterations of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267159, the canonical program `A267159.P7013577245173467704` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267159 has offset 0).

The definition of A267159 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267159.P7013577245173467704

`ogf((1+x+2x^2+4x^3+2x^4+2x^5-x^6+x^7-4x^8-x^9+x^10+x^11-x^12)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267159

/-- `ogf((1+x+2x^2+4x^3+2x^4+2x^5-x^6+x^7-4x^8-x^9+x^10+x^11-x^12)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P7013577245173467704.Spec : Prop :=
  ∀ n, P7013577245173467704.a n = A267159 n

theorem P7013577245173467704.correct : P7013577245173467704.Spec := by
  intro n
  simp only [A267159]

end A267159

/-! ## A267159.P17107291074635048603

`∑[A267158(n)]`
-/

namespace A267159.P17107291074635048603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267159.P17107291074635048603

namespace A267159

/-- `∑[A267158(n)]` -/
def P17107291074635048603.Spec : Prop :=
  ∀ n, P17107291074635048603.a n = A267159 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17107291074635048603.correct : P17107291074635048603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267159, Nat.add_sub_cancel, A267159.P17107291074635048603.f1, A267159.P17107291074635048603.a, A267159.P7013577245173467704.a, A267158, A267158.P4836818876988496179.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267159

/-! ## A267159.P8781987242367994852

`(1+n)²-A267161(n)`
-/

namespace A267159.P8781987242367994852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A267161 n

end

end A267159.P8781987242367994852

namespace A267159

/-- `(1+n)²-A267161(n)` -/
def P8781987242367994852.Spec : Prop :=
  ∀ n, P8781987242367994852.a n = A267159 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8781987242367994852.correct : P8781987242367994852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267159, Nat.add_sub_cancel, A267159.P8781987242367994852.a, A267159.P7013577245173467704.a, A267161, A267161.P9850823949250468198.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267159

/-! ## A267159.P8153620913646580367

`∑[Δ[n²]-A267160(n)]`
-/

namespace A267159.P8153620913646580367
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267159.P8153620913646580367

namespace A267159

/-- `∑[Δ[n²]-A267160(n)]` -/
def P8153620913646580367.Spec : Prop :=
  ∀ n, P8153620913646580367.a n = A267159 n

end A267159

/-! ## A267159.P14659382637336239445

`A267158(n%(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A267159.P14659382637336239445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A267158 (n % (n + 1)) + a (n - 1)

end

end A267159.P14659382637336239445

namespace A267159

/-- `A267158(n%(n+1))+a(n-1)` -/
def P14659382637336239445.Spec : Prop :=
  ∀ n, P14659382637336239445.a n = A267159 n

end A267159

/-! ## A267159.P3096832078643649842

`A267149(n)+A267151(n)-A267161(n)`
-/

namespace A267159.P3096832078643649842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267149 n + (A267151 n - A267161 n)

end

end A267159.P3096832078643649842

namespace A267159

/-- `A267149(n)+A267151(n)-A267161(n)` -/
def P3096832078643649842.Spec : Prop :=
  ∀ n, P3096832078643649842.a n = A267159 n

end A267159

/-! ## A267159.P4537224778772741752

`A000217(n+1)+A000217(n)-A267161(n)`
-/

namespace A267159.P4537224778772741752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + (A000217 n - A267161 n)

end

end A267159.P4537224778772741752

namespace A267159

/-- `A000217(n+1)+A000217(n)-A267161(n)` -/
def P4537224778772741752.Spec : Prop :=
  ∀ n, P4537224778772741752.a n = A267159 n

end A267159

/-! ## A267159.P551157825435677960

`∑[∑{digits}[A267153(n), #]]`
-/

namespace A267159.P551157825435677960
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267153 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267159.P551157825435677960

namespace A267159

/-- `∑[∑{digits}[A267153(n), #]]` -/
def P551157825435677960.Spec : Prop :=
  ∀ n, (P551157825435677960.a n : ℤ) = A267159 n

end A267159

/-!
# A267160: Number of OFF (white) cells in the n-th iteration of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267160, the canonical program `A267160.P8449442974437856894` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267160 has offset 0).

The definition of A267160 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267160.P8449442974437856894

`ogf((2x+2x^2+x^4-x^5+x^6-x^7+4x^8+x^9-x^10-x^11+x^12)/(1-x^2-x^4+x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267160

/-- `ogf((2x+2x^2+x^4-x^5+x^6-x^7+4x^8+x^9-x^10-x^11+x^12)/(1-x^2-x^4+x^6))` -/
def P8449442974437856894.Spec : Prop :=
  ∀ n, P8449442974437856894.a n = A267160 n

theorem P8449442974437856894.correct : P8449442974437856894.Spec := by
  intro n
  simp only [A267160]

end A267160

/-! ## A267160.P2212008999362787417

`Δ[n²]-A267158(n)`
-/

namespace A267160.P2212008999362787417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A267158 n

end

end A267160.P2212008999362787417

namespace A267160

/-- `Δ[n²]-A267158(n)` -/
def P2212008999362787417.Spec : Prop :=
  ∀ n, P2212008999362787417.a n = A267160 n

end A267160

/-! ## A267160.P14670826405948358680

`2*n-A267158(n%(n+1))+1`
-/

namespace A267160.P14670826405948358680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A267158 (n % (n + 1)) + 1

end

end A267160.P14670826405948358680

namespace A267160

/-- `2*n-A267158(n%(n+1))+1` -/
def P14670826405948358680.Spec : Prop :=
  ∀ n, P14670826405948358680.a n = A267160 n

end A267160

/-! ## A267160.P3905976213556115983

`2*n-abs(Δ[A267159(abs(1-n))])+1`
-/

namespace A267160.P3905976213556115983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267159 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - |f1 (n + 1) - f1 n| + 1

end

end A267160.P3905976213556115983

namespace A267160

/-- `2*n-abs(Δ[A267159(abs(1-n))])+1` -/
def P3905976213556115983.Spec : Prop :=
  ∀ n, P3905976213556115983.a n = A267160 n

end A267160

/-! ## A267160.P6138582838330868475

`Δ[A002061(n)]-A267158(n)+1`
-/

namespace A267160.P6138582838330868475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A267158 n + 1

end

end A267160.P6138582838330868475

namespace A267160

/-- `Δ[A002061(n)]-A267158(n)+1` -/
def P6138582838330868475.Spec : Prop :=
  ∀ n, P6138582838330868475.a n = A267160 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6138582838330868475.correct : P6138582838330868475.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267160, Nat.add_sub_cancel, A267160.P6138582838330868475.f1, A267160.P6138582838330868475.a, A267160.P8449442974437856894.a, A002061, A002061.P13016590216674735232.a, A267158, A267158.P4836818876988496179.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267160

/-! ## A267160.P13839701924936540540

`A000027(n+1)+n-A267158(n)`
-/

namespace A267160.P13839701924936540540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) + ((n : ℤ) - A267158 n)

end

end A267160.P13839701924936540540

namespace A267160

/-- `A000027(n+1)+n-A267158(n)` -/
def P13839701924936540540.Spec : Prop :=
  ∀ n, P13839701924936540540.a n = A267160 n

end A267160

/-! ## A267160.P16862871348476546250

`A005408(n)-A000027(A267158(n))`
-/

namespace A267160.P16862871348476546250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - A000027 (A267158 n).toNat

end

end A267160.P16862871348476546250

namespace A267160

/-- `A005408(n)-A000027(A267158(n))` -/
def P16862871348476546250.Spec : Prop :=
  ∀ n, P16862871348476546250.a n = A267160 n

end A267160

/-! ## A267160.P15266226380245175232

`A109613(A004277(n))-A000027(A267158(n))`
-/

namespace A267160.P15266226380245175232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A004277 n).toNat - A000027 (A267158 n).toNat

end

end A267160.P15266226380245175232

namespace A267160

/-- `A109613(A004277(n))-A000027(A267158(n))` -/
def P15266226380245175232.Spec : Prop :=
  ∀ n, P15266226380245175232.a n = A267160 n

end A267160

/-!
# A267161: Total number of OFF (white) cells after n iterations of the "Rule 107" elementary cellular automaton starting with a single ON (black) cell.

The programs for A267161, the canonical program `A267161.P9850823949250468198` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267161 has offset 0).

The definition of A267161 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267161.P9850823949250468198

`ogf((2x+2x^2+x^4-x^5+x^6-x^7+4x^8+x^9-x^10-x^11+x^12)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267161

/-- `ogf((2x+2x^2+x^4-x^5+x^6-x^7+4x^8+x^9-x^10-x^11+x^12)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P9850823949250468198.Spec : Prop :=
  ∀ n, P9850823949250468198.a n = A267161 n

theorem P9850823949250468198.correct : P9850823949250468198.Spec := by
  intro n
  simp only [A267161]

end A267161

/-! ## A267161.P11018673059871839571

`∑[A267160(n)]`
-/

namespace A267161.P11018673059871839571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267161.P11018673059871839571

namespace A267161

/-- `∑[A267160(n)]` -/
def P11018673059871839571.Spec : Prop :=
  ∀ n, P11018673059871839571.a n = A267161 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11018673059871839571.correct : P11018673059871839571.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267161, Nat.add_sub_cancel, A267161.P11018673059871839571.f1, A267161.P11018673059871839571.a, A267161.P9850823949250468198.a, A267160, A267160.P8449442974437856894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, 0, -1, 0, -1, 0, 1] [1] [1, 0, -1, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267161

/-! ## A267161.P2136709987321528158

`(1+n)²-A267159(n)`
-/

namespace A267161.P2136709987321528158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - A267159 n

end

end A267161.P2136709987321528158

namespace A267161

/-- `(1+n)²-A267159(n)` -/
def P2136709987321528158.Spec : Prop :=
  ∀ n, P2136709987321528158.a n = A267161 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2136709987321528158.correct : P2136709987321528158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267161, Nat.add_sub_cancel, A267161.P2136709987321528158.a, A267161.P9850823949250468198.a, A267159, A267159.P7013577245173467704.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, 2, 0, 1, -1, 1, -1, 4, 1, -1, -1, 1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 1, 2, 4, 2, 2, -1, 1, -4, -1, 1, 1, -1] [1, -1, -1, 1, -1, 1, 1, -1] [1] [1, -1, -1, 1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A267161

/-! ## A267161.P11607949497057065983

`∑[Δ[n²]-A267158(n)]`
-/

namespace A267161.P11607949497057065983
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A267158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267161.P11607949497057065983

namespace A267161

/-- `∑[Δ[n²]-A267158(n)]` -/
def P11607949497057065983.Spec : Prop :=
  ∀ n, P11607949497057065983.a n = A267161 n

end A267161

/-! ## A267161.P6396276648501932623

`A267160(n%(n+1))+a(n-1)` with `a(0)=0`
-/

namespace A267161.P6396276648501932623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A267160 (n % (n + 1)) + a (n - 1)

end

end A267161.P6396276648501932623

namespace A267161

/-- `A267160(n%(n+1))+a(n-1)` -/
def P6396276648501932623.Spec : Prop :=
  ∀ n, P6396276648501932623.a n = A267161 n

end A267161

/-! ## A267161.P16487736263899614787

`A000027(n+1)²-∑[A267158(n)]`
-/

namespace A267161.P16487736263899614787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267158 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267161.P16487736263899614787

namespace A267161

/-- `A000027(n+1)²-∑[A267158(n)]` -/
def P16487736263899614787.Spec : Prop :=
  ∀ n, P16487736263899614787.a n = A267161 n

end A267161

/-! ## A267161.P10812829367477696617

`A267149(n)+A267151(n)-A267159(n)`
-/

namespace A267161.P10812829367477696617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267149 n + (A267151 n - A267159 n)

end

end A267161.P10812829367477696617

namespace A267161

/-- `A267149(n)+A267151(n)-A267159(n)` -/
def P10812829367477696617.Spec : Prop :=
  ∀ n, P10812829367477696617.a n = A267161 n

end A267161

/-!
# A267162: Number of nX2 arrays containing 2 copies of 0..n-1 with no element 1 greater than its west, southwest or northwest neighbor modulo n and the upper left element equal to 0.

The programs for A267162, there is no canonical definition to state claims against.
-/

/-! ## A267162.P7851588663781345059

`A267163(∑[n+2])`
-/

namespace A267162.P7851588663781345059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267163 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A267162.P7851588663781345059

/-!
# A267163: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no element 1 greater than its west, southwest or northwest neighbor modulo n and the upper left element equal to 0.

The programs for A267163, there is no canonical definition to state claims against.
-/

/-! ## A267163.P16666749514793951723

`and(A142269(A266822(n)), A266867(n+1))`
-/

namespace A267163.P16666749514793951723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A142269 (A266822 n).toNat) (A266867 (n + 1))

end

end A267163.P16666749514793951723

/-! ## A267163.P13972484785493825378

`and(A065764(A072100(n+1)), A266867(n+1))`
-/

namespace A267163.P13972484785493825378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A065764 (A072100 (n + 1)).toNat) (A266867 (n + 1))

end

end A267163.P13972484785493825378

/-! ## A267163.P8689600787090373035

`and(A266867(n+1), A272559(A204631(n+3)))`
-/

namespace A267163.P8689600787090373035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266867 (n + 1)) (A272559 (A204631 (n + 3)).toNat)

end

end A267163.P8689600787090373035

/-! ## A267163.P9940685099157808583

`and(A142269(A078559(n+1)), A266867(n+1))`
-/

namespace A267163.P9940685099157808583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A142269 (A078559 (n + 1)).toNat) (A266867 (n + 1))

end

end A267163.P9940685099157808583

/-!
# A267164: Number of 3 X n arrays containing n copies of 0..3-1 with no element 1 greater than its west, southwest or northwest neighbor modulo 3 and the upper left element equal to 0.

The programs for A267164, there is no canonical definition to state claims against.
-/

/-! ## A267164.P1895672553676048435

`A267328(∑[n+2]+4)`
-/

namespace A267164.P1895672553676048435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267328 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A267164.P1895672553676048435

/-! ## A267164.P2476973493399999702

`A267163(A167614(n+1))`
-/

namespace A267164.P2476973493399999702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267163 (A167614 (n + 1)).toNat

end

end A267164.P2476973493399999702

/-!
# A267165: Number of 4 X n arrays containing n copies of 0..4-1 with no element 1 greater than its west, southwest or northwest neighbor modulo 4 and the upper left element equal to 0.

The programs for A267165, there is no canonical definition to state claims against.
-/

/-! ## A267165.P11042198235600712005

`A267163(A141214(n)+7)`
-/

namespace A267165.P11042198235600712005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267163 (A141214 n + 7).toNat

end

end A267165.P11042198235600712005

/-!
# A267166: Number of 5Xn arrays containing n copies of 0..5-1 with no element 1 greater than its west, southwest or northwest neighbor modulo 5 and the upper left element equal to 0.

The programs for A267166, there is no canonical definition to state claims against.
-/

/-! ## A267166.P3090809327051291597

`A267163(∑[round(1/acot(n))+4]+10)`
-/

namespace A267166.P3090809327051291597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267163 (∑ j ∈ Finset.range (n + 1), f1 j + 10).toNat

end

end A267166.P3090809327051291597

/-!
# A267167: Growth series for affine Coxeter group B_4.

The programs for A267167, there is no canonical definition to state claims against.
-/

/-! ## A267167.P5961580487015900340

`∑[A076677(3*n+1)*A338945(A335672(3*n+4)+1)]`
-/

namespace A267167.P5961580487015900340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076677 (3 * n + 1) * A338945 (A335672 (3 * n + 4) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267167.P5961580487015900340

/-! ## A267167.P3104283657744441884

`∑[∑[A046693(A007518(n+1))]]`
-/

namespace A267167.P3104283657744441884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046693 (A007518 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267167.P3104283657744441884

/-! ## A267167.P9504402746614966476

`∑[∑[A060432(A032555(n+1))]]`
-/

namespace A267167.P9504402746614966476
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060432 (A032555 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267167.P9504402746614966476

/-! ## A267167.P18387808091114966389

`A299276(n)+A025442(A114551(n))`
-/

namespace A267167.P18387808091114966389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299276 n + A025442 (A114551 n).toNat

end

end A267167.P18387808091114966389

/-! ## A267167.P2524988399168878199

`or(A054908(A000041(n)), A299276(n))`
-/

namespace A267167.P2524988399168878199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A054908 (A000041 n).toNat) (A299276 n)

end

end A267167.P2524988399168878199

/-!
# A267168: Growth series for affine Coxeter group B_5.

The programs for A267168, there is no canonical definition to state claims against.
-/

/-! ## A267168.P12286473519334031660

`∑[∑[∑[A352178(2*(n+1))-n]]]`
-/

namespace A267168.P12286473519334031660
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352178 (2 * (n + 1)) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267168.P12286473519334031660

/-! ## A267168.P11617653444711249726

`∑[A267167(A067029(3^n))]`
-/

namespace A267168.P11617653444711249726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267167 (A067029 (3 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267168.P11617653444711249726

/-! ## A267168.P14872063172499383524

`∑[A267167(n)%A109907(n)]`
-/

namespace A267168.P14872063172499383524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267167 n) (A109907 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267168.P14872063172499383524

/-! ## A267168.P10733793339582705541

`∑[A267167(n*A276144(n+1))]`
-/

namespace A267168.P10733793339582705541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267167 ((n : ℤ) * A276144 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267168.P10733793339582705541

/-! ## A267168.P11139933811698959796

`∑[A267167(n)^A276144(n+1)]`
-/

namespace A267168.P11139933811698959796
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267167 n : ℚ) ^ (A276144 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267168.P11139933811698959796

/-!
# A267169: Growth series for affine Coxeter group B_6.

The programs for A267169, there is no canonical definition to state claims against.
-/

/-! ## A267169.P10016561924372060000

`∑[record[A267168(A174847(n))]]`
-/

namespace A267169.P10016561924372060000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267168 (A174847 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267169.P10016561924372060000

/-! ## A267169.P335154985406063157

`∑[A267168(A052409(3^n))]`
-/

namespace A267169.P335154985406063157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267168 (A052409 (3 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267169.P335154985406063157

/-! ## A267169.P7477811973774269114

`∑[A267168(n)%A031155(n+1)]`
-/

namespace A267169.P7477811973774269114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267168 n) (A031155 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267169.P7477811973774269114

/-! ## A267169.P5294342579831630528

`∑[A267168(n)]%A164841(2*n+3)`
-/

namespace A267169.P5294342579831630528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267168 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A164841 (2 * n + 3))

end

end A267169.P5294342579831630528

/-! ## A267169.P7593943004930370824

`∑[A267168(n)]%A059792(n+4)`
-/

namespace A267169.P7593943004930370824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267168 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A059792 (n + 4))

end

end A267169.P7593943004930370824

/-!
# A267170: Growth series for affine Coxeter group B_7.

The programs for A267170, there is no canonical definition to state claims against.
-/

/-! ## A267170.P16927593029732818772

`∑[A267169(n)]%A120103(2*n+3)`
-/

namespace A267170.P16927593029732818772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A120103 (2 * n + 3))

end

end A267170.P16927593029732818772

/-! ## A267170.P3803097093822798968

`∑[A267169(n)]%A267144(A267157(n))`
-/

namespace A267170.P3803097093822798968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A267144 (A267157 n).toNat)

end

end A267170.P3803097093822798968

/-! ## A267170.P4890035163119762035

`∑[A005135(A005135(2*n))*A267169(n)]`
-/

namespace A267170.P4890035163119762035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005135 (A005135 (2 * n)).toNat * A267169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267170.P4890035163119762035

/-! ## A267170.P90409469604977084

`∑[A267169(n)%A008137(A085945(n+1))]`
-/

namespace A267170.P90409469604977084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267169 n) (A008137 (A085945 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267170.P90409469604977084

/-! ## A267170.P1573552140211091180

`∑[A004151(A267169(n))]`
-/

namespace A267170.P1573552140211091180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A267169 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267170.P1573552140211091180

/-!
# A267171: Growth series for affine Coxeter group B_8.

The programs for A267171, there is no canonical definition to state claims against.
-/

/-! ## A267171.P7365174889430507317

`∑[A267170(A304465(2^n))]`
-/

namespace A267171.P7365174889430507317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267170 (A304465 (2 ^ n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267171.P7365174889430507317

/-! ## A267171.P10928564085279106832

`∑[A267170(n)]%A267199(n+2)`
-/

namespace A267171.P10928564085279106832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A267199 (n + 2))

end

end A267171.P10928564085279106832

/-! ## A267171.P2689099482414223505

`∑[record[A267170(∑{e}[n+1, #])]]`
-/

namespace A267171.P2689099482414223505
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267170 (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267171.P2689099482414223505

/-! ## A267171.P8658223679560005472

`∑[A005135(A005135(2*n))*A267170(n)]`
-/

namespace A267171.P8658223679560005472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005135 (A005135 (2 * n)).toNat * A267170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267171.P8658223679560005472

/-! ## A267171.P5774407598391281325

`∑[A267170(n)%A008137(A085945(n+1))]`
-/

namespace A267171.P5774407598391281325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267170 n) (A008137 (A085945 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267171.P5774407598391281325

/-!
# A267172: Growth series for affine Coxeter group B_9.

The programs for A267172, there is no canonical definition to state claims against.
-/

/-! ## A267172.P6566263752017126754

`∑[A267171(n*∑[A091536(n)])]`
-/

namespace A267172.P6566263752017126754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091536 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267171 ((n : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267172.P6566263752017126754

/-! ## A267172.P9606982176861208791

`∑[A267171(n)^∑[A015161(n)]]`
-/

namespace A267172.P9606982176861208791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015161 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267171 n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267172.P9606982176861208791

/-! ## A267172.P12270991326290936829

`∑[A267171(n)^∑[A091536(n)]]`
-/

namespace A267172.P12270991326290936829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091536 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267171 n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267172.P12270991326290936829

/-! ## A267172.P7903615768676059466

`∑[A267171(n)]%A033916(n+1)`
-/

namespace A267172.P7903615768676059466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267171 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A033916 (n + 1))

end

end A267172.P7903615768676059466

/-! ## A267172.P4222344177885287869

`∑[A267171(n)%A267180(2*(n+2))]`
-/

namespace A267172.P4222344177885287869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267171 n) (A267180 (2 * (n + 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267172.P4222344177885287869

/-!
# A267173: Growth series for affine Coxeter group B_10.

The programs for A267173, there is no canonical definition to state claims against.
-/

/-! ## A267173.P5747568627445747254

`∑[record[A267172(A094937(n))]]`
-/

namespace A267173.P5747568627445747254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 (A094937 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267173.P5747568627445747254

/-! ## A267173.P12361728091050120514

`∑[A267172(n)]^Δ[A055644(n)]`
-/

namespace A267173.P12361728091050120514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055644 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

end

end A267173.P12361728091050120514

/-! ## A267173.P12282941974585192564

`∑[A267172(n)%A185389(n+4)]`
-/

namespace A267173.P12282941974585192564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267172 n) (A185389 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267173.P12282941974585192564

/-! ## A267173.P10218614856007473292

`A210709(A018252(n+1))+∑[A267172(n)]`
-/

namespace A267173.P10218614856007473292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (A018252 (n + 1)).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267173.P10218614856007473292

/-! ## A267173.P3415169918821977255

`∑[A267172(n)]%A268314(A358195(n+1))`
-/

namespace A267173.P3415169918821977255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267172 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A268314 (A358195 (n + 1)).toNat)

end

end A267173.P3415169918821977255

/-!
# A267174: Growth series for affine Coxeter group B_11.

The programs for A267174, there is no canonical definition to state claims against.
-/

/-! ## A267174.P13836291093505077537

`∑[A267173(n)%A268314(n+3)]`
-/

namespace A267174.P13836291093505077537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267173 n) (A268314 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267174.P13836291093505077537

/-! ## A267174.P10814447471194550003

`∑[A267173(n*A007895(A000045(n)))]`
-/

namespace A267174.P10814447471194550003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267173 ((n : ℤ) * A007895 (A000045 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267174.P10814447471194550003

/-! ## A267174.P330579272017619442

`∑[A267173(n)^A007895(A000045(n))]`
-/

namespace A267174.P330579272017619442
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267173 n : ℚ) ^ (A007895 (A000045 n).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267174.P330579272017619442

/-! ## A267174.P1954838336169595615

`∑[A267173(n)%A138030(n+1)]`
-/

namespace A267174.P1954838336169595615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267173 n) (A138030 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267174.P1954838336169595615

/-!
# A267175: Growth series for affine Coxeter group B_12.

The programs for A267175, there is no canonical definition to state claims against.
-/

/-! ## A267175.P8051120058394467634

`∑[A267174(n%A268314(n+1))]`
-/

namespace A267175.P8051120058394467634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267174 (Int.tmod (n : ℤ) (A268314 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267175.P8051120058394467634

/-! ## A267175.P2008372887596567369

`∑[A267174(n)%A225238(n+1)]`
-/

namespace A267175.P2008372887596567369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267174 n) (A225238 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267175.P2008372887596567369

/-! ## A267175.P4069267435575316161

`∑[A267174(n)%A138030(A128084(n))]`
-/

namespace A267175.P4069267435575316161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267174 n) (A138030 (A128084 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267175.P4069267435575316161

/-! ## A267175.P15785673769017401515

`∑[∑[A267173(n)%A268314(n+3)]]`
-/

namespace A267175.P15785673769017401515
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267173 n) (A268314 (n + 3))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267175.P15785673769017401515

/-! ## A267175.P2409356581729947034

`∑[A267174(n)^A007895(A000045(n))]`
-/

namespace A267175.P2409356581729947034
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A267174 n : ℚ) ^ (A007895 (A000045 n).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267175.P2409356581729947034

/-!
# A267176: The growth series for the affine Weyl group E_8.

The programs for A267176, there is no canonical definition to state claims against.
-/

/-! ## A267176.P17904569979080930640

`A229164(A062039(n))+A050486(n)`
-/

namespace A267176.P17904569979080930640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229164 (A062039 n).toNat + A050486 n

end

end A267176.P17904569979080930640

/-! ## A267176.P10653271133123255101

`A050486(n)+val(A153662(2*(n+2))+2, 6)`
-/

namespace A267176.P10653271133123255101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050486 n + (SequenceMachineLib.valuation (A153662 (2 * (n + 2)) + 2).toNat 6 : ℤ)

end

end A267176.P10653271133123255101

/-! ## A267176.P12689791728603979401

`A122179(A018448(n+1))+C(n+6, 6)*(2*n+7)/7`
-/

namespace A267176.P12689791728603979401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122179 (A018448 (n + 1)).toNat : ℚ) + (Nat.choose (n + 6) 6 * (2 * n + 7) : ℚ) / 7

end

end A267176.P12689791728603979401

/-! ## A267176.P14822359067178911463

`A050486(n)+A005088(A000142(n))`
-/

namespace A267176.P14822359067178911463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050486 n + A005088 (A000142 n).toNat

end

end A267176.P14822359067178911463

/-!
# A267177: Irregular triangle read by rows: successive bottom and right-hand borders of the infinite square array in A072030 (which gives number of subtraction steps needed to compute GCD).

The programs for A267177, there is no canonical definition to state claims against.
-/

/-! ## A267177.P9217298639963455442

`A285721(A064788(1+n))+1`
-/

namespace A267177.P9217298639963455442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285721 (A064788 (1 + n)).toNat + 1

end

end A267177.P9217298639963455442

/-! ## A267177.P8802741833644029499

`A285721(A194280(1+n))+1`
-/

namespace A267177.P8802741833644029499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285721 (A194280 (1 + n)).toNat + 1

end

end A267177.P8802741833644029499

/-! ## A267177.P6590633629407064330

`A072030(A064788(n+1))`
-/

namespace A267177.P6590633629407064330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072030 (A064788 (n + 1)).toNat

end

end A267177.P6590633629407064330

/-! ## A267177.P6507729850620360068

`A194884(A057910(n+1))`
-/

namespace A267177.P6507729850620360068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194884 (A057910 (n + 1)).toNat

end

end A267177.P6507729850620360068

/-! ## A267177.P5303831198180016433

`A307319(A039871(n+2))`
-/

namespace A267177.P5303831198180016433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307319 (A039871 (n + 2)).toNat

end

end A267177.P5303831198180016433

/-!
# A267178: Array read by antidiagonals: T(n,k) = parity of number of steps in simple Euclidean algorithm for gcd(n,k) where n >= 1, k >= 1.

The programs for A267178, there is no canonical definition to state claims against.
-/

/-! ## A267178.P4221141423416342077

`A072030(1+n)%2`
-/

namespace A267178.P4221141423416342077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072030 (1 + n)) 2

end

end A267178.P4221141423416342077

/-! ## A267178.P10151929295405587481

`and(1, A072030(n+1))`
-/

namespace A267178.P10151929295405587481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A072030 (n + 1))

end

end A267178.P10151929295405587481

/-! ## A267178.P4016881604658498286

`log2(gcd(2, A285721(n+1)))`
-/

namespace A267178.P4016881604658498286
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A285721 (n + 1)) : ℝ)

end

end A267178.P4016881604658498286

/-! ## A267178.P6557108323656585960

`A000035(A072030(1+n))`
-/

namespace A267178.P6557108323656585960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A072030 (1 + n)).toNat

end

end A267178.P6557108323656585960

/-! ## A267178.P15455067780905095743

`A007814(∏{p}[A072030(n+1)+1, #])`
-/

namespace A267178.P15455067780905095743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072030 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A267178.P15455067780905095743

/-! ## A267178.P13681029262867417725

`A267179(A060734(n+1))`
-/

namespace A267178.P13681029262867417725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267179 (A060734 (n + 1)).toNat

end

end A267178.P13681029262867417725

/-! ## A267178.P13119500303090836499

`A007814(A072030(n+1)²+1)`
-/

namespace A267178.P13119500303090836499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A072030 (n + 1) ^ 2 + 1).toNat

end

end A267178.P13119500303090836499

/-! ## A267178.P12257872763293209490

`A050606(A072030(n+1)²)/2`
-/

namespace A267178.P12257872763293209490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050606 (A072030 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A267178.P12257872763293209490

/-! ## A267178.P15511319298908882921

`A003056(A050606(A072030(n+1)²))`
-/

namespace A267178.P15511319298908882921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A050606 (A072030 (n + 1) ^ 2).toNat).toNat

end

end A267178.P15511319298908882921

/-!
# A267179: Irregular triangle read by rows: successive bottom and right-hand borders of the infinite square array in A072030 (number of subtraction steps needed to compute GCD) read mod 2.

The programs for A267179, there is no canonical definition to state claims against.
-/

/-! ## A267179.P18380145411477469832

`A267177(1+n)%2`
-/

namespace A267179.P18380145411477469832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267177 (1 + n)) 2

end

end A267179.P18380145411477469832

/-! ## A267179.P7514608601509968894

`and(1, A267177(n+1))`
-/

namespace A267179.P7514608601509968894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A267177 (n + 1))

end

end A267179.P7514608601509968894

/-! ## A267179.P17897676292045287166

`A000035(A267177(1+n))`
-/

namespace A267179.P17897676292045287166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A267177 (1 + n)).toNat

end

end A267179.P17897676292045287166

/-! ## A267179.P7097493567285184406

`A091536(or(1, A267177(n+1))-A267177(n+1))`
-/

namespace A267179.P7097493567285184406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091536 (Int.lor 1 (A267177 (n + 1)) - A267177 (n + 1)).toNat

end

end A267179.P7097493567285184406

/-! ## A267179.P2785487045663320530

`A267178(A064788(n+1))`
-/

namespace A267179.P2785487045663320530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267178 (A064788 (n + 1)).toNat

end

end A267179.P2785487045663320530

/-!
# A267181: Array read by antidiagonals: T(i,j) (i>=0, j>=0) = number of steps to reach either top row or main diagonal using the steps (i,j)->(j,i) or (i,j)->(i,j-i).

The programs for A267181, there is no canonical definition to state claims against.
-/

/-! ## A267181.P5850360694675538541

`A292622(n)%A004736(A223918(n+1))`
-/

namespace A267181.P5850360694675538541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292622 n) (A004736 (A223918 (n + 1)).toNat)

end

end A267181.P5850360694675538541

/-! ## A267181.P15162932227737609174

`A255961(n)%A002260(A295797(n+1))`
-/

namespace A267181.P15162932227737609174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255961 n) (A002260 (A295797 (n + 1)).toNat)

end

end A267181.P15162932227737609174

/-! ## A267181.P13995965768929367982

`A292804(n)%A002260(A295797(n+1))`
-/

namespace A267181.P13995965768929367982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A292804 n) (A002260 (A295797 (n + 1)).toNat)

end

end A267181.P13995965768929367982

/-! ## A267181.P5445263896427632657

`A286933(n)%A271130(A219695(n+1))`
-/

namespace A267181.P5445263896427632657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286933 n) (A271130 (A219695 (n + 1)).toNat)

end

end A267181.P5445263896427632657

/-! ## A267181.P12692108995807770643

`A214075(n)%A000203(A287740(n))`
-/

namespace A267181.P12692108995807770643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A214075 n) (A000203 (A287740 n).toNat)

end

end A267181.P12692108995807770643

/-!
# A267182: Row 2 of the square array in A267181.

The programs for A267182, the canonical program `A267182.P5612039295454826532` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267182 has offset 0).

The definition of A267182 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267182.P13183050319100123280

`ogf((1+x-3x^2+2x^3)/(1-x-x^2+x^3))`
-/

namespace A267182.P13183050319100123280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, 2] [1, -1, -1, 1] n

end

end A267182.P13183050319100123280

namespace A267182

/-- `ogf((1+x-3x^2+2x^3)/(1-x-x^2+x^3))` -/
def P13183050319100123280.Spec : Prop :=
  ∀ n, P13183050319100123280.a n = A267182 n

/-- Found by the tactic `generating_function`. -/
theorem P13183050319100123280.correct : P13183050319100123280.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267182, Nat.add_sub_cancel, A267182.P13183050319100123280.a, A267182.P5612039295454826532.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267182

/-! ## A267182.P10000038340769066286

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=2, a(2)=0, a(3)=3`
-/

namespace A267182.P10000038340769066286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0, 3] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A267182.P10000038340769066286

namespace A267182

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P10000038340769066286.Spec : Prop :=
  ∀ n, P10000038340769066286.a n = A267182 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10000038340769066286.correct : P10000038340769066286.Spec := by
  sequence_tactic Tactics.keepers_merged [A267182] [A267182.P10000038340769066286.a, A267182.P5612039295454826532.a] []

end A267182

/-! ## A267182.P5612039295454826532

`n-a(n-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267182

/-- `n-a(n-1)` -/
def P5612039295454826532.Spec : Prop :=
  ∀ n, P5612039295454826532.a n = A267182 n

theorem P5612039295454826532.correct : P5612039295454826532.Spec := by
  intro n
  simp only [A267182]

end A267182

/-! ## A267182.P10976963626836564675

`abs(2-Δ[gcd(n, ∑[n])])`
-/

namespace A267182.P10976963626836564675
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))|

end

end A267182.P10976963626836564675

namespace A267182

/-- `abs(2-Δ[gcd(n, ∑[n])])` -/
def P10976963626836564675.Spec : Prop :=
  ∀ n, P10976963626836564675.a n = A267182 n

end A267182

/-! ## A267182.P15054722516518999032

`abs(2-Δ[lcm(2, n)/2])`
-/

namespace A267182.P15054722516518999032
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |2 - (f1 (n + 1) - f1 n)|

end

end A267182.P15054722516518999032

namespace A267182

/-- `abs(2-Δ[lcm(2, n)/2])` -/
def P15054722516518999032.Spec : Prop :=
  ∀ n, P15054722516518999032.a n = (A267182 n : ℚ)

end A267182

/-! ## A267182.P17422458531951241921

`abs(Δ[ceil(xor(1, n²)/4)])`
-/

namespace A267182.P17422458531951241921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (n ^ 2) : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A267182.P17422458531951241921

namespace A267182

/-- `abs(Δ[ceil(xor(1, n²)/4)])` -/
def P17422458531951241921.Spec : Prop :=
  ∀ n, P17422458531951241921.a n = A267182 n

end A267182

/-! ## A267182.P16295016419676538220

`abs(ceil(n/2)-(-1)^n)`
-/

namespace A267182.P16295016419676538220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈(n : ℚ) / 2⌉ - (-1) ^ n|

end

end A267182.P16295016419676538220

namespace A267182

/-- `abs(ceil(n/2)-(-1)^n)` -/
def P16295016419676538220.Spec : Prop :=
  ∀ n, P16295016419676538220.a n = A267182 n

end A267182

/-! ## A267182.P8866373222694192302

`abs(xor(1, -n))-floor(n/2)`
-/

namespace A267182.P8866373222694192302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 (-(n : ℤ))| - ⌊(n : ℚ) / 2⌋

end

end A267182.P8866373222694192302

namespace A267182

/-- `abs(xor(1, -n))-floor(n/2)` -/
def P8866373222694192302.Spec : Prop :=
  ∀ n, P8866373222694192302.a n = A267182 n

end A267182

/-! ## A267182.P14328270623377408551

`∑[∑[ogf((1+x-3x^2+2x^3)/(1+x))]]`
-/

namespace A267182.P14328270623377408551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, 2] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267182.P14328270623377408551

namespace A267182

/-- `∑[∑[ogf((1+x-3x^2+2x^3)/(1+x))]]` -/
def P14328270623377408551.Spec : Prop :=
  ∀ n, P14328270623377408551.a n = A267182 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14328270623377408551.correct : P14328270623377408551.Spec := by
  sequence_tactic Tactics.keepers_merged [A267182] [A267182.P14328270623377408551.f2, A267182.P14328270623377408551.f1, A267182.P14328270623377408551.a, A267182.P5612039295454826532.a] []

end A267182

/-! ## A267182.P17577171352324735790

`ceil(abs(2*n*and(1, n)+2-n)/2)`
-/

namespace A267182.P17577171352324735790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|(2 * n * Nat.land 1 n + 2 : ℤ) - (n : ℤ)| : ℚ) / 2⌉

end

end A267182.P17577171352324735790

namespace A267182

/-- `ceil(abs(2*n*and(1, n)+2-n)/2)` -/
def P17577171352324735790.Spec : Prop :=
  ∀ n, P17577171352324735790.a n = A267182 n

end A267182

/-! ## A267182.P9766604446541449923

`ceil(A165326(n)+n/2)`
-/

namespace A267182.P9766604446541449923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A165326 n : ℚ) + (n : ℚ) / 2⌉

end

end A267182.P9766604446541449923

namespace A267182

/-- `ceil(A165326(n)+n/2)` -/
def P9766604446541449923.Spec : Prop :=
  ∀ n, P9766604446541449923.a n = A267182 n

end A267182

/-! ## A267182.P14958773268193057297

`A168209(n+1)%(n+2)`
-/

namespace A267182.P14958773268193057297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168209 (n + 1)) (n + 2 : ℤ)

end

end A267182.P14958773268193057297

namespace A267182

/-- `A168209(n+1)%(n+2)` -/
def P14958773268193057297.Spec : Prop :=
  ∀ n, P14958773268193057297.a n = A267182 n

end A267182

/-! ## A267182.P13982823883190892115

`A168282(n+1)%(2*(n+1))`
-/

namespace A267182.P13982823883190892115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168282 (n + 1)) (2 * (n + 1) : ℤ)

end

end A267182.P13982823883190892115

namespace A267182

/-- `A168282(n+1)%(2*(n+1))` -/
def P13982823883190892115.Spec : Prop :=
  ∀ n, P13982823883190892115.a n = A267182 n

end A267182

/-! ## A267182.P14451609706862864529

`∑[and(7, A280193(n))]%(4*n+2)`
-/

namespace A267182.P14451609706862864529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 7 (A280193 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (4 * n + 2 : ℤ)

end

end A267182.P14451609706862864529

namespace A267182

/-- `∑[and(7, A280193(n))]%(4*n+2)` -/
def P14451609706862864529.Spec : Prop :=
  ∀ n, P14451609706862864529.a n = A267182 n

end A267182

/-! ## A267182.P15658425161963490453

`∑[(n-2)%2]+log2(A010685(n))+1`
-/

namespace A267182.P15658425161963490453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - 2) 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) + (Real.logb 2 (A010685 n : ℝ) + 1)

end

end A267182.P15658425161963490453

namespace A267182

/-- `∑[(n-2)%2]+log2(A010685(n))+1` -/
def P15658425161963490453.Spec : Prop :=
  ∀ n, P15658425161963490453.a n = (A267182 n : ℝ)

end A267182

/-! ## A267182.P8504326667283428999

`A065033(n)+A062157(n)`
-/

namespace A267182.P8504326667283428999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n + A062157 n

end

end A267182.P8504326667283428999

namespace A267182

/-- `A065033(n)+A062157(n)` -/
def P8504326667283428999.Spec : Prop :=
  ∀ n, P8504326667283428999.a n = A267182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8504326667283428999.correct : P8504326667283428999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267182] [A267182.P8504326667283428999.a, A267182.P5612039295454826532.a] [A062157, A062157.P13834877263571195293.a, A065033, A065033.P13150710762287634520.a]

end A267182

/-! ## A267182.P16115908507949979653

`A097065(n)+A049071(n)`
-/

namespace A267182.P16115908507949979653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097065 n + A049071 n

end

end A267182.P16115908507949979653

namespace A267182

/-- `A097065(n)+A049071(n)` -/
def P16115908507949979653.Spec : Prop :=
  ∀ n, P16115908507949979653.a n = A267182 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16115908507949979653.correct : P16115908507949979653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267182] [A267182.P16115908507949979653.a, A267182.P5612039295454826532.a] [A049071, A049071.P5688112245602262272.a, A097065, A097065.P10835122678995950078.a]

end A267182

/-! ## A267182.P5411467588808848340

`A165326(n)+A110654(n)`
-/

namespace A267182.P5411467588808848340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 n + A110654 n

end

end A267182.P5411467588808848340

namespace A267182

/-- `A165326(n)+A110654(n)` -/
def P5411467588808848340.Spec : Prop :=
  ∀ n, P5411467588808848340.a n = A267182 n

end A267182

/-! ## A267182.P3563461746217200789

`A052938(n)-A134451(n)`
-/

namespace A267182.P3563461746217200789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n - A134451 n

end

end A267182.P3563461746217200789

namespace A267182

/-- `A052938(n)-A134451(n)` -/
def P3563461746217200789.Spec : Prop :=
  ∀ n, P3563461746217200789.a n = A267182 n

end A267182

/-! ## A267182.P7030713803464134706

`A053438(n)-A168237(n)`
-/

namespace A267182.P7030713803464134706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053438 n - A168237 n

end

end A267182.P7030713803464134706

namespace A267182

/-- `A053438(n)-A168237(n)` -/
def P7030713803464134706.Spec : Prop :=
  ∀ n, P7030713803464134706.a n = A267182 n

end A267182

/-!
# A267183: Row 3 of the square array in A267181.

The programs for A267183, the canonical program `A267183.P10955857836394734763` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267183 has offset 0).

The definition of A267183 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267183.P14630046890057702421

`ogf((1+2x+x^2-5x^3+2x^4)/(1-x-x^3+x^4))`
-/

namespace A267183.P14630046890057702421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, -5, 2] [1, -1, 0, -1, 1] n

end

end A267183.P14630046890057702421

namespace A267183

/-- `ogf((1+2x+x^2-5x^3+2x^4)/(1-x-x^3+x^4))` -/
def P14630046890057702421.Spec : Prop :=
  ∀ n, P14630046890057702421.a n = A267183 n

/-- Found by the tactic `generating_function`. -/
theorem P14630046890057702421.correct : P14630046890057702421.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267183, Nat.add_sub_cancel, A267183.P14630046890057702421.a, A267183.P10955857836394734763.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267183

/-! ## A267183.P4999682652418436662

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=0, a(4)=4`
-/

namespace A267183.P4999682652418436662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 0, 4] fun n a =>
  a (n - 1) + a (n - 3) - a (n - 4)

end

end A267183.P4999682652418436662

namespace A267183

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P4999682652418436662.Spec : Prop :=
  ∀ n, P4999682652418436662.a n = A267183 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4999682652418436662.correct : P4999682652418436662.Spec := by
  sequence_tactic Tactics.keepers_merged [A267183] [A267183.P4999682652418436662.a, A267183.P10955857836394734763.a] []

end A267183

/-! ## A267183.P10955857836394734763

`1+a(n-3)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=0`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267183

/-- `1+a(n-3)` -/
def P10955857836394734763.Spec : Prop :=
  ∀ n, (P10955857836394734763.a n : ℤ) = A267183 n

theorem P10955857836394734763.correct : P10955857836394734763.Spec := by
  intro n
  simp only [A267183]

end A267183

/-! ## A267183.P15407245657540412289

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=-4, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A267183.P15407245657540412289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1, -4, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267183.P15407245657540412289

namespace A267183

/-- `∑[floor(a(n-3))]` -/
def P15407245657540412289.Spec : Prop :=
  ∀ n, P15407245657540412289.a n = A267183 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15407245657540412289.correct : P15407245657540412289.Spec := by
  sequence_tactic Tactics.keepers_merged [A267183] [A267183.P15407245657540412289.f1, A267183.P15407245657540412289.a, A267183.P10955857836394734763.a] []

end A267183

/-! ## A267183.P4777402215181499660

`4-(a(n-1)-(n-a(n-2)))` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A267183.P4777402215181499660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  4 - (a (n - 1) - ((n : ℤ) - a (n - 2)))

end

end A267183.P4777402215181499660

namespace A267183

/-- `4-(a(n-1)-(n-a(n-2)))` -/
def P4777402215181499660.Spec : Prop :=
  ∀ n, P4777402215181499660.a n = A267183 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4777402215181499660.correct : P4777402215181499660.Spec := by
  sequence_tactic Tactics.keepers_merged [A267183] [A267183.P4777402215181499660.a, A267183.P10955857836394734763.a] []

end A267183

/-! ## A267183.P2266763076936228517

`A049071(A004396(n))+A008611(n)`
-/

namespace A267183.P2266763076936228517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049071 (A004396 n).toNat + A008611 n

end

end A267183.P2266763076936228517

namespace A267183

/-- `A049071(A004396(n))+A008611(n)` -/
def P2266763076936228517.Spec : Prop :=
  ∀ n, P2266763076936228517.a n = A267183 n

end A267183

/-! ## A267183.P2248809605032989896

`A086970(A004396(n))-A064429(n)`
-/

namespace A267183.P2248809605032989896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086970 (A004396 n).toNat - A064429 n

end

end A267183.P2248809605032989896

namespace A267183

/-- `A086970(A004396(n))-A064429(n)` -/
def P2248809605032989896.Spec : Prop :=
  ∀ n, P2248809605032989896.a n = A267183 n

end A267183

/-! ## A267183.P16464562216201932818

`abs(A152832(A133310(n+1)))`
-/

namespace A267183.P16464562216201932818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152832 (A133310 (n + 1)).toNat|

end

end A267183.P16464562216201932818

namespace A267183

/-- `abs(A152832(A133310(n+1)))` -/
def P16464562216201932818.Spec : Prop :=
  ∀ n, P16464562216201932818.a n = A267183 n

end A267183

/-! ## A267183.P5383103770140990327

`A267184(n+1)+A267186(n)-A267187(n+1)`
-/

namespace A267183.P5383103770140990327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267184 (n + 1) + (A267186 n - A267187 (n + 1))

end

end A267183.P5383103770140990327

namespace A267183

/-- `A267184(n+1)+A267186(n)-A267187(n+1)` -/
def P5383103770140990327.Spec : Prop :=
  ∀ n, P5383103770140990327.a n = A267183 n

end A267183

/-! ## A267183.P4897459360446232581

`abs(3-A135997(n+6))`
-/

namespace A267183.P4897459360446232581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A135997 (n + 6)|

end

end A267183.P4897459360446232581

namespace A267183

/-- `abs(3-A135997(n+6))` -/
def P4897459360446232581.Spec : Prop :=
  ∀ n, P4897459360446232581.a n = A267183 n

end A267183

/-! ## A267183.P7509953551686353506

`A194960(n+1)+A117188(A103517(n))`
-/

namespace A267183.P7509953551686353506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194960 (n + 1) + A117188 (A103517 n).toNat

end

end A267183.P7509953551686353506

namespace A267183

/-- `A194960(n+1)+A117188(A103517(n))` -/
def P7509953551686353506.Spec : Prop :=
  ∀ n, P7509953551686353506.a n = A267183 n

end A267183

/-! ## A267183.P2369503324792989053

`A016789(n)-A334998(A008576(n))`
-/

namespace A267183.P2369503324792989053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n - A334998 (A008576 n).toNat

end

end A267183.P2369503324792989053

namespace A267183

/-- `A016789(n)-A334998(A008576(n))` -/
def P2369503324792989053.Spec : Prop :=
  ∀ n, P2369503324792989053.a n = A267183 n

end A267183

/-!
# A267184: Row 4 of the square array in A267181.

The programs for A267184, the canonical program `A267184.P2487056433763622166` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267184 has offset 0).

The definition of A267184 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267184.P425192962958745359

`ogf((1+3x-2x^2+3x^3-6x^4+2x^5)/(1-x-x^4+x^5))`
-/

namespace A267184.P425192962958745359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -2, 3, -6, 2] [1, -1, 0, 0, -1, 1] n

end

end A267184.P425192962958745359

namespace A267184

/-- `ogf((1+3x-2x^2+3x^3-6x^4+2x^5)/(1-x-x^4+x^5))` -/
def P425192962958745359.Spec : Prop :=
  ∀ n, P425192962958745359.a n = A267184 n

/-- Found by the tactic `generating_function`. -/
theorem P425192962958745359.correct : P425192962958745359.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267184, Nat.add_sub_cancel, A267184.P425192962958745359.a, A267184.P2487056433763622166.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267184

/-! ## A267184.P3554580757750854299

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=2, a(3)=5, a(4)=0, a(5)=5`
-/

namespace A267184.P3554580757750854299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 2, 5, 0, 5] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A267184.P3554580757750854299

namespace A267184

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P3554580757750854299.Spec : Prop :=
  ∀ n, P3554580757750854299.a n = A267184 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3554580757750854299.correct : P3554580757750854299.Spec := by
  sequence_tactic Tactics.keepers_merged [A267184] [A267184.P3554580757750854299.a, A267184.P2487056433763622166.a] []

end A267184

/-! ## A267184.P2487056433763622166

`a(n-4)+1` with `a(0)=1, a(1)=4, a(2)=2, a(3)=5, a(4)=0`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267184

/-- `a(n-4)+1` -/
def P2487056433763622166.Spec : Prop :=
  ∀ n, (P2487056433763622166.a n : ℤ) = A267184 n

theorem P2487056433763622166.correct : P2487056433763622166.Spec := by
  intro n
  simp only [A267184]

end A267184

/-! ## A267184.P17811351786874300199

`A090964(n)-3*A002265(n)`
-/

namespace A267184.P17811351786874300199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n - 3 * A002265 n

end

end A267184.P17811351786874300199

namespace A267184

/-- `A090964(n)-3*A002265(n)` -/
def P17811351786874300199.Spec : Prop :=
  ∀ n, P17811351786874300199.a n = A267184 n

end A267184

/-! ## A267184.P3870803614680112512

`A090964(n)-A008585(A002265(n))`
-/

namespace A267184.P3870803614680112512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n - A008585 (A002265 n).toNat

end

end A267184.P3870803614680112512

namespace A267184

/-- `A090964(n)-A008585(A002265(n))` -/
def P3870803614680112512.Spec : Prop :=
  ∀ n, P3870803614680112512.a n = A267184 n

end A267184

/-! ## A267184.P14569917113255760326

`A090964(n)-A008585(A004526(A004526(n)))`
-/

namespace A267184.P14569917113255760326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090964 n - A008585 (A004526 (A004526 n).toNat).toNat

end

end A267184.P14569917113255760326

namespace A267184

/-- `A090964(n)-A008585(A004526(A004526(n)))` -/
def P14569917113255760326.Spec : Prop :=
  ∀ n, P14569917113255760326.a n = A267184 n

end A267184

/-!
# A267185: Column 2 of the square array in A267181.

The programs for A267185, the canonical program `A267185.P7462662673042455028` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267185 has offset 0).

The definition of A267185 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267185.P12483809289987501640

`ogf((x-x^2+3x^3-x^4-x^5)/(1-x-x^2+x^3))`
-/

namespace A267185.P12483809289987501640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 3, -1, -1] [1, -1, -1, 1] n

end

end A267185.P12483809289987501640

namespace A267185

/-- `ogf((x-x^2+3x^3-x^4-x^5)/(1-x-x^2+x^3))` -/
def P12483809289987501640.Spec : Prop :=
  ∀ n, P12483809289987501640.a n = A267185 n

/-- Found by the tactic `generating_function`. -/
theorem P12483809289987501640.correct : P12483809289987501640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267185, Nat.add_sub_cancel, A267185.P12483809289987501640.a, A267185.P7462662673042455028.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267185

/-! ## A267185.P13889192717043276131

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=4, a(4)=2, a(5)=5`
-/

namespace A267185.P13889192717043276131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 4, 2, 5] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A267185.P13889192717043276131

namespace A267185

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P13889192717043276131.Spec : Prop :=
  ∀ n, P13889192717043276131.a n = A267185 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13889192717043276131.correct : P13889192717043276131.Spec := by
  sequence_tactic Tactics.keepers_merged [A267185] [A267185.P13889192717043276131.a, A267185.P7462662673042455028.a] []

end A267185

/-! ## A267185.P7462662673042455028

`1+a(n-2)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=4, a(4)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267185

/-- `1+a(n-2)` -/
def P7462662673042455028.Spec : Prop :=
  ∀ n, (P7462662673042455028.a n : ℤ) = A267185 n

theorem P7462662673042455028.correct : P7462662673042455028.Spec := by
  intro n
  simp only [A267185]

end A267185

/-! ## A267185.P5596965593756243061

`2-(a(n-1)-n)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=4`
-/

namespace A267185.P5596965593756243061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 4] fun n a =>
  2 - (a (n - 1) - (n : ℤ))

end

end A267185.P5596965593756243061

namespace A267185

/-- `2-(a(n-1)-n)` -/
def P5596965593756243061.Spec : Prop :=
  ∀ n, P5596965593756243061.a n = A267185 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5596965593756243061.correct : P5596965593756243061.Spec := by
  sequence_tactic Tactics.keepers_merged [A267185] [A267185.P5596965593756243061.a, A267185.P7462662673042455028.a] []

end A267185

/-! ## A267185.P313789143699598722

`A084964(n+1)%(3-n²)`
-/

namespace A267185.P313789143699598722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084964 (n + 1)) (3 - (n ^ 2 : ℤ))

end

end A267185.P313789143699598722

namespace A267185

/-- `A084964(n+1)%(3-n²)` -/
def P313789143699598722.Spec : Prop :=
  ∀ n, P313789143699598722.a n = A267185 n

end A267185

/-! ## A267185.P17341342461408278604

`A186752(n+1)%A097362(n+1)`
-/

namespace A267185.P17341342461408278604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A186752 (n + 1)) (A097362 (n + 1))

end

end A267185.P17341342461408278604

namespace A267185

/-- `A186752(n+1)%A097362(n+1)` -/
def P17341342461408278604.Spec : Prop :=
  ∀ n, P17341342461408278604.a n = A267185 n

end A267185

/-! ## A267185.P9213224269949531061

`C(A084964(n+1), A001399(C(3, n)))`
-/

namespace A267185.P9213224269949531061
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A084964 (n + 1)).toNat (A001399 (Nat.choose 3 n)).toNat

end

end A267185.P9213224269949531061

namespace A267185

/-- `C(A084964(n+1), A001399(C(3, n)))` -/
def P9213224269949531061.Spec : Prop :=
  ∀ n, (P9213224269949531061.a n : ℤ) = A267185 n

end A267185

/-! ## A267185.P13811307766713675143

`A267873(n)-A032766(A004442(n))`
-/

namespace A267185.P13811307766713675143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267873 n - A032766 (A004442 n).toNat

end

end A267185.P13811307766713675143

namespace A267185

/-- `A267873(n)-A032766(A004442(n))` -/
def P13811307766713675143.Spec : Prop :=
  ∀ n, P13811307766713675143.a n = A267185 n

end A267185

/-! ## A267185.P5162545355166064514

`record[A267881(n)]%A266981(n)`
-/

namespace A267185.P5162545355166064514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267881 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A266981 n)

end

end A267185.P5162545355166064514

namespace A267185

/-- `record[A267881(n)]%A266981(n)` -/
def P5162545355166064514.Spec : Prop :=
  ∀ n, P5162545355166064514.a n = A267185 n

end A267185

/-! ## A267185.P13506114134459121850

`Δ[A209350(n)]%A000203(n+1)`
-/

namespace A267185.P13506114134459121850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209350 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000203 (n + 1))

end

end A267185.P13506114134459121850

namespace A267185

/-- `Δ[A209350(n)]%A000203(n+1)` -/
def P13506114134459121850.Spec : Prop :=
  ∀ n, P13506114134459121850.a n = A267185 n

end A267185

/-! ## A267185.P10186800987096083379

`A267186(n+1)+A267182(n)-A267183(n+1)`
-/

namespace A267185.P10186800987096083379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267186 (n + 1) + (A267182 n - A267183 (n + 1))

end

end A267185.P10186800987096083379

namespace A267185

/-- `A267186(n+1)+A267182(n)-A267183(n+1)` -/
def P10186800987096083379.Spec : Prop :=
  ∀ n, P10186800987096083379.a n = A267185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10186800987096083379.correct : P10186800987096083379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267185] [A267185.P10186800987096083379.a, A267185.P7462662673042455028.a] [A267182, A267182.P5612039295454826532.a, A267183, A267183.P10955857836394734763.a, A267186, A267186.P1385868593414665313.a]

end A267185

/-! ## A267185.P2575519661992632560

`Δ[A209350(n)]%A000070(n)`
-/

namespace A267185.P2575519661992632560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209350 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000070 n)

end

end A267185.P2575519661992632560

namespace A267185

/-- `Δ[A209350(n)]%A000070(n)` -/
def P2575519661992632560.Spec : Prop :=
  ∀ n, P2575519661992632560.a n = A267185 n

end A267185

/-! ## A267185.P2920452061572950870

`A267187(2*n)`
-/

namespace A267185.P2920452061572950870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267187 (2 * n)

end

end A267185.P2920452061572950870

namespace A267185

/-- `A267187(2*n)` -/
def P2920452061572950870.Spec : Prop :=
  ∀ n, P2920452061572950870.a n = A267185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2920452061572950870.correct : P2920452061572950870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A267185] [A267185.P2920452061572950870.a, A267185.P7462662673042455028.a] [A267187, A267187.P4570305749466498394.a]

end A267185

/-! ## A267185.P1554425872175211470

`A273834(n)%A047204(n+1)`
-/

namespace A267185.P1554425872175211470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273834 n) (A047204 (n + 1))

end

end A267185.P1554425872175211470

namespace A267185

/-- `A273834(n)%A047204(n+1)` -/
def P1554425872175211470.Spec : Prop :=
  ∀ n, P1554425872175211470.a n = A267185 n

end A267185

/-! ## A267185.P6289069196805026708

`A014681(n)-A025581(A030978(n))`
-/

namespace A267185.P6289069196805026708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 n - A025581 (A030978 n).toNat

end

end A267185.P6289069196805026708

namespace A267185

/-- `A014681(n)-A025581(A030978(n))` -/
def P6289069196805026708.Spec : Prop :=
  ∀ n, P6289069196805026708.a n = A267185 n

end A267185

/-! ## A267185.P13795212019266013552

`A084964(A209278(A052905(n)))`
-/

namespace A267185.P13795212019266013552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084964 (A209278 (A052905 n).toNat).toNat

end

end A267185.P13795212019266013552

namespace A267185

/-- `A084964(A209278(A052905(n)))` -/
def P13795212019266013552.Spec : Prop :=
  ∀ n, P13795212019266013552.a n = A267185 n

end A267185

/-!
# A267186: Column 3 of the square array in A267181.

The programs for A267186, the canonical program `A267186.P1385868593414665313` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267186 has offset 0).

The definition of A267186 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267186.P17974948782407636575

`ogf((2x+x^2-3x^3+3x^4-x^6-x^7)/(1-x-x^3+x^4))`
-/

namespace A267186.P17974948782407636575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, -3, 3, 0, -1, -1] [1, -1, 0, -1, 1] n

end

end A267186.P17974948782407636575

namespace A267186

/-- `ogf((2x+x^2-3x^3+3x^4-x^6-x^7)/(1-x-x^3+x^4))` -/
def P17974948782407636575.Spec : Prop :=
  ∀ n, P17974948782407636575.a n = A267186 n

/-- Found by the tactic `generating_function`. -/
theorem P17974948782407636575.correct : P17974948782407636575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267186, Nat.add_sub_cancel, A267186.P17974948782407636575.a, A267186.P1385868593414665313.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267186

/-! ## A267186.P4970284204038389384

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=0, a(4)=5, a(5)=6, a(6)=2, a(7)=6`
-/

namespace A267186.P4970284204038389384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 0, 5, 6, 2, 6] fun n a =>
  a (n - 1) + a (n - 3) - a (n - 4)

end

end A267186.P4970284204038389384

namespace A267186

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P4970284204038389384.Spec : Prop :=
  ∀ n, P4970284204038389384.a n = A267186 n

end A267186

/-! ## A267186.P1385868593414665313

`a(n-3)+1` with `a(0)=0, a(1)=2, a(2)=3, a(3)=0, a(4)=5, a(5)=6, a(6)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267186

/-- `a(n-3)+1` -/
def P1385868593414665313.Spec : Prop :=
  ∀ n, (P1385868593414665313.a n : ℤ) = A267186 n

theorem P1385868593414665313.correct : P1385868593414665313.Spec := by
  intro n
  simp only [A267186]

end A267186

/-! ## A267186.P6337039914128657610

`A267187(n+1)+A267183(n)-A267184(n+1)`
-/

namespace A267186.P6337039914128657610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267187 (n + 1) + (A267183 n - A267184 (n + 1))

end

end A267186.P6337039914128657610

namespace A267186

/-- `A267187(n+1)+A267183(n)-A267184(n+1)` -/
def P6337039914128657610.Spec : Prop :=
  ∀ n, P6337039914128657610.a n = A267186 n

end A267186

/-! ## A267186.P5438110314494473968

`A267187(A004523(2*n+1))+A102283(n)`
-/

namespace A267186.P5438110314494473968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267187 (A004523 (2 * n + 1)).toNat + A102283 n

end

end A267186.P5438110314494473968

namespace A267186

/-- `A267187(A004523(2*n+1))+A102283(n)` -/
def P5438110314494473968.Spec : Prop :=
  ∀ n, P5438110314494473968.a n = A267186 n

end A267186

/-!
# A267187: Column 4 of the square array in A267181.

The programs for A267187, the canonical program `A267187.P4570305749466498394` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A267187 has offset 0).

The definition of A267187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A267187.P5429375122346559265

`ogf((3x-2x^2+3x^3-4x^4+3x^5-x^8-x^9)/(1-x-x^4+x^5))`
-/

namespace A267187.P5429375122346559265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2, 3, -4, 3, 0, 0, -1, -1] [1, -1, 0, 0, -1, 1] n

end

end A267187.P5429375122346559265

namespace A267187

/-- `ogf((3x-2x^2+3x^3-4x^4+3x^5-x^8-x^9)/(1-x-x^4+x^5))` -/
def P5429375122346559265.Spec : Prop :=
  ∀ n, P5429375122346559265.a n = A267187 n

/-- Found by the tactic `generating_function`. -/
theorem P5429375122346559265.correct : P5429375122346559265.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A267187, Nat.add_sub_cancel, A267187.P5429375122346559265.a, A267187.P4570305749466498394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A267187

/-! ## A267187.P4570305749466498394

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=3, a(2)=1, a(3)=4, a(4)=0, a(5)=6, a(6)=4, a(7)=7, a(8)=2, a(9)=7`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A267187

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P4570305749466498394.Spec : Prop :=
  ∀ n, P4570305749466498394.a n = A267187 n

theorem P4570305749466498394.correct : P4570305749466498394.Spec := by
  intro n
  simp only [A267187]

end A267187

/-!
# A267188: Square array read by antidiagonals: T(i,j) = A267181(i,j) mod 2, with i >= 0, j >= 0.

The programs for A267188, there is no canonical definition to state claims against.
-/

/-! ## A267188.P1641524243319011655

`A267181(C(col(n)+row(n)-col(n)+1, 2)+col(n))%2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A267188.P1641524243319011655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267181 (Nat.choose ((SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + 1).toNat 2 + SequenceMachineLib.triCol n)) 2

end

end A267188.P1641524243319011655

/-! ## A267188.P6161942055080216452

`A267181(C(row(n)-col(n)+col(n)+1, 2)+col(n))%2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A267188.P6161942055080216452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267181 (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triCol n : ℤ) + 1).toNat 2 + SequenceMachineLib.triCol n)) 2

end

end A267188.P6161942055080216452

/-! ## A267188.P9913514852097743832

`A267181(n)%2`
-/

namespace A267188.P9913514852097743832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267181 n) 2

end

end A267188.P9913514852097743832

/-! ## A267188.P3573012290350839500

`and(1, A267181(abs(1-n)+1))`
-/

namespace A267188.P3573012290350839500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A267181 (|1 - (n : ℤ)| + 1).toNat)

end

end A267188.P3573012290350839500

/-! ## A267188.P85947827266166168

`A000035(A267181(n))`
-/

namespace A267188.P85947827266166168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A267181 n).toNat

end

end A267188.P85947827266166168

/-! ## A267188.P1572994636698575099

`A010873(A267181(n)²)`
-/

namespace A267188.P1572994636698575099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A267181 n ^ 2).toNat

end

end A267188.P1572994636698575099

/-! ## A267188.P13151630951020994402

`A091337(A267181(n)²)`
-/

namespace A267188.P13151630951020994402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091337 (A267181 n ^ 2).toNat

end

end A267188.P13151630951020994402

/-! ## A267188.P11826555393371102429

`A098108(A267181(n)²)`
-/

namespace A267188.P11826555393371102429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098108 (A267181 n ^ 2).toNat

end

end A267188.P11826555393371102429

/-! ## A267188.P3500359846766192096

`A267155(A267181(n)+10)`
-/

namespace A267188.P3500359846766192096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267155 (A267181 n + 10).toNat

end

end A267188.P3500359846766192096

/-! ## A267188.P2832511619576886009

`A267179(A267181(n)+24)`
-/

namespace A267188.P2832511619576886009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267179 (A267181 n + 24).toNat

end

end A267188.P2832511619576886009

/-!
# A267189: (Cubes of positive numbers) that are not the sum of three nonzero squares.

The programs for A267189, there is no canonical definition to state claims against.
-/

/-! ## A267189.P12977517325389023945

`eq[A000164(n), A209229(n)]^3`
-/

namespace A267189.P12977517325389023945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 3

end

end A267189.P12977517325389023945

/-! ## A267189.P8766111650143015627

`A000578(eq[A000164(n), A209229(n)])`
-/

namespace A267189.P8766111650143015627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A267189.P8766111650143015627

/-! ## A267189.P9684382512574000803

`∩[A000578(A004436(n+1)), A134739(n+1)]`
-/

namespace A267189.P9684382512574000803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A004436 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134739 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A267189.P9684382512574000803

/-!
# A267190: Number of ON cells after n generations of the cellular automaton on the square grid that is described in the Comments.

The programs for A267190, there is no canonical definition to state claims against.
-/

/-! ## A267190.P8798361224851044545

`A267191(n)+a(n-1)` with `a(0)=0`
-/

namespace A267190.P8798361224851044545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A267191 n + a (n - 1)

end

end A267190.P8798361224851044545

/-! ## A267190.P17844182535556850657

`∑[A267191(A028310(n))]-1`
-/

namespace A267190.P17844182535556850657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267191 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A267190.P17844182535556850657

/-! ## A267190.P10013844530535674310

`∑[A057427(n)*A267191(A028310(n))]`
-/

namespace A267190.P10013844530535674310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A267191 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267190.P10013844530535674310

/-! ## A267190.P18270949417723827717

`∑[A267191(A028310(n))%A006857(n)]`
-/

namespace A267190.P18270949417723827717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267191 (A028310 n).toNat) (A006857 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267190.P18270949417723827717

/-! ## A267190.P7450277234137235408

`∑[A267191(A233583(n+1))%A285665(n)]`
-/

namespace A267190.P7450277234137235408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267191 (A233583 (n + 1)).toNat) (A285665 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A267190.P7450277234137235408

/-! ## A267190.P4141193816019544860

`∑[A267191(n+1)]-A267191(n+1)`
-/

namespace A267190.P4141193816019544860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267191 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A267191 (n + 1)

end

end A267190.P4141193816019544860

/-!
# A267191: Number of new cells turned ON at generation n in cellular automaton described in A267190.

The programs for A267191, there is no canonical definition to state claims against.
-/

/-! ## A267191.P1176677995629306413

`Δ[A267190(n)]`
-/

namespace A267191.P1176677995629306413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267190 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A267191.P1176677995629306413

/-! ## A267191.P5884969002257562430

`A267190(n+1)-A267190(n)`
-/

namespace A267191.P5884969002257562430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267190 (n + 1) - A267190 n

end

end A267191.P5884969002257562430

/-! ## A267191.P15902619260834449199

`record[A267190(abs(1-n))]-A267190(n)`
-/

namespace A267191.P15902619260834449199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267190 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A267190 n

end

end A267191.P15902619260834449199

/-! ## A267191.P5975011601366574703

`A267190(n+1)+or(-A267190(n), A001221(n+1))`
-/

namespace A267191.P5975011601366574703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267190 (n + 1) + Int.lor (-A267190 n) (A001221 (n + 1))

end

end A267191.P5975011601366574703

/-! ## A267191.P466821288226385051

`A267190(n+1)+A024000(A267190(n)+1)`
-/

namespace A267191.P466821288226385051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267190 (n + 1) + A024000 (A267190 n + 1).toNat

end

end A267191.P466821288226385051

/-! ## A267191.P14565422366219769685

`A016813(A293392(n))-A267190(n)`
-/

namespace A267191.P14565422366219769685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (A293392 n).toNat - A267190 n

end

end A267191.P14565422366219769685

/-!
# A267192: Column 3 of triangle in A059317 (the Pascal "Rhombus").

The programs for A267192, there is no canonical definition to state claims against.
-/

/-! ## A267192.P7013213168939683941

`A059317(∑[2*n]+3)%A147193(n+1)`
-/

namespace A267192.P7013213168939683941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059317 (∑ j ∈ Finset.range (n + 1), f1 j + 3)) (A147193 (n + 1))

end

end A267192.P7013213168939683941

/-! ## A267192.P5828146850578721359

`A274715(A271270(n)+A004525(n))`
-/

namespace A267192.P5828146850578721359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274715 (A271270 n + A004525 n).toNat

end

end A267192.P5828146850578721359

/-! ## A267192.P10884885322721041845

`A070107(A154638(n)+A056343(n+1))`
-/

namespace A267192.P10884885322721041845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070107 (A154638 n + A056343 (n + 1)).toNat

end

end A267192.P10884885322721041845

/-!
# A267193: Complement obverse of n.

The programs for A267193, there is no canonical definition to state claims against.
-/

/-! ## A267193.P1912786087586855145

`A061601(n)+A056965(n)`
-/

namespace A267193.P1912786087586855145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + A056965 n

end

end A267193.P1912786087586855145

/-! ## A267193.P17853137585714397891

`A056965(n)+A178914(n)-1`
-/

namespace A267193.P17853137585714397891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056965 n + (A178914 n - 1)

end

end A267193.P17853137585714397891

/-! ## A267193.P11675466192041740752

`A061601(n)+n-A004086(n)`
-/

namespace A267193.P11675466192041740752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + ((n : ℤ) - A004086 n)

end

end A267193.P11675466192041740752

/-! ## A267193.P11978346448814117335

`A061601(n)+A160928(n+1)-1`
-/

namespace A267193.P11978346448814117335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + (A160928 (n + 1) - 1)

end

end A267193.P11978346448814117335

/-! ## A267193.P8070745727432066153

`A111708(n)/(n+1)-A004086(n)`
-/

namespace A267193.P8070745727432066153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111708 n : ℚ) / (n + 1 : ℚ) - (A004086 n : ℚ)

end

end A267193.P8070745727432066153

/-! ## A267193.P13297047855221457818

`A061601(n)+2*n-A056964(n)`
-/

namespace A267193.P13297047855221457818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + ((2 * n : ℤ) - A056964 n)

end

end A267193.P13297047855221457818

/-! ## A267193.P16160975641048578405

`A061601(n)+n-xor(n, A256756(n))`
-/

namespace A267193.P16160975641048578405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + ((n : ℤ) - Int.xor (n : ℤ) (A256756 n))

end

end A267193.P16160975641048578405

/-! ## A267193.P4426759426694729206

`A056965(n)+A055120(A048379(n))`
-/

namespace A267193.P4426759426694729206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056965 n + A055120 (A048379 n).toNat

end

end A267193.P4426759426694729206

/-! ## A267193.P5215789639926213049

`A023443(A160928(n+1)+A061601(n))`
-/

namespace A267193.P5215789639926213049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A160928 (n + 1) + A061601 n).toNat

end

end A267193.P5215789639926213049

/-! ## A267193.P471274208094563842

`A005843(n)+A061601(n)-A056964(n)`
-/

namespace A267193.P471274208094563842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (A061601 n - A056964 n)

end

end A267193.P471274208094563842

/-! ## A267193.P1708596392925714720

`A061601(n)-A001489(n)-A004086(n)`
-/

namespace A267193.P1708596392925714720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n - A001489 n - A004086 n

end

end A267193.P1708596392925714720

/-! ## A267193.P1292957035030923391

`A061601(n)+n-A004093(5*n)`
-/

namespace A267193.P1292957035030923391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061601 n + ((n : ℤ) - A004093 (5 * n))

end

end A267193.P1292957035030923391

/-!
# A267194: Indices of zeros (winning positions) in A046695 (Sprague-Grundy values for the game Couples-are-Forever).

The programs for A267194, there is no canonical definition to state claims against.
-/

/-! ## A267194.P2935119586946545401

`A046696(n)-1`
-/

namespace A267194.P2935119586946545401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046696 n - 1

end

end A267194.P2935119586946545401

/-! ## A267194.P16477155175391720779

`eq[0, A046695(n)]`
-/

namespace A267194.P16477155175391720779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A267194.P16477155175391720779

/-! ## A267194.P18339131919364707334

`A023443(A046696(n))`
-/

namespace A267194.P18339131919364707334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A046696 n).toNat

end

end A267194.P18339131919364707334

/-! ## A267194.P12806278042101354781

`A023444(A046696(n)+1)`
-/

namespace A267194.P12806278042101354781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A046696 n + 1).toNat

end

end A267194.P12806278042101354781

/-! ## A267194.P12785277444929213816

`A289207(A046696(n)+1)`
-/

namespace A267194.P12785277444929213816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A046696 n + 1).toNat

end

end A267194.P12785277444929213816

/-!
# A267196: Labeled graded semiorders.

The programs for A267196, there is no canonical definition to state claims against.
-/

/-! ## A267196.P4015835522079037621

`or(1, A000556(n)-A320352(n))`
-/

namespace A267196.P4015835522079037621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000556 n - A320352 n)

end

end A267196.P4015835522079037621

/-! ## A267196.P18059260943299349535

`(2*A000556(n))%A000557(n)+1`
-/

namespace A267196.P18059260943299349535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A000556 n) (A000557 n) + 1

end

end A267196.P18059260943299349535

/-! ## A267196.P7383281219521648504

`A000556(n)+A057427(n)-A320352(n)`
-/

namespace A267196.P7383281219521648504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000556 n + (A057427 n - A320352 n)

end

end A267196.P7383281219521648504

/-! ## A267196.P12692702068847357054

`A000556(n)+A178489(n)-A320352(n)`
-/

namespace A267196.P12692702068847357054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000556 n + (A178489 n - A320352 n)

end

end A267196.P12692702068847357054

/-! ## A267196.P7774349153329828714

`A000556(n)+abs(A011590(n))-A320352(n)`
-/

namespace A267196.P7774349153329828714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000556 n + (|A011590 n| - A320352 n)

end

end A267196.P7774349153329828714

/-!
# A267197: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267197, there is no canonical definition to state claims against.
-/

/-! ## A267197.P17655614263764167663

`A267401(n+1)-A055641(A219110(3*n+5))`
-/

namespace A267197.P17655614263764167663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267401 (n + 1) - A055641 (A219110 (3 * n + 5)).toNat

end

end A267197.P17655614263764167663

/-! ## A267197.P4406086098466376943

`C(A267401(n+1), A325622(A274391(n)))`
-/

namespace A267197.P4406086098466376943
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A267401 (n + 1)).toNat (A325622 (A274391 n).toNat).toNat

end

end A267197.P4406086098466376943

/-! ## A267197.P16779406322838301891

`C(A267401(n+1), A267401(A266832(n+1)+1))`
-/

namespace A267197.P16779406322838301891
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A267401 (n + 1)).toNat (A267401 (A266832 (n + 1) + 1).toNat).toNat

end

end A267197.P16779406322838301891

/-! ## A267197.P2027160006059330252

`A267401(n+1)+A178798(A131689(n))`
-/

namespace A267197.P2027160006059330252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267401 (n + 1) + A178798 (A131689 n).toNat

end

end A267197.P2027160006059330252

/-! ## A267197.P5977148596607702760

`C(A267401(n+1), A352650(A266832(n+1)))`
-/

namespace A267197.P5977148596607702760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A267401 (n + 1)).toNat (A352650 (A266832 (n + 1)).toNat).toNat

end

end A267197.P5977148596607702760

/-!
# A267198: Number of nX(n+2) arrays of permutations of n+2 copies of 0..n-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267198, there is no canonical definition to state claims against.
-/

/-! ## A267198.P12502104401597934505

`A267197(∑[4*(n+1)])`
-/

namespace A267198.P12502104401597934505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A267198.P12502104401597934505

/-!
# A267199: Number of nX(n+3) arrays of permutations of n+3 copies of 0..n-1 with every element equal to or 1 greater than any north, southwest or northwest neighbors modulo n and the upper left element equal to 0.

The programs for A267199, there is no canonical definition to state claims against.
-/

/-! ## A267199.P16013178837337625061

`A267197(∑[4*n+6]+1)`
-/

namespace A267199.P16013178837337625061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267197 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A267199.P16013178837337625061

