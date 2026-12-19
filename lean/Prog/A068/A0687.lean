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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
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
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A068700: The concatenation of n with n-1 and n with n+1 both yield primes (twin primes).

The programs for A068700, there is no canonical definition to state claims against.
-/

/-! ## A068700.P15357875915059022578

`A030127(A102478(n+1))`
-/

namespace A068700.P15357875915059022578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030127 (A102478 (n + 1)).toNat

end

end A068700.P15357875915059022578

/-!
# A068701: Primes in the concatenation n^2, n and 1.

The programs for A068701, there is no canonical definition to state claims against.
-/

/-! ## A068701.P4553231120439588727

`10*A055436(A068702(n+1))+1`
-/

namespace A068701.P4553231120439588727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A055436 (A068702 (n + 1)).toNat + 1

end

end A068701.P4553231120439588727

/-! ## A068701.P406602403284276148

`p?[10*A055436(n+1)+1]`
-/

namespace A068701.P406602403284276148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A055436 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A068701.P406602403284276148

/-!
# A068708: Squares whose digits can be arranged in increasing cyclic order - to form a substring of 123456789012345678901234567890...

The programs for A068708, there is no canonical definition to state claims against.
-/

/-! ## A068708.P2659464226528058341

`∩[A076966(n+1), A078255(n+1)]`
-/

namespace A068708.P2659464226528058341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068708.P2659464226528058341

/-! ## A068708.P12303201666339267487

`∩[A052046(n+1), A076966(n+1)]`
-/

namespace A068708.P12303201666339267487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068708.P12303201666339267487

/-! ## A068708.P13718784081534243262

`∩[A076966(n+1), A119509(n+1)²]`
-/

namespace A068708.P13718784081534243262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068708.P13718784081534243262

/-! ## A068708.P14435504306503461293

`∩[A052062(n+1), A076966(n+1)]`
-/

namespace A068708.P14435504306503461293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068708.P14435504306503461293

/-! ## A068708.P17305443011720178087

`∩[A050749(n+1), A076966(n+1)]`
-/

namespace A068708.P17305443011720178087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068708.P17305443011720178087

/-!
# A068710: Primes whose digits can be arranged in increasing cyclic order - to form a substring of 123456789012345678901234567890...

The programs for A068710, there is no canonical definition to state claims against.
-/

/-! ## A068710.P1851127855160123196

`∩[A029743(n+1), A376300(n+1)]`
-/

namespace A068710.P1851127855160123196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068710.P1851127855160123196

/-! ## A068710.P3392760511026813846

`p?[A376300(n+1)]`
-/

namespace A068710.P3392760511026813846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A068710.P3392760511026813846

/-! ## A068710.P12366747184574977840

`∩[A082646(n+1), A376300(n+1)]`
-/

namespace A068710.P12366747184574977840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068710.P12366747184574977840

/-! ## A068710.P253841486556211349

`∩[A029743(n+1), A252490(n+1)]`
-/

namespace A068710.P253841486556211349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252490 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068710.P253841486556211349

/-! ## A068710.P8300799572080968189

`∩[A050757(n+1), A376300(n+1)]`
-/

namespace A068710.P8300799572080968189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068710.P8300799572080968189

/-! ## A068710.P15758822463232196981

`∩[A000040(n+1), A376300(n+1)]`
-/

namespace A068710.P15758822463232196981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068710.P15758822463232196981

/-! ## A068710.P9961789329928885170

`filter[A376300(n+2), A010051(#)]`
-/

namespace A068710.P9961789329928885170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A068710.P9961789329928885170

/-!
# A068711: S(n; 0,1) = S(n; 2,3) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068711, the canonical program `A068711.P4697989573716452884` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068711 has offset 1).

The definition of A068711 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068711.P4697989573716452884

`ogf((6x^2-24x^3+32x^4+16x^5-32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068711

/-- `ogf((6x^2-24x^3+32x^4+16x^5-32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P4697989573716452884.Spec : Prop :=
  ∀ n, P4697989573716452884.a n = A068711 (n + 1)

theorem P4697989573716452884.correct : P4697989573716452884.Spec := by
  intro n
  simp only [A068711, Nat.add_sub_cancel]

end A068711

/-! ## A068711.P14022892088368896816

`Δ[A068777(n+1)]-2*A068786(n+1)`
-/

namespace A068711.P14022892088368896816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068777 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A068786 (n + 1)

end

end A068711.P14022892088368896816

namespace A068711

/-- `Δ[A068777(n+1)]-2*A068786(n+1)` -/
def P14022892088368896816.Spec : Prop :=
  ∀ n, P14022892088368896816.a n = A068711 (n + 1)

end A068711

/-! ## A068711.P463454906307098946

`(Δ[A068778(n+1)]-A068788(n+1))/2`
-/

namespace A068711.P463454906307098946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068778 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068788 (n + 1) : ℚ) / 2

end

end A068711.P463454906307098946

namespace A068711

/-- `(Δ[A068778(n+1)]-A068788(n+1))/2` -/
def P463454906307098946.Spec : Prop :=
  ∀ n, P463454906307098946.a n = (A068711 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P463454906307098946.correct : P463454906307098946.Spec := by
  intro n
  simp only [A068711, Nat.add_sub_cancel, A068711.P463454906307098946.f1, A068711.P463454906307098946.a, A068711.P4697989573716452884.a, A068778, A068778.P10395922613221911218.a, A068788, A068788.P8228262933204331409.f1, A068788.P8228262933204331409.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068711

/-!
# A068712: Primes of the form 5*2^k + 3.

The programs for A068712, there is no canonical definition to state claims against.
-/

/-! ## A068712.P6324907476577421647

`A153894(A058586(n+1))+4`
-/

namespace A068712.P6324907476577421647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 (A058586 (n + 1)).toNat + 4

end

end A068712.P6324907476577421647

/-! ## A068712.P4547675063564204803

`A083575(A068713(n+1)+1)+2`
-/

namespace A068712.P4547675063564204803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083575 (A068713 (n + 1) + 1).toNat + 2

end

end A068712.P4547675063564204803

/-! ## A068712.P17768629924224479304

`A153894(A068713(n+1)+1)+4`
-/

namespace A068712.P17768629924224479304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 (A068713 (n + 1) + 1).toNat + 4

end

end A068712.P17768629924224479304

/-! ## A068712.P6832325135631781735

`A048487(A068713(n+1)+1)+7`
-/

namespace A068712.P6832325135631781735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048487 (A068713 (n + 1) + 1).toNat + 7

end

end A068712.P6832325135631781735

/-! ## A068712.P5473768297645679214

`A154252(A068713(n+1)+1)+11`
-/

namespace A068712.P5473768297645679214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154252 (A068713 (n + 1) + 1).toNat + 11

end

end A068712.P5473768297645679214

/-!
# A068713: Numbers k for which 10*2^k + 3 is a prime (giving terms of A068712).

The programs for A068713, there is no canonical definition to state claims against.
-/

/-! ## A068713.P9869402473599234135

`A058586(1+n)-1`
-/

namespace A068713.P9869402473599234135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058586 (1 + n) - 1

end

end A068713.P9869402473599234135

/-! ## A068713.P6846654253555399181

`A023443(A058586(n+1))`
-/

namespace A068713.P6846654253555399181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A058586 (n + 1)).toNat

end

end A068713.P6846654253555399181

/-! ## A068713.P10242919886614176288

`eq[1, A247341(n)]`
-/

namespace A068713.P10242919886614176288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247341 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068713.P10242919886614176288

/-!
# A068714: Primes formed from a concatenation of 2 and 3^k for some k.

The programs for A068714, there is no canonical definition to state claims against.
-/

/-! ## A068714.P3278576734127785528

`A087556(3^(n+1)+2)`
-/

namespace A068714.P3278576734127785528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087556 (3 ^ (n + 1) + 2)

end

end A068714.P3278576734127785528

/-!
# A068715: Primes of the form 10*3^k + 1.

The programs for A068715, there is no canonical definition to state claims against.
-/

/-! ## A068715.P12877833922618440029

`A068841(A005539(n+1))`
-/

namespace A068715.P12877833922618440029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068841 (A005539 (n + 1)).toNat

end

end A068715.P12877833922618440029

/-! ## A068715.P13348552990614237916

`∩[A354524(n+1), A199112(n)]`
-/

namespace A068715.P13348552990614237916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199112 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068715.P13348552990614237916

/-! ## A068715.P7793798951443813595

`∩[A188793(n+1), A354524(n+1)]`
-/

namespace A068715.P7793798951443813595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354524 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068715.P7793798951443813595

/-! ## A068715.P7322052171912614072

`A199112(A005539(n+1)%A000079(n))`
-/

namespace A068715.P7322052171912614072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199112 (Int.tmod (A005539 (n + 1)) (A000079 n)).toNat

end

end A068715.P7322052171912614072

/-! ## A068715.P15529670968833996826

`∩[A002200(n+1), A199112(n)]`
-/

namespace A068715.P15529670968833996826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199112 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068715.P15529670968833996826

/-!
# A068716: a(n) = 1 if x^2 + 1 = n * y^2 has infinitely many solutions in integers (x,y), otherwise a(n) = 0.

The programs for A068716, there is no canonical definition to state claims against.
-/

/-! ## A068716.P10764362052405965727

`1-A067280(n+1)%2`
-/

namespace A068716.P10764362052405965727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (A067280 (n + 1)) 2

end

end A068716.P10764362052405965727

/-! ## A068716.P18080609736824935066

`A003285(1+n)%2`
-/

namespace A068716.P18080609736824935066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003285 (1 + n)) 2

end

end A068716.P18080609736824935066

/-! ## A068716.P3130332117585390274

`and(1, A003285(n+1))`
-/

namespace A068716.P3130332117585390274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A003285 (n + 1))

end

end A068716.P3130332117585390274

/-! ## A068716.P13259159645676660877

`Δ[fp[A003814(n+1)]]`
-/

namespace A068716.P13259159645676660877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A068716.P13259159645676660877

/-! ## A068716.P7487724106125742905

`Δ[fp[A031396(n+2)]]`
-/

namespace A068716.P7487724106125742905
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A068716.P7487724106125742905

/-! ## A068716.P11090486847398383315

`log2(gcd(2, A067280(n+1)))`
-/

namespace A068716.P11090486847398383315
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A067280 (n + 1)) : ℝ)

end

end A068716.P11090486847398383315

/-! ## A068716.P6007199471984350145

`A000035(A003285(n+1))`
-/

namespace A068716.P6007199471984350145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A003285 (n + 1)).toNat

end

end A068716.P6007199471984350145

/-! ## A068716.P1128687649168416856

`A010873(A003285(n+1)²)`
-/

namespace A068716.P1128687649168416856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A003285 (n + 1) ^ 2).toNat

end

end A068716.P1128687649168416856

/-! ## A068716.P16485353000970875840

`A014707(2*A003285(n+1))`
-/

namespace A068716.P16485353000970875840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (2 * A003285 (n + 1)).toNat

end

end A068716.P16485353000970875840

/-! ## A068716.P4430150333863424427

`A021913(2*A003285(n+1))`
-/

namespace A068716.P4430150333863424427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 (2 * A003285 (n + 1)).toNat

end

end A068716.P4430150333863424427

/-! ## A068716.P7468381643235724227

`A073089(2*A067280(n+1))`
-/

namespace A068716.P7468381643235724227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073089 (2 * A067280 (n + 1)).toNat

end

end A068716.P7468381643235724227

/-! ## A068716.P10093650471031583526

`A097853(n+1)%A275437(n)`
-/

namespace A068716.P10093650471031583526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097853 (n + 1)) (A275437 n)

end

end A068716.P10093650471031583526

/-! ## A068716.P15537252139174841598

`A040001(A003285(n+1)+1)-1`
-/

namespace A068716.P15537252139174841598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A003285 (n + 1) + 1).toNat - 1

end

end A068716.P15537252139174841598

/-! ## A068716.P3577438382954604614

`A014577(2*(A003285(n+1)+1))`
-/

namespace A068716.P3577438382954604614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014577 (2 * (A003285 (n + 1) + 1)).toNat

end

end A068716.P3577438382954604614

/-! ## A068716.P13800811346850070293

`A010873(2*A003285(n+1))/2`
-/

namespace A068716.P13800811346850070293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010873 (2 * A003285 (n + 1)).toNat : ℚ) / 2

end

end A068716.P13800811346850070293

/-! ## A068716.P18051290926309036535

`val(A020639(A003285(n+1)+1), 2)`
-/

namespace A068716.P18051290926309036535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A020639 (A003285 (n + 1) + 1).toNat).toNat 2

end

end A068716.P18051290926309036535

/-! ## A068716.P1675014695899342014

`and(1, A006703(n+1)+A002349(n+1))`
-/

namespace A068716.P1675014695899342014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A006703 (n + 1) + A002349 (n + 1))

end

end A068716.P1675014695899342014

/-! ## A068716.P7189145369980339233

`A267848(A009531(A067280(n+1))²)`
-/

namespace A068716.P7189145369980339233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267848 (A009531 (A067280 (n + 1)).toNat ^ 2).toNat

end

end A068716.P7189145369980339233

/-!
# A068717: a(n) = -1 if A067280(n) == 0 (mod 2), otherwise a(n) = A049240(n).

The programs for A068717, there is no canonical definition to state claims against.
-/

/-! ## A068717.P5301190449717516231

`(-(Δ[comp[∑[2*n]]]%2))^A097853(n+1)`
-/

namespace A068717.P5301190449717516231
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 2 : ℚ) ^ (A097853 (n + 1) : ℤ)

end

end A068717.P5301190449717516231

/-! ## A068717.P13568672291513045980

`A105812(A067280(1+n))`
-/

namespace A068717.P13568672291513045980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105812 (A067280 (1 + n)).toNat

end

end A068717.P13568672291513045980

/-! ## A068717.P6164735620947218694

`-A062157(A003285(n+1))`
-/

namespace A068717.P6164735620947218694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A062157 (A003285 (n + 1)).toNat

end

end A068717.P6164735620947218694

/-! ## A068717.P59245719233948189

`A049240(n+1)-2*A068716(n+1)`
-/

namespace A068717.P59245719233948189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) - 2 * A068716 (n + 1)

end

end A068717.P59245719233948189

/-! ## A068717.P9919070746100783098

`or(-A068716(n+1), ∑{d}[n+1, A000040(#)]%2)`
-/

namespace A068717.P9919070746100783098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A068716 (n + 1)) (Int.tmod (∑ d ∈ Nat.divisors (f1 n), A000040 d) 2)

end

end A068717.P9919070746100783098

/-! ## A068717.P16371711070131555405

`or(-A068716(n+1), and(1, A000005(4*(n+1))+1))`
-/

namespace A068717.P16371711070131555405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (-A068716 (n + 1)) (Int.land 1 (A000005 (4 * (n + 1)) + 1))

end

end A068717.P16371711070131555405

/-! ## A068717.P17850324362308745006

`-A258998(A003285(n+1)²)`
-/

namespace A068717.P17850324362308745006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A258998 (A003285 (n + 1) ^ 2).toNat

end

end A068717.P17850324362308745006

/-! ## A068717.P5565396053165626724

`1-A084099(A003285(n+1)²)`
-/

namespace A068717.P5565396053165626724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A084099 (A003285 (n + 1) ^ 2).toNat

end

end A068717.P5565396053165626724

/-!
# A068719: Arithmetic derivative of even numbers: a(n) = n+2*A003415(n).

The programs for A068719, the canonical program `A068719.P3996091434166805245` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068719 has offset 1).

The definition of A068719 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1+2*A003415(n+1)` (program `A068719.P3996091434166805245`, by `A068719.P3996091434166805245.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A068719.P3996091434166805245

`n+1+2*A003415(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A068719

/-- `n+1+2*A003415(n+1)` -/
def P3996091434166805245.Spec : Prop :=
  ∀ n, P3996091434166805245.a n = A068719 (n + 1)

theorem P3996091434166805245.correct : P3996091434166805245.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel]

end A068719

/-! ## A068719.P9362273279578332627

`A003415(A005843(n+1))`
-/

namespace A068719.P9362273279578332627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A005843 (n + 1)).toNat

end

end A068719.P9362273279578332627

namespace A068719

/-- `A003415(A005843(n+1))` -/
def P9362273279578332627.Spec : Prop :=
  ∀ n, P9362273279578332627.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P10503355316932523067

`∑[2*A258057(n)+1]`
-/

namespace A068719.P10503355316932523067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A258057 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068719.P10503355316932523067

namespace A068719

/-- `∑[2*A258057(n)+1]` -/
def P10503355316932523067.Spec : Prop :=
  ∀ n, P10503355316932523067.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P8505740237976684028

`∑{d}[2*(n+1), A300251(#)]`
-/

namespace A068719.P8505740237976684028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A300251 d

end

end A068719.P8505740237976684028

namespace A068719

/-- `∑{d}[2*(n+1), A300251(#)]` -/
def P8505740237976684028.Spec : Prop :=
  ∀ n, P8505740237976684028.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P9686468385059407401

`2*A129283(n+1)-(n+1)`
-/

namespace A068719.P9686468385059407401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129283 (n + 1) - (n + 1 : ℤ)

end

end A068719.P9686468385059407401

namespace A068719

/-- `2*A129283(n+1)-(n+1)` -/
def P9686468385059407401.Spec : Prop :=
  ∀ n, P9686468385059407401.a n = A068719 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9686468385059407401.correct : P9686468385059407401.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P9686468385059407401.a, A068719.P3996091434166805245.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P13440888404860925871

`2*(n+1)-A369052(n+1)`
-/

namespace A068719.P13440888404860925871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A369052 (n + 1)

end

end A068719.P13440888404860925871

namespace A068719

/-- `2*(n+1)-A369052(n+1)` -/
def P13440888404860925871.Spec : Prop :=
  ∀ n, P13440888404860925871.a n = A068719 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13440888404860925871.correct : P13440888404860925871.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P13440888404860925871.a, A068719.P3996091434166805245.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A369052, A369052.P13766350415687932564.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P12164187169811662959

`A068720(n+1)/(n+1)+n+1`
-/

namespace A068719.P12164187169811662959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068720 (n + 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ)

end

end A068719.P12164187169811662959

namespace A068719

/-- `A068720(n+1)/(n+1)+n+1` -/
def P12164187169811662959.Spec : Prop :=
  ∀ n, P12164187169811662959.a n = (A068719 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12164187169811662959.correct : P12164187169811662959.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P12164187169811662959.a, A068719.P3996091434166805245.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068720, A068720.P10763001539119825383.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P7776677779460480593

`A129283(n+1)+A003415(n+1)`
-/

namespace A068719.P7776677779460480593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129283 (n + 1) + A003415 (n + 1)

end

end A068719.P7776677779460480593

namespace A068719

/-- `A129283(n+1)+A003415(n+1)` -/
def P7776677779460480593.Spec : Prop :=
  ∀ n, P7776677779460480593.a n = A068719 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7776677779460480593.correct : P7776677779460480593.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P7776677779460480593.a, A068719.P3996091434166805245.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P9520443098904436387

`A300252(2*(n+1))+A300251(2*(n+1))`
-/

namespace A068719.P9520443098904436387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300252 (2 * (n + 1)) + A300251 (2 * (n + 1))

end

end A068719.P9520443098904436387

namespace A068719

/-- `A300252(2*(n+1))+A300251(2*(n+1))` -/
def P9520443098904436387.Spec : Prop :=
  ∀ n, P9520443098904436387.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P11636980693102852909

`A000203(2*(n+1))-A343224(2*(n+1))`
-/

namespace A068719.P11636980693102852909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * (n + 1)) - A343224 (2 * (n + 1))

end

end A068719.P11636980693102852909

namespace A068719

/-- `A000203(2*(n+1))-A343224(2*(n+1))` -/
def P11636980693102852909.Spec : Prop :=
  ∀ n, P11636980693102852909.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P2366540382688133709

`A319684(2*(n+1))-A319683(2*(n+1))`
-/

namespace A068719.P2366540382688133709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319684 (2 * (n + 1)) - A319683 (2 * (n + 1))

end

end A068719.P2366540382688133709

namespace A068719

/-- `A319684(2*(n+1))-A319683(2*(n+1))` -/
def P2366540382688133709.Spec : Prop :=
  ∀ n, P2366540382688133709.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P7631919882942119882

`A356253(2*(n+1))-A369657(2*(n+1))`
-/

namespace A068719.P7631919882942119882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356253 (2 * (n + 1)) - A369657 (2 * (n + 1))

end

end A068719.P7631919882942119882

namespace A068719

/-- `A356253(2*(n+1))-A369657(2*(n+1))` -/
def P7631919882942119882.Spec : Prop :=
  ∀ n, P7631919882942119882.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P9802345337214131913

`A348492(2*(n+1))*A348493(2*(n+1))`
-/

namespace A068719.P9802345337214131913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348492 (2 * (n + 1)) * A348493 (2 * (n + 1))

end

end A068719.P9802345337214131913

namespace A068719

/-- `A348492(2*(n+1))*A348493(2*(n+1))` -/
def P9802345337214131913.Spec : Prop :=
  ∀ n, P9802345337214131913.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P17849287908724154909

`A001489(n+1)+2*A129283(n+1)`
-/

namespace A068719.P17849287908724154909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 1) + 2 * A129283 (n + 1)

end

end A068719.P17849287908724154909

namespace A068719

/-- `A001489(n+1)+2*A129283(n+1)` -/
def P17849287908724154909.Spec : Prop :=
  ∀ n, P17849287908724154909.a n = A068719 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17849287908724154909.correct : P17849287908724154909.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P17849287908724154909.a, A068719.P3996091434166805245.a, A001489, A001489.P15233530513763566776.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A129283, A129283.P3962818557550655141.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P3793901511830147069

`A003415(n+1)+A003415(n+1)-A001489(n+1)`
-/

namespace A068719.P3793901511830147069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) + (A003415 (n + 1) - A001489 (n + 1))

end

end A068719.P3793901511830147069

namespace A068719

/-- `A003415(n+1)+A003415(n+1)-A001489(n+1)` -/
def P3793901511830147069.Spec : Prop :=
  ∀ n, P3793901511830147069.a n = A068719 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3793901511830147069.correct : P3793901511830147069.Spec := by
  intro n
  simp only [A068719, Nat.add_sub_cancel, A068719.P3793901511830147069.a, A068719.P3996091434166805245.a, A001489, A001489.P15233530513763566776.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068719

/-! ## A068719.P1725555832344466379

`n+1+2*A319703(2*(n+1))`
-/

namespace A068719.P1725555832344466379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + 2 * A319703 (2 * (n + 1))

end

end A068719.P1725555832344466379

namespace A068719

/-- `n+1+2*A319703(2*(n+1))` -/
def P1725555832344466379.Spec : Prop :=
  ∀ n, P1725555832344466379.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P4776505748766645164

`A319703(2*(n+1))+A129283(n+1)`
-/

namespace A068719.P4776505748766645164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319703 (2 * (n + 1)) + A129283 (n + 1)

end

end A068719.P4776505748766645164

namespace A068719

/-- `A319703(2*(n+1))+A129283(n+1)` -/
def P4776505748766645164.Spec : Prop :=
  ∀ n, P4776505748766645164.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P14942667418401911281

`A329039(2*(n+1))+A069359(2*(n+1))`
-/

namespace A068719.P14942667418401911281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329039 (2 * (n + 1)) + A069359 (2 * (n + 1))

end

end A068719.P14942667418401911281

namespace A068719

/-- `A329039(2*(n+1))+A069359(2*(n+1))` -/
def P14942667418401911281.Spec : Prop :=
  ∀ n, P14942667418401911281.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P13796591103608478253

`A348975(2*(n+1))+A322582(2*(n+1))`
-/

namespace A068719.P13796591103608478253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348975 (2 * (n + 1)) + A322582 (2 * (n + 1))

end

end A068719.P13796591103608478253

namespace A068719

/-- `A348975(2*(n+1))+A322582(2*(n+1))` -/
def P13796591103608478253.Spec : Prop :=
  ∀ n, P13796591103608478253.a n = A068719 (n + 1)

end A068719

/-! ## A068719.P10268704478447917405

`A347087(2*(n+1))-A347083(2*(n+1))`
-/

namespace A068719.P10268704478447917405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347087 (2 * (n + 1)) - A347083 (2 * (n + 1))

end

end A068719.P10268704478447917405

namespace A068719

/-- `A347087(2*(n+1))-A347083(2*(n+1))` -/
def P10268704478447917405.Spec : Prop :=
  ∀ n, P10268704478447917405.a n = A068719 (n + 1)

end A068719

/-!
# A068720: Arithmetic derivative of squares: a(n) = 2*n*A003415(n).

The programs for A068720, the canonical program `A068720.P10763001539119825383` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068720 has offset 1).

The definition of A068720 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)*A003415(n+1)` (program `A068720.P10763001539119825383`, by `A068720.P10763001539119825383.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A068720.P10763001539119825383

`2*(n+1)*A003415(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A068720

/-- `2*(n+1)*A003415(n+1)` -/
def P10763001539119825383.Spec : Prop :=
  ∀ n, P10763001539119825383.a n = A068720 (n + 1)

theorem P10763001539119825383.correct : P10763001539119825383.Spec := by
  intro n
  simp only [A068720, Nat.add_sub_cancel]

end A068720

/-! ## A068720.P10630704491538000618

`A235711(2*(n+1))`
-/

namespace A068720.P10630704491538000618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235711 (2 * (n + 1))

end

end A068720.P10630704491538000618

namespace A068720

/-- `A235711(2*(n+1))` -/
def P10630704491538000618.Spec : Prop :=
  ∀ n, P10630704491538000618.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P10354289528778721634

`A003415((n+1)²)`
-/

namespace A068720.P10354289528778721634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 ((n + 1) ^ 2)

end

end A068720.P10354289528778721634

namespace A068720

/-- `A003415((n+1)²)` -/
def P10354289528778721634.Spec : Prop :=
  ∀ n, P10354289528778721634.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P10004565241284058400

`2*A190116(n+1)`
-/

namespace A068720.P10004565241284058400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A190116 (n + 1)

end

end A068720.P10004565241284058400

namespace A068720

/-- `2*A190116(n+1)` -/
def P10004565241284058400.Spec : Prop :=
  ∀ n, P10004565241284058400.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P10184485778122375966

`∑[2*Δ[n*A003415(n)]]`
-/

namespace A068720.P10184485778122375966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003415 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068720.P10184485778122375966

namespace A068720

/-- `∑[2*Δ[n*A003415(n)]]` -/
def P10184485778122375966.Spec : Prop :=
  ∀ n, P10184485778122375966.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P6623618066409254596

`2*(n+1)*∑[A258057(n)]`
-/

namespace A068720.P6623618066409254596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A068720.P6623618066409254596

namespace A068720

/-- `2*(n+1)*∑[A258057(n)]` -/
def P6623618066409254596.Spec : Prop :=
  ∀ n, P6623618066409254596.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P14290716008298277982

`(n+1)*(A068719(n+1)-(n+1))`
-/

namespace A068720.P14290716008298277982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A068719 (n + 1) - (n + 1 : ℤ))

end

end A068720.P14290716008298277982

namespace A068720

/-- `(n+1)*(A068719(n+1)-(n+1))` -/
def P14290716008298277982.Spec : Prop :=
  ∀ n, P14290716008298277982.a n = A068720 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14290716008298277982.correct : P14290716008298277982.Spec := by
  intro n
  simp only [A068720, Nat.add_sub_cancel, A068720.P14290716008298277982.a, A068720.P10763001539119825383.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068719, A068719.P3996091434166805245.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068720

/-! ## A068720.P4612648736780238981

`(n+1)*(n+1-A369052(n+1))`
-/

namespace A068720.P4612648736780238981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n + 1 : ℤ) - A369052 (n + 1))

end

end A068720.P4612648736780238981

namespace A068720

/-- `(n+1)*(n+1-A369052(n+1))` -/
def P4612648736780238981.Spec : Prop :=
  ∀ n, P4612648736780238981.a n = A068720 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4612648736780238981.correct : P4612648736780238981.Spec := by
  intro n
  simp only [A068720, Nat.add_sub_cancel, A068720.P4612648736780238981.a, A068720.P10763001539119825383.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A369052, A369052.P13766350415687932564.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068720

/-! ## A068720.P15031665526075134172

`A003415(n+1)*A103517(n)`
-/

namespace A068720.P15031665526075134172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A103517 n

end

end A068720.P15031665526075134172

namespace A068720

/-- `A003415(n+1)*A103517(n)` -/
def P15031665526075134172.Spec : Prop :=
  ∀ n, P15031665526075134172.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P7502792249564393720

`∑[A258057(n)]*A004277(n+1)`
-/

namespace A068720.P7502792249564393720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A004277 (n + 1)

end

end A068720.P7502792249564393720

namespace A068720

/-- `∑[A258057(n)]*A004277(n+1)` -/
def P7502792249564393720.Spec : Prop :=
  ∀ n, P7502792249564393720.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P16824850266261315410

`A003415(n+1)*A004277(n+1)`
-/

namespace A068720.P16824850266261315410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A004277 (n + 1)

end

end A068720.P16824850266261315410

namespace A068720

/-- `A003415(n+1)*A004277(n+1)` -/
def P16824850266261315410.Spec : Prop :=
  ∀ n, P16824850266261315410.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P4847934655409951470

`A003415(n+1)*A005843(n+1)`
-/

namespace A068720.P4847934655409951470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A005843 (n + 1)

end

end A068720.P4847934655409951470

namespace A068720

/-- `A003415(n+1)*A005843(n+1)` -/
def P4847934655409951470.Spec : Prop :=
  ∀ n, P4847934655409951470.a n = A068720 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4847934655409951470.correct : P4847934655409951470.Spec := by
  intro n
  simp only [A068720, Nat.add_sub_cancel, A068720.P4847934655409951470.a, A068720.P10763001539119825383.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A005843, A005843.P3167286115683555970.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068720

/-! ## A068720.P8619306171749741155

`A003415(n+1)*A317440(n+1)`
-/

namespace A068720.P8619306171749741155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A317440 (n + 1)

end

end A068720.P8619306171749741155

namespace A068720

/-- `A003415(n+1)*A317440(n+1)` -/
def P8619306171749741155.Spec : Prop :=
  ∀ n, P8619306171749741155.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P3346388971018191322

`2*A085731(n+1)*A086130(n+1)`
-/

namespace A068720.P3346388971018191322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A085731 (n + 1) * A086130 (n + 1))

end

end A068720.P3346388971018191322

namespace A068720

/-- `2*A085731(n+1)*A086130(n+1)` -/
def P3346388971018191322.Spec : Prop :=
  ∀ n, P3346388971018191322.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P15855505089343209310

`2*A102631(n+1)*A342001(n+1)`
-/

namespace A068720.P15855505089343209310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A102631 (n + 1) * A342001 (n + 1))

end

end A068720.P15855505089343209310

namespace A068720

/-- `2*A102631(n+1)*A342001(n+1)` -/
def P15855505089343209310.Spec : Prop :=
  ∀ n, P15855505089343209310.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P15867109095816442863

`A103517(n)*A319703(2*(n+1))`
-/

namespace A068720.P15867109095816442863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n * A319703 (2 * (n + 1))

end

end A068720.P15867109095816442863

namespace A068720

/-- `A103517(n)*A319703(2*(n+1))` -/
def P15867109095816442863.Spec : Prop :=
  ∀ n, P15867109095816442863.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P16378565694214767780

`A004277(n+1)*A319703(2*(n+1))`
-/

namespace A068720.P16378565694214767780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) * A319703 (2 * (n + 1))

end

end A068720.P16378565694214767780

namespace A068720

/-- `A004277(n+1)*A319703(2*(n+1))` -/
def P16378565694214767780.Spec : Prop :=
  ∀ n, P16378565694214767780.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P6752606802426806905

`(A168036(2*(n+1))+n+1)*(n+1)`
-/

namespace A068720.P6752606802426806905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168036 (2 * (n + 1)) + (n : ℤ) + 1) * (n + 1 : ℤ)

end

end A068720.P6752606802426806905

namespace A068720

/-- `(A168036(2*(n+1))+n+1)*(n+1)` -/
def P6752606802426806905.Spec : Prop :=
  ∀ n, P6752606802426806905.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P16963220389398581865

`A258565(A361936(n+1))`
-/

namespace A068720.P16963220389398581865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258565 (A361936 (n + 1)).toNat

end

end A068720.P16963220389398581865

namespace A068720

/-- `A258565(A361936(n+1))` -/
def P16963220389398581865.Spec : Prop :=
  ∀ n, P16963220389398581865.a n = A068720 (n + 1)

end A068720

/-! ## A068720.P4990409608194629046

`A351572((n+1)²)`
-/

namespace A068720.P4990409608194629046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351572 ((n + 1) ^ 2)

end

end A068720.P4990409608194629046

namespace A068720

/-- `A351572((n+1)²)` -/
def P4990409608194629046.Spec : Prop :=
  ∀ n, P4990409608194629046.a n = A068720 (n + 1)

end A068720

/-!
# A068721: Arithmetic derivative of cubes: a(n) = 3*n^2*A003415(n).

The programs for A068721, the canonical program `A068721.P7722963444883938624` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068721 has offset 1).

The definition of A068721 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(n+1)²*A003415(n+1)` (program `A068721.P7722963444883938624`, by `A068721.P7722963444883938624.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A068721.P7722963444883938624

`3*(n+1)²*A003415(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A068721

/-- `3*(n+1)²*A003415(n+1)` -/
def P7722963444883938624.Spec : Prop :=
  ∀ n, P7722963444883938624.a n = A068721 (n + 1)

theorem P7722963444883938624.correct : P7722963444883938624.Spec := by
  intro n
  simp only [A068721, Nat.add_sub_cancel]

end A068721

/-! ## A068721.P4355633655986411943

`A003415(A000578(n+1))`
-/

namespace A068721.P4355633655986411943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A000578 (n + 1)).toNat

end

end A068721.P4355633655986411943

namespace A068721

/-- `A003415(A000578(n+1))` -/
def P4355633655986411943.Spec : Prop :=
  ∀ n, P4355633655986411943.a n = A068721 (n + 1)

end A068721

/-! ## A068721.P13636745395023388170

`3*(n+1)*A190116(n+1)`
-/

namespace A068721.P13636745395023388170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) * A190116 (n + 1))

end

end A068721.P13636745395023388170

namespace A068721

/-- `3*(n+1)*A190116(n+1)` -/
def P13636745395023388170.Spec : Prop :=
  ∀ n, P13636745395023388170.a n = A068721 (n + 1)

end A068721

/-! ## A068721.P2008405671503540162

`A003415(n+1)*A033428(n+1)`
-/

namespace A068721.P2008405671503540162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A033428 (n + 1)

end

end A068721.P2008405671503540162

namespace A068721

/-- `A003415(n+1)*A033428(n+1)` -/
def P2008405671503540162.Spec : Prop :=
  ∀ n, P2008405671503540162.a n = A068721 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2008405671503540162.correct : P2008405671503540162.Spec := by
  intro n
  simp only [A068721, Nat.add_sub_cancel, A068721.P2008405671503540162.a, A068721.P7722963444883938624.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A033428, A033428.P10473664201403486648.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068721

/-! ## A068721.P8266794705738440063

`A003415(n+1)/2*A033581(n+1)`
-/

namespace A068721.P8266794705738440063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 (n + 1) : ℚ) / 2 * (A033581 (n + 1) : ℚ)

end

end A068721.P8266794705738440063

namespace A068721

/-- `A003415(n+1)/2*A033581(n+1)` -/
def P8266794705738440063.Spec : Prop :=
  ∀ n, P8266794705738440063.a n = (A068721 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8266794705738440063.correct : P8266794705738440063.Spec := by
  intro n
  simp only [A068721, Nat.add_sub_cancel, A068721.P8266794705738440063.a, A068721.P7722963444883938624.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A033581, A033581.P13583599227635646969.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068721

/-! ## A068721.P9692539035131969642

`(n+1)*A003415(n+1)*A008486(n+1)`
-/

namespace A068721.P9692539035131969642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A003415 (n + 1) * A008486 (n + 1))

end

end A068721.P9692539035131969642

namespace A068721

/-- `(n+1)*A003415(n+1)*A008486(n+1)` -/
def P9692539035131969642.Spec : Prop :=
  ∀ n, P9692539035131969642.a n = A068721 (n + 1)

end A068721

/-! ## A068721.P163029393265613106

`A003415(n+1)*A229154(3*(n+1))`
-/

namespace A068721.P163029393265613106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (n + 1) * A229154 (3 * (n + 1))

end

end A068721.P163029393265613106

namespace A068721

/-- `A003415(n+1)*A229154(3*(n+1))` -/
def P163029393265613106.Spec : Prop :=
  ∀ n, P163029393265613106.a n = A068721 (n + 1)

end A068721

/-! ## A068721.P2842576451763429482

`3*(n+1)*A348497((n+1)²)`
-/

namespace A068721.P2842576451763429482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) * A348497 ((n + 1) ^ 2)

end

end A068721.P2842576451763429482

namespace A068721

/-- `3*(n+1)*A348497((n+1)²)` -/
def P2842576451763429482.Spec : Prop :=
  ∀ n, P2842576451763429482.a n = A068721 (n + 1)

end A068721

/-!
# A068722: Number of solenoidal flows (flow in = flow out) in a 3 X 3 square array with integer velocities -n .. n.

The programs for A068722, the canonical program `A068722.P15004994183655715878` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068722 has offset 0).

The definition of A068722 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068722.P8039430214381113507

`ogf((1+30x+82x^2+30x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A068722.P8039430214381113507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 30, 82, 30, 1] [1, -5, 10, -10, 5, -1] n

end

end A068722.P8039430214381113507

namespace A068722

/-- `ogf((1+30x+82x^2+30x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8039430214381113507.Spec : Prop :=
  ∀ n, P8039430214381113507.a n = A068722 n

/-- Found by the tactic `generating_function`. -/
theorem P8039430214381113507.correct : P8039430214381113507.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A068722, Nat.add_sub_cancel, A068722.P8039430214381113507.a, A068722.P15004994183655715878.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A068722

/-! ## A068722.P15004994183655715878

`(1+2*n+2*n²)*(1+3*n+3*n²)`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068722

/-- `(1+2*n+2*n²)*(1+3*n+3*n²)` -/
def P15004994183655715878.Spec : Prop :=
  ∀ n, (P15004994183655715878.a n : ℤ) = A068722 n

theorem P15004994183655715878.correct : P15004994183655715878.Spec := by
  intro n
  simp only [A068722]

end A068722

/-! ## A068722.P904156515399812596

`C(Δ[2*n^3]+1, 2)/3`
-/

namespace A068722.P904156515399812596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat 2 : ℚ) / 3

end

end A068722.P904156515399812596

namespace A068722

/-- `C(Δ[2*n^3]+1, 2)/3` -/
def P904156515399812596.Spec : Prop :=
  ∀ n, P904156515399812596.a n = (A068722 n : ℚ)

end A068722

/-! ## A068722.P4109111947434258959

`lcm((n+1)²+n², Δ[n^3])`
-/

namespace A068722.P4109111947434258959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 1) ^ 2 + n ^ 2 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A068722.P4109111947434258959

namespace A068722

/-- `lcm((n+1)²+n², Δ[n^3])` -/
def P4109111947434258959.Spec : Prop :=
  ∀ n, (P4109111947434258959.a n : ℤ) = A068722 n

end A068722

/-! ## A068722.P16061863596032404822

`3*C(n*6*(n+1)+3, 2)/9`
-/

namespace A068722.P16061863596032404822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * Nat.choose (n * (6 * (n + 1)) + 3) 2 : ℚ) / 9

end

end A068722.P16061863596032404822

namespace A068722

/-- `3*C(n*6*(n+1)+3, 2)/9` -/
def P16061863596032404822.Spec : Prop :=
  ∀ n, P16061863596032404822.a n = (A068722 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16061863596032404822.correct : P16061863596032404822.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P16061863596032404822.a, A068722.P15004994183655715878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P5492881012122057009

`A005891(n)²-C(n+1, 2)²`
-/

namespace A068722.P5492881012122057009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n ^ 2 - (Nat.choose (n + 1) 2 ^ 2 : ℤ)

end

end A068722.P5492881012122057009

namespace A068722

/-- `A005891(n)²-C(n+1, 2)²` -/
def P5492881012122057009.Spec : Prop :=
  ∀ n, P5492881012122057009.a n = A068722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5492881012122057009.correct : P5492881012122057009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A068722] [A068722.P5492881012122057009.a, A068722.P15004994183655715878.a] [A005891, A005891.P7384459603047225477.a]

end A068722

/-! ## A068722.P5520426383867993223

`A008516(n)-A384566(n)`
-/

namespace A068722.P5520426383867993223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008516 n - A384566 n

end

end A068722.P5520426383867993223

namespace A068722

/-- `A008516(n)-A384566(n)` -/
def P5520426383867993223.Spec : Prop :=
  ∀ n, P5520426383867993223.a n = A068722 n

/-- Found by the tactic `unfold_references`. -/
theorem P5520426383867993223.correct : P5520426383867993223.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P5520426383867993223.a, A068722.P15004994183655715878.a, A008516, A008516.P6330670612051404828.a, A384566, A384566.P10693336845248242478.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P12970675430488596515

`A035287(n+1)+A022521(n)`
-/

namespace A068722.P12970675430488596515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035287 (n + 1) + A022521 n

end

end A068722.P12970675430488596515

namespace A068722

/-- `A035287(n+1)+A022521(n)` -/
def P12970675430488596515.Spec : Prop :=
  ∀ n, P12970675430488596515.a n = A068722 n

/-- Found by the tactic `unfold_references`. -/
theorem P12970675430488596515.correct : P12970675430488596515.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P12970675430488596515.a, A068722.P15004994183655715878.a, A022521, A022521.P13355079520677844041.a, A035287, A035287.P16843695516421463004.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P4532311518720767699

`2*A243201(n)-A003215(n)`
-/

namespace A068722.P4532311518720767699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A243201 n - A003215 n

end

end A068722.P4532311518720767699

namespace A068722

/-- `2*A243201(n)-A003215(n)` -/
def P4532311518720767699.Spec : Prop :=
  ∀ n, P4532311518720767699.a n = A068722 n

/-- Found by the tactic `unfold_references`. -/
theorem P4532311518720767699.correct : P4532311518720767699.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P4532311518720767699.a, A068722.P15004994183655715878.a, A003215, A003215.P5851317289441473820.a, A243201, A243201.P1770549597896343998.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P16133375856909257495

`(A272850(n)+A001844(n)²)/2`
-/

namespace A068722.P16133375856909257495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272850 n + A001844 n ^ 2 : ℚ) / 2

end

end A068722.P16133375856909257495

namespace A068722

/-- `(A272850(n)+A001844(n)²)/2` -/
def P16133375856909257495.Spec : Prop :=
  ∀ n, P16133375856909257495.a n = (A068722 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16133375856909257495.correct : P16133375856909257495.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P16133375856909257495.a, A068722.P15004994183655715878.a, A001844, A001844.P5037395199076350534.a, A272850, A272850.P3692482739853026065.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P10207359593815099999

`∑[A022144(n)+n*A010014(n)]`
-/

namespace A068722.P10207359593815099999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 n + (n : ℤ) * A010014 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068722.P10207359593815099999

namespace A068722

/-- `∑[A022144(n)+n*A010014(n)]` -/
def P10207359593815099999.Spec : Prop :=
  ∀ n, P10207359593815099999.a n = A068722 n

end A068722

/-! ## A068722.P6554903878557709682

`A212674(Δ[n²])`
-/

namespace A068722.P6554903878557709682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212674 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A068722.P6554903878557709682

namespace A068722

/-- `A212674(Δ[n²])` -/
def P6554903878557709682.Spec : Prop :=
  ∀ n, P6554903878557709682.a n = A068722 n

end A068722

/-! ## A068722.P13664259533017866890

`A014632(∑[2*n])`
-/

namespace A068722.P13664259533017866890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014632 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A068722.P13664259533017866890

namespace A068722

/-- `A014632(∑[2*n])` -/
def P13664259533017866890.Spec : Prop :=
  ∀ n, P13664259533017866890.a n = A068722 n

end A068722

/-! ## A068722.P2986929803093599639

`A033570(∑[2*n])`
-/

namespace A068722.P2986929803093599639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033570 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A068722.P2986929803093599639

namespace A068722

/-- `A033570(∑[2*n])` -/
def P2986929803093599639.Spec : Prop :=
  ∀ n, P2986929803093599639.a n = A068722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2986929803093599639.correct : P2986929803093599639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A068722] [A068722.P2986929803093599639.f1, A068722.P2986929803093599639.a, A068722.P15004994183655715878.a] [A033570, A033570.P8308357737011808276.a]

end A068722

/-! ## A068722.P7334354473569303473

`sqrt(A014769(∑[2*n]))`
-/

namespace A068722.P7334354473569303473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A014769 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ)

end

end A068722.P7334354473569303473

namespace A068722

/-- `sqrt(A014769(∑[2*n]))` -/
def P7334354473569303473.Spec : Prop :=
  ∀ n, P7334354473569303473.a n = (A068722 n : ℝ)

end A068722

/-! ## A068722.P15639225315232772767

`A211014(n²+n)+1`
-/

namespace A068722.P15639225315232772767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211014 (n ^ 2 + n) + 1

end

end A068722.P15639225315232772767

namespace A068722

/-- `A211014(n²+n)+1` -/
def P15639225315232772767.Spec : Prop :=
  ∀ n, P15639225315232772767.a n = A068722 n

/-- Found by the tactic `unfold_references`. -/
theorem P15639225315232772767.correct : P15639225315232772767.Spec := by
  intro n
  simp only [A068722, Nat.add_sub_cancel, A068722.P15639225315232772767.a, A068722.P15004994183655715878.a, A211014, A211014.P12672984575473909047.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068722

/-! ## A068722.P3144405248436689011

`∩[A014632(n), A212674(n)]`
-/

namespace A068722.P3144405248436689011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014632 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068722.P3144405248436689011

namespace A068722

/-- `∩[A014632(n), A212674(n)]` -/
def P3144405248436689011.Spec : Prop :=
  ∀ n, (P3144405248436689011.a n : ℤ) = A068722 n

end A068722

/-! ## A068722.P6424349565511931083

`∩[A033570(n), A212674(n)]`
-/

namespace A068722.P6424349565511931083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033570 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068722.P6424349565511931083

namespace A068722

/-- `∩[A033570(n), A212674(n)]` -/
def P6424349565511931083.Spec : Prop :=
  ∀ n, (P6424349565511931083.a n : ℤ) = A068722 n

end A068722

/-!
# A068739: Width of the bit-masks A068221 & A068222 (number of digits in A068223 & A068224).

The programs for A068739, there is no canonical definition to state claims against.
-/

/-! ## A068739.P14970554491837889058

`2*a(n-1)+A068059(n)-1` with `a(0)=1`
-/

namespace A068739.P14970554491837889058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + A068059 n - 1

end

end A068739.P14970554491837889058

/-! ## A068739.P14061776414355518930

`A066425(n)+a(n-1)` with `a(0)=1`
-/

namespace A068739.P14061776414355518930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A066425 n + a (n - 1)

end

end A068739.P14061776414355518930

/-! ## A068739.P4690098749740390147

`∑[A066425(round(sqrt(n²+1)))]`
-/

namespace A068739.P4690098749740390147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066425 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068739.P4690098749740390147

/-! ## A068739.P3550663567177988017

`A068055(A028310(n))-(floor(acot(n))-1)`
-/

namespace A068739.P3550663567177988017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068055 (A028310 n).toNat - (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

end

end A068739.P3550663567177988017

/-! ## A068739.P4306875076789140695

`A066425(n+1)+1-A068059(n+1)`
-/

namespace A068739.P4306875076789140695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066425 (n + 1) + (1 - A068059 (n + 1))

end

end A068739.P4306875076789140695

/-! ## A068739.P7574287530712161007

`A068055(n+1)+1-A066425(n+1)`
-/

namespace A068739.P7574287530712161007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068055 (n + 1) + (1 - A066425 (n + 1))

end

end A068739.P7574287530712161007

/-! ## A068739.P10043859188533320741

`A068054(n+1)-∑[A068058(n+1)]`
-/

namespace A068739.P10043859188533320741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068058 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068054 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068739.P10043859188533320741

/-!
# A068743: Digitized partition numbers: numbers with (weakly) decreasing digits ordered by sum of their digits then by the numbers themselves.

The programs for A068743, there is no canonical definition to state claims against.
-/

/-! ## A068743.P12130393347583960223

`A320390(A060140(n+1))`
-/

namespace A068743.P12130393347583960223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320390 (A060140 (n + 1)).toNat

end

end A068743.P12130393347583960223

/-! ## A068743.P130620751245757173

`A261300(A259384(n+1))`
-/

namespace A068743.P130620751245757173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261300 (A259384 (n + 1)).toNat

end

end A068743.P130620751245757173

/-! ## A068743.P9606333570252585794

`A258055(A342949(n+1))`
-/

namespace A068743.P9606333570252585794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258055 (A342949 (n + 1)).toNat

end

end A068743.P9606333570252585794

/-!
# A068748: Number of potential flows in n X n array with integer velocities in -1..1, i.e., number of n X n arrays with adjacent elements differing by no more than 1, counting arrays differing by a constant only once.

The programs for A068748, there is no canonical definition to state claims against.
-/

/-! ## A068748.P18288020228442026423

`A222169(4*∑[n]+1)`
-/

namespace A068748.P18288020228442026423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222169 (4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1)

end

end A068748.P18288020228442026423

/-!
# A068762: Alternating sum sigma(1)-sigma(2)+sigma(3)-sigma(4)+...+((-1)^(n+1))*sigma(n).

The programs for A068762, the canonical program `A068762.P14677421004861061045` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068762 has offset 1).

The definition of A068762 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068762.P14677421004861061045

`∑[∑{d}[n+1, #]*(-1)^n]`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068762

/-- `∑[∑{d}[n+1, #]*(-1)^n]` -/
def P14677421004861061045.Spec : Prop :=
  ∀ n, P14677421004861061045.a n = A068762 (n + 1)

theorem P14677421004861061045.correct : P14677421004861061045.Spec := by
  intro n
  simp only [A068762, Nat.add_sub_cancel]

end A068762

/-! ## A068762.P3977827574991753625

`∑[∑{d}[n+1, #]/(-1)^n]`
-/

namespace A068762.P3977827574991753625
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P3977827574991753625

namespace A068762

/-- `∑[∑{d}[n+1, #]/(-1)^n]` -/
def P3977827574991753625.Spec : Prop :=
  ∀ n, P3977827574991753625.a n = (A068762 (n + 1) : ℚ)

end A068762

/-! ## A068762.P5718494213127856344

`a(n-1)+∑{d}[n+1, #]*(-1)^n` with `a(0)=1`
-/

namespace A068762.P5718494213127856344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) * (-1) ^ n

end

end A068762.P5718494213127856344

namespace A068762

/-- `a(n-1)+∑{d}[n+1, #]*(-1)^n` -/
def P5718494213127856344.Spec : Prop :=
  ∀ n, P5718494213127856344.a n = A068762 (n + 1)

end A068762

/-! ## A068762.P16645649480438372793

`∑[A143348(1+n)]`
-/

namespace A068762.P16645649480438372793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143348 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P16645649480438372793

namespace A068762

/-- `∑[A143348(1+n)]` -/
def P16645649480438372793.Spec : Prop :=
  ∀ n, P16645649480438372793.a n = A068762 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16645649480438372793.correct : P16645649480438372793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A068762] [A068762.P16645649480438372793.f1, A068762.P16645649480438372793.a, A068762.P14677421004861061045.f2, A068762.P14677421004861061045.f1, A068762.P14677421004861061045.a] [A143348, A143348.P13008974749894640332.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A068762

/-! ## A068762.P15899273641879154423

`∑[∑{d}[1+n, A033999(n)*#]]`
-/

namespace A068762.P15899273641879154423
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A033999 n * (d : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P15899273641879154423

namespace A068762

/-- `∑[∑{d}[1+n, A033999(n)*#]]` -/
def P15899273641879154423.Spec : Prop :=
  ∀ n, P15899273641879154423.a n = A068762 (n + 1)

end A068762

/-! ## A068762.P13707882386269185890

`∑[A000203(n+1)*(-1)^n]`
-/

namespace A068762.P13707882386269185890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P13707882386269185890

namespace A068762

/-- `∑[A000203(n+1)*(-1)^n]` -/
def P13707882386269185890.Spec : Prop :=
  ∀ n, P13707882386269185890.a n = A068762 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13707882386269185890.correct : P13707882386269185890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A068762] [A068762.P13707882386269185890.f1, A068762.P13707882386269185890.a, A068762.P14677421004861061045.f2, A068762.P14677421004861061045.f1, A068762.P14677421004861061045.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A068762

/-! ## A068762.P11220330832661778556

`∑[(A155085(n+1)-(n+1))*(-1)^n]`
-/

namespace A068762.P11220330832661778556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155085 (n + 1) - (n + 1 : ℤ)) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P11220330832661778556

namespace A068762

/-- `∑[(A155085(n+1)-(n+1))*(-1)^n]` -/
def P11220330832661778556.Spec : Prop :=
  ∀ n, P11220330832661778556.a n = A068762 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11220330832661778556.correct : P11220330832661778556.Spec := by
  intro n
  simp only [A068762, Nat.add_sub_cancel, A068762.P11220330832661778556.f1, A068762.P11220330832661778556.a, A068762.P14677421004861061045.f2, A068762.P14677421004861061045.f1, A068762.P14677421004861061045.a, A155085, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A068762

/-! ## A068762.P2957791532117672490

`∑[A064987(n+1)/(n+1)*(-1)^n]`
-/

namespace A068762.P2957791532117672490
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (n + 1) : ℚ) / (n + 1 : ℚ) * ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P2957791532117672490

namespace A068762

/-- `∑[A064987(n+1)/(n+1)*(-1)^n]` -/
def P2957791532117672490.Spec : Prop :=
  ∀ n, P2957791532117672490.a n = (A068762 (n + 1) : ℚ)

end A068762

/-! ## A068762.P2829435968340453068

`∑[A038712(n+1)*A115607(n+1)]`
-/

namespace A068762.P2829435968340453068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038712 (n + 1) * A115607 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P2829435968340453068

namespace A068762

/-- `∑[A038712(n+1)*A115607(n+1)]` -/
def P2829435968340453068.Spec : Prop :=
  ∀ n, P2829435968340453068.a n = A068762 (n + 1)

end A068762

/-! ## A068762.P7661269192748075674

`∑[A162419(n+1)/A002129(n+1)]`
-/

namespace A068762.P7661269192748075674
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162419 (n + 1) : ℚ) / (A002129 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P7661269192748075674

namespace A068762

/-- `∑[A162419(n+1)/A002129(n+1)]` -/
def P7661269192748075674.Spec : Prop :=
  ∀ n, P7661269192748075674.a n = (A068762 (n + 1) : ℚ)

end A068762

/-! ## A068762.P12884975598327038201

`∑[A033999(n)*A245092(2*n+1)]`
-/

namespace A068762.P12884975598327038201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A245092 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P12884975598327038201

namespace A068762

/-- `∑[A033999(n)*A245092(2*n+1)]` -/
def P12884975598327038201.Spec : Prop :=
  ∀ n, P12884975598327038201.a n = A068762 (n + 1)

end A068762

/-! ## A068762.P6360124269876173848

`∑[(A155085(n+1)-(n+1))/A033999(n)]`
-/

namespace A068762.P6360124269876173848
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155085 (n + 1) - (n + 1 : ℤ) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P6360124269876173848

namespace A068762

/-- `∑[(A155085(n+1)-(n+1))/A033999(n)]` -/
def P6360124269876173848.Spec : Prop :=
  ∀ n, P6360124269876173848.a n = (A068762 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6360124269876173848.correct : P6360124269876173848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A068762] [A068762.P6360124269876173848.f1, A068762.P6360124269876173848.a, A068762.P14677421004861061045.f2, A068762.P14677421004861061045.f1, A068762.P14677421004861061045.a] [A033999, A033999.P17703899380244199787.a, A155085, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A068762

/-! ## A068762.P15095624706065290856

`(A083238(n+1)+A033999(n))*A033999(n)`
-/

namespace A068762.P15095624706065290856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A083238 (n + 1) + A033999 n) * A033999 n

end

end A068762.P15095624706065290856

namespace A068762

/-- `(A083238(n+1)+A033999(n))*A033999(n)` -/
def P15095624706065290856.Spec : Prop :=
  ∀ n, P15095624706065290856.a n = A068762 (n + 1)

end A068762

/-! ## A068762.P15752871411103294538

`(A033999(n+1)-A083238(n+1))/A033999(n+1)`
-/

namespace A068762.P15752871411103294538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033999 (n + 1) - A083238 (n + 1) : ℚ) / (A033999 (n + 1) : ℚ)

end

end A068762.P15752871411103294538

namespace A068762

/-- `(A033999(n+1)-A083238(n+1))/A033999(n+1)` -/
def P15752871411103294538.Spec : Prop :=
  ∀ n, P15752871411103294538.a n = (A068762 (n + 1) : ℚ)

end A068762

/-! ## A068762.P1349621146047544603

`∑[A225528(n+1)/A075193(n)]`
-/

namespace A068762.P1349621146047544603
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225528 (n + 1) : ℚ) / (A075193 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P1349621146047544603

namespace A068762

/-- `∑[A225528(n+1)/A075193(n)]` -/
def P1349621146047544603.Spec : Prop :=
  ∀ n, P1349621146047544603.a n = (A068762 (n + 1) : ℚ)

end A068762

/-! ## A068762.P650611813848116390

`∑[A033999(n)*A245093(∑[n+1])]`
-/

namespace A068762.P650611813848116390
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A245093 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068762.P650611813848116390

namespace A068762

/-- `∑[A033999(n)*A245093(∑[n+1])]` -/
def P650611813848116390.Spec : Prop :=
  ∀ n, P650611813848116390.a n = A068762 (n + 1)

end A068762

/-!
# A068763: Irregular triangle of the Fibonacci polynomials of A011973 multiplied diagonally by the Catalan numbers.

The programs for A068763, there is no canonical definition to state claims against.
-/

/-! ## A068763.P8248146460318089356

`A144757(A003597(n+2))`
-/

namespace A068763.P8248146460318089356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144757 (A003597 (n + 2)).toNat

end

end A068763.P8248146460318089356

/-!
# A068764: Generalized Catalan numbers 2*x*A(x)^2 -A(x) +1 -x =0.

The programs for A068764, the canonical program `A068764.P17931963563047485618` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068764 has offset 0).

The definition of A068764 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068764.P17931963563047485618

`(-1)^n*∑{#}[n, (-2)^#*C(n, #)*C(2*#+1, n)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068764

/-- `(-1)^n*∑{#}[n, (-2)^#*C(n, #)*C(2*#+1, n)/(2*#+1)]` -/
def P17931963563047485618.Spec : Prop :=
  ∀ n, P17931963563047485618.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P15303387292450980585

`ceil(A166229(n)/2)`
-/

namespace A068764.P15303387292450980585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A166229 n : ℚ) / 2⌉

end

end A068764.P15303387292450980585

namespace A068764

/-- `ceil(A166229(n)/2)` -/
def P15303387292450980585.Spec : Prop :=
  ∀ n, P15303387292450980585.a n = A068764 n

end A068764

/-! ## A068764.P4521706776302184605

`A166229(A028310(n))/2`
-/

namespace A068764.P4521706776302184605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 (A028310 n).toNat : ℚ) / 2

end

end A068764.P4521706776302184605

namespace A068764

/-- `A166229(A028310(n))/2` -/
def P4521706776302184605.Spec : Prop :=
  ∀ n, P4521706776302184605.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P16245235902378057833

`A166229(n)/A040000(n)`
-/

namespace A068764.P16245235902378057833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A040000 n : ℚ)

end

end A068764.P16245235902378057833

namespace A068764

/-- `A166229(n)/A040000(n)` -/
def P16245235902378057833.Spec : Prop :=
  ∀ n, P16245235902378057833.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P4504281493405738261

`A166229(n)/A036453(n+1)`
-/

namespace A068764.P4504281493405738261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A068764.P4504281493405738261

namespace A068764

/-- `A166229(n)/A036453(n+1)` -/
def P4504281493405738261.Spec : Prop :=
  ∀ n, P4504281493405738261.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P1101130911254937033

`A166229(n+A000007(n))/2`
-/

namespace A068764.P1101130911254937033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 ((n : ℤ) + A000007 n).toNat : ℚ) / 2

end

end A068764.P1101130911254937033

namespace A068764

/-- `A166229(n+A000007(n))/2` -/
def P1101130911254937033.Spec : Prop :=
  ∀ n, P1101130911254937033.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P5391618919522112156

`A166229(n)/gcd(2, A151282(n))`
-/

namespace A068764.P5391618919522112156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (Int.gcd 2 (A151282 n) : ℚ)

end

end A068764.P5391618919522112156

namespace A068764

/-- `A166229(n)/gcd(2, A151282(n))` -/
def P5391618919522112156.Spec : Prop :=
  ∀ n, P5391618919522112156.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P11431557551719382242

`A166229(n)/A000034(A004273(n))`
-/

namespace A068764.P11431557551719382242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A000034 (A004273 n).toNat : ℚ)

end

end A068764.P11431557551719382242

namespace A068764

/-- `A166229(n)/A000034(A004273(n))` -/
def P11431557551719382242.Spec : Prop :=
  ∀ n, P11431557551719382242.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P10641457078710718392

`A166229(n)/A000005(A027746(n+1))`
-/

namespace A068764.P10641457078710718392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A000005 (A027746 (n + 1)).toNat : ℚ)

end

end A068764.P10641457078710718392

namespace A068764

/-- `A166229(n)/A000005(A027746(n+1))` -/
def P10641457078710718392.Spec : Prop :=
  ∀ n, P10641457078710718392.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P14063533082036116142

`A166229(n)/A067824(A020639(n+1))`
-/

namespace A068764.P14063533082036116142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A067824 (A020639 (n + 1)).toNat : ℚ)

end

end A068764.P14063533082036116142

namespace A068764

/-- `A166229(n)/A067824(A020639(n+1))` -/
def P14063533082036116142.Spec : Prop :=
  ∀ n, P14063533082036116142.a n = (A068764 n : ℚ)

end A068764

/-! ## A068764.P9517048093512205315

`A166229(n)/A020639(A124859(n+1))`
-/

namespace A068764.P9517048093512205315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166229 n : ℚ) / (A020639 (A124859 (n + 1)).toNat : ℚ)

end

end A068764.P9517048093512205315

namespace A068764

/-- `A166229(n)/A020639(A124859(n+1))` -/
def P9517048093512205315.Spec : Prop :=
  ∀ n, P9517048093512205315.a n = (A068764 n : ℚ)

end A068764

/-!
# A068765: Generalized Catalan numbers 3*x*A(x)^2 -A(x) +1 -2*x = 0.

The programs for A068765, there is no canonical definition to state claims against.
-/

/-! ## A068765.P12840514019213431671

`or(A000108(n), A060143(A343352(n)))`
-/

namespace A068765.P12840514019213431671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000108 n) (A060143 (A343352 n).toNat)

end

end A068765.P12840514019213431671

/-!
# A068766: Generalized Catalan numbers 4*x*A(x)^2 -A(x)+1-3*x=0.

The programs for A068766, there is no canonical definition to state claims against.
-/

/-! ## A068766.P11145955773146930207

`2^(n-1)*A025228(n+1)`
-/

namespace A068766.P11145955773146930207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A025228 (n + 1) : ℚ)

end

end A068766.P11145955773146930207

/-! ## A068766.P3543840878523421742

`ceil(2^(n-1))*A052179(C(n, 2))`
-/

namespace A068766.P3543840878523421742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * A052179 (Nat.choose n 2)

end

end A068766.P3543840878523421742

/-! ## A068766.P5053377166429753762

`A025228(n+1)/2*A000079(n)`
-/

namespace A068766.P5053377166429753762
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025228 (n + 1) : ℚ) / 2 * (A000079 n : ℚ)

end

end A068766.P5053377166429753762

/-! ## A068766.P15716031052961064962

`ceil(2^(n-1))*A052179(A161680(n))`
-/

namespace A068766.P15716031052961064962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ * A052179 (A161680 n).toNat

end

end A068766.P15716031052961064962

/-! ## A068766.P436895502542685686

`A025228(n+1)/2*Δ[A000051(n)]`
-/

namespace A068766.P436895502542685686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025228 (n + 1) : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A068766.P436895502542685686

/-! ## A068766.P13751467572491799117

`A025228(n+1)/2*Δ[A000918(n)]`
-/

namespace A068766.P13751467572491799117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000918 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025228 (n + 1) : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A068766.P13751467572491799117

/-!
# A068767: Generalized Catalan numbers 5*x*A(x)^2 -A(x) +1 -4*x=0.

The programs for A068767, there is no canonical definition to state claims against.
-/

/-! ## A068767.P12375797937053628851

`A008706(A213233(n)-A213230(n))`
-/

namespace A068767.P12375797937053628851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A213233 n - A213230 n).toNat

end

end A068767.P12375797937053628851

/-!
# A068768: Generalized Catalan numbers 6*x*A(x)^2 -A(x) +1 -5*x =0.

The programs for A068768, there is no canonical definition to state claims against.
-/

/-! ## A068768.P10867224512235199056

`A311306(3*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A068768.P10867224512235199056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A311306 (3 * a (n - 1)).toNat

end

end A068768.P10867224512235199056

/-!
# A068769: Generalized Catalan numbers 7*x*A(x)^2 -A(x) +1 -6*x=0.

The programs for A068769, the canonical program `A068769.P13697490315823952222` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068769 has offset 0).

The definition of A068769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068769.P13697490315823952222

`(168*(2-n)*a(n-2)+14*(2*n-1)*a(n-1))/(n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068769

/-- `(168*(2-n)*a(n-2)+14*(2*n-1)*a(n-1))/(n+1)` -/
def P13697490315823952222.Spec : Prop :=
  ∀ n, P13697490315823952222.a n = (A068769 n : ℚ)

end A068769

/-!
# A068770: Generalized Catalan numbers 8*x*A(x)^2 -A(x) +1 -7*x=0.

The programs for A068770, there is no canonical definition to state claims against.
-/

/-! ## A068770.P1583748470835315680

`4*A310641(a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A068770.P1583748470835315680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  4 * A310641 (a (n - 1)).toNat

end

end A068770.P1583748470835315680

/-!
# A068771: Generalized Catalan numbers 9*x*A(x)^2 -A(x) +1 -8*x=0.

The programs for A068771, the canonical program `A068771.P542928568886761491` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068771 has offset 0).

The definition of A068771 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068771.P542928568886761491

`(288*(2-n)*a(n-2)+18*(2*n-1)*a(n-1))/(n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068771

/-- `(288*(2-n)*a(n-2)+18*(2*n-1)*a(n-1))/(n+1)` -/
def P542928568886761491.Spec : Prop :=
  ∀ n, P542928568886761491.a n = (A068771 n : ℚ)

end A068771

/-! ## A068771.P2874063503527771978

`A000244(n)/3*A025230(n+1)`
-/

namespace A068771.P2874063503527771978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 n : ℚ) / 3 * (A025230 (n + 1) : ℚ)

end

end A068771.P2874063503527771978

namespace A068771

/-- `A000244(n)/3*A025230(n+1)` -/
def P2874063503527771978.Spec : Prop :=
  ∀ n, P2874063503527771978.a n = (A068771 n : ℚ)

end A068771

/-!
# A068772: Generalized Catalan numbers 10*x*A(x)^2 -A(x) +1 -9*x =0.

The programs for A068772, the canonical program `A068772.P16257321693768012546` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068772 has offset 0).

The definition of A068772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068772.P16257321693768012546

`(360*(2-n)*a(n-2)+20*(2*n-1)*a(n-1))/(n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068772

/-- `(360*(2-n)*a(n-2)+20*(2*n-1)*a(n-1))/(n+1)` -/
def P16257321693768012546.Spec : Prop :=
  ∀ n, P16257321693768012546.a n = (A068772 n : ℚ)

end A068772

/-!
# A068773: Alternating sum phi(1) - phi(2) + phi(3) - phi(4) + ... + ((-1)^(n+1))*phi(n).

The programs for A068773, the canonical program `A068773.P160054697716686617` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068773 has offset 1).

The definition of A068773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068773.P160054697716686617

`3*A002088(n+1)-2*A049690(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A068773

/-- `3*A002088(n+1)-2*A049690(n+1)` -/
def P160054697716686617.Spec : Prop :=
  ∀ n, P160054697716686617.a n = A068773 (n + 1)

theorem P160054697716686617.correct : P160054697716686617.Spec := by
  intro n
  simp only [A068773, Nat.add_sub_cancel]

end A068773

/-! ## A068773.P1374040041790152977

`∑[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*(-1)^n]`
-/

namespace A068773.P1374040041790152977
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ) * ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P1374040041790152977

namespace A068773

/-- `∑[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*(-1)^n]` -/
def P1374040041790152977.Spec : Prop :=
  ∀ n, P1374040041790152977.a n = (A068773 (n + 1) : ℚ)

end A068773

/-! ## A068773.P6690078739631988714

`∑[(-1)^n*Δ[A002088(n)]]`
-/

namespace A068773.P6690078739631988714
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P6690078739631988714

namespace A068773

/-- `∑[(-1)^n*Δ[A002088(n)]]` -/
def P6690078739631988714.Spec : Prop :=
  ∀ n, P6690078739631988714.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P10049101998957218117

`∑[Δ[A005728(n)]*(-1)^n]`
-/

namespace A068773.P10049101998957218117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P10049101998957218117

namespace A068773

/-- `∑[Δ[A005728(n)]*(-1)^n]` -/
def P10049101998957218117.Spec : Prop :=
  ∀ n, P10049101998957218117.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P5935705232424431839

`∑[A000010(n+1)*(-1)^n]`
-/

namespace A068773.P5935705232424431839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P5935705232424431839

namespace A068773

/-- `∑[A000010(n+1)*(-1)^n]` -/
def P5935705232424431839.Spec : Prop :=
  ∀ n, P5935705232424431839.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P9147762241680859831

`abs(Δ[A000010(n)+a(n-2)])` with `a(0)=0, a(1)=1`
-/

namespace A068773.P9147762241680859831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A000010 n + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A068773.P9147762241680859831

namespace A068773

/-- `abs(Δ[A000010(n)+a(n-2)])` -/
def P9147762241680859831.Spec : Prop :=
  ∀ n, P9147762241680859831.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P16257337490126495246

`∑[(A039649(n+1)-1)*(-1)^n]`
-/

namespace A068773.P16257337490126495246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A039649 (n + 1) - 1) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P16257337490126495246

namespace A068773

/-- `∑[(A039649(n+1)-1)*(-1)^n]` -/
def P16257337490126495246.Spec : Prop :=
  ∀ n, P16257337490126495246.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P2607302450874384391

`∑[A000010(lcm(2, n+1))/(-1)^n]`
-/

namespace A068773.P2607302450874384391
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (Nat.lcm 2 (n + 1)) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P2607302450874384391

namespace A068773

/-- `∑[A000010(lcm(2, n+1))/(-1)^n]` -/
def P2607302450874384391.Spec : Prop :=
  ∀ n, P2607302450874384391.a n = (A068773 (n + 1) : ℚ)

end A068773

/-! ## A068773.P11151224600656920408

`∑[A000010(C(n+1, n))/(-1)^n]`
-/

namespace A068773.P11151224600656920408
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (Nat.choose (n + 1) n) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P11151224600656920408

namespace A068773

/-- `∑[A000010(C(n+1, n))/(-1)^n]` -/
def P11151224600656920408.Spec : Prop :=
  ∀ n, P11151224600656920408.a n = (A068773 (n + 1) : ℚ)

end A068773

/-! ## A068773.P14073012274711543545

`∑[A000010(-xor(n, -1))/(-1)^n]`
-/

namespace A068773.P14073012274711543545
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (-Int.xor (n : ℤ) (-1)).toNat : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P14073012274711543545

namespace A068773

/-- `∑[A000010(-xor(n, -1))/(-1)^n]` -/
def P14073012274711543545.Spec : Prop :=
  ∀ n, P14073012274711543545.a n = (A068773 (n + 1) : ℚ)

end A068773

/-! ## A068773.P111423062672584840

`∑[A000010(n-log2(1/2))/(-1)^n]`
-/

namespace A068773.P111423062672584840
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P111423062672584840

namespace A068773

/-- `∑[A000010(n-log2(1/2))/(-1)^n]` -/
def P111423062672584840.Spec : Prop :=
  ∀ n, P111423062672584840.a n = (A068773 (n + 1) : ℚ)

end A068773

/-! ## A068773.P16274810024566856324

`abs(Δ[A106481(n)])`
-/

namespace A068773.P16274810024566856324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106481 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A068773.P16274810024566856324

namespace A068773

/-- `abs(Δ[A106481(n)])` -/
def P16274810024566856324.Spec : Prop :=
  ∀ n, P16274810024566856324.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P17849431529552008243

`abs(Δ[A225373(n)])`
-/

namespace A068773.P17849431529552008243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A068773.P17849431529552008243

namespace A068773

/-- `abs(Δ[A225373(n)])` -/
def P17849431529552008243.Spec : Prop :=
  ∀ n, P17849431529552008243.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P12017110975540276193

`abs(A106481(n+1)-A106481(n))`
-/

namespace A068773.P12017110975540276193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A106481 (n + 1) - A106481 n|

end

end A068773.P12017110975540276193

namespace A068773

/-- `abs(A106481(n+1)-A106481(n))` -/
def P12017110975540276193.Spec : Prop :=
  ∀ n, P12017110975540276193.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P786149837623276148

`∑[(-1)^n*(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)]`
-/

namespace A068773.P786149837623276148
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((n : ℤ) - ∑ k ∈ Finset.range (f2 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P786149837623276148

namespace A068773

/-- `∑[(-1)^n*(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)]` -/
def P786149837623276148.Spec : Prop :=
  ∀ n, P786149837623276148.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P7936806881666163799

`∑{d}[A000010(n+1)-a(n-1), A000010(#)]` with `a(0)=1`
-/

namespace A068773.P7936806881666163799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A000010 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A068773.P7936806881666163799

namespace A068773

/-- `∑{d}[A000010(n+1)-a(n-1), A000010(#)]` -/
def P7936806881666163799.Spec : Prop :=
  ∀ n, P7936806881666163799.a n = A068773 (n + 1)

end A068773

/-! ## A068773.P15158996523292417170

`∑[A325596((n+1)²)/(n+1)]`
-/

namespace A068773.P15158996523292417170
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325596 ((n + 1) ^ 2) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068773.P15158996523292417170

namespace A068773

/-- `∑[A325596((n+1)²)/(n+1)]` -/
def P15158996523292417170.Spec : Prop :=
  ∀ n, P15158996523292417170.a n = (A068773 (n + 1) : ℚ)

end A068773

/-!
# A068774: Number of strings over Z_4 of length n with trace 0 and subtrace 2.

The programs for A068774, there is no canonical definition to state claims against.
-/

/-! ## A068774.P14293828189731805045

`A068789(n+1)-2^n`
-/

namespace A068774.P14293828189731805045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1) - (2 ^ n : ℤ)

end

end A068774.P14293828189731805045

/-! ## A068774.P10496485489652042418

`A068789(n+1)+1-A000051(n)`
-/

namespace A068774.P10496485489652042418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1) + 1 - A000051 n

end

end A068774.P10496485489652042418

/-! ## A068774.P14341075766987027261

`A068789(n+1)-1-A000225(n)`
-/

namespace A068774.P14341075766987027261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1) - 1 - A000225 n

end

end A068774.P14341075766987027261

/-! ## A068774.P14804030918902142878

`A068789(n+1)-3-A036563(n)`
-/

namespace A068774.P14804030918902142878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1) - 3 - A036563 n

end

end A068774.P14804030918902142878

/-!
# A068776: a(0) = 1; for n > 0, a(n) is the smallest triangular number which is a (proper) multiple of a(n-1).

The programs for A068776, there is no canonical definition to state claims against.
-/

/-! ## A068776.P14483084112342557006

`A068857(n+1)/8`
-/

namespace A068776.P14483084112342557006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068857 (n + 1) : ℚ) / 8

end

end A068776.P14483084112342557006

/-! ## A068776.P9343873320874193150

`A068084(A002024(a(n-1)))` with `a(0)=1`
-/

namespace A068776.P9343873320874193150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A068084 (A002024 (a (n - 1)).toNat).toNat

end

end A068776.P9343873320874193150

/-!
# A068777: S(n; 0,3) = S(n; 2,1) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068777, the canonical program `A068777.P10762582524732969830` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068777 has offset 1).

The definition of A068777 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068777.P2065898417506037342

`ogf((2x-10x^2+24x^3-32x^4+16x^5-32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`
-/

namespace A068777.P2065898417506037342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -10, 24, -32, 16, -32] [1, -8, 24, -32, 16, -128, 384, -512] n

end

end A068777.P2065898417506037342

namespace A068777

/-- `ogf((2x-10x^2+24x^3-32x^4+16x^5-32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P2065898417506037342.Spec : Prop :=
  ∀ n, P2065898417506037342.a n = A068777 (n + 1)

end A068777

/-! ## A068777.P10762582524732969830

`Δ[A068711(n+1)]-2*A068787(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A068777

/-- `Δ[A068711(n+1)]-2*A068787(n+1)` -/
def P10762582524732969830.Spec : Prop :=
  ∀ n, P10762582524732969830.a n = A068777 (n + 1)

theorem P10762582524732969830.correct : P10762582524732969830.Spec := by
  intro n
  simp only [A068777, Nat.add_sub_cancel]

end A068777

/-! ## A068777.P8096521735954748874

`(Δ[A068788(n+1)]-A068778(n+1))/2`
-/

namespace A068777.P8096521735954748874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068788 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068778 (n + 1) : ℚ) / 2

end

end A068777.P8096521735954748874

namespace A068777

/-- `(Δ[A068788(n+1)]-A068778(n+1))/2` -/
def P8096521735954748874.Spec : Prop :=
  ∀ n, P8096521735954748874.a n = (A068777 (n + 1) : ℚ)

end A068777

/-!
# A068778: S(n; 1,1) = S(n; 3,1) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068778, the canonical program `A068778.P10395922613221911218` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068778 has offset 1).

The definition of A068778 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068778.P10395922613221911218

`ogf((16x^3-48x^4+64x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068778

/-- `ogf((16x^3-48x^4+64x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P10395922613221911218.Spec : Prop :=
  ∀ n, P10395922613221911218.a n = A068778 (n + 1)

theorem P10395922613221911218.correct : P10395922613221911218.Spec := by
  intro n
  simp only [A068778, Nat.add_sub_cancel]

end A068778

/-! ## A068778.P7429706183441660580

`Δ[A068788(n+1)]-2*A068777(n+1)`
-/

namespace A068778.P7429706183441660580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068788 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A068777 (n + 1)

end

end A068778.P7429706183441660580

namespace A068778

/-- `Δ[A068788(n+1)]-2*A068777(n+1)` -/
def P7429706183441660580.Spec : Prop :=
  ∀ n, P7429706183441660580.a n = A068778 (n + 1)

end A068778

/-! ## A068778.P7307322277877801173

`(Δ[A068620(n+1)]-A068789(n+1))/2`
-/

namespace A068778.P7307322277877801173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068620 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068789 (n + 1) : ℚ) / 2

end

end A068778.P7307322277877801173

namespace A068778

/-- `(Δ[A068620(n+1)]-A068789(n+1))/2` -/
def P7307322277877801173.Spec : Prop :=
  ∀ n, P7307322277877801173.a n = (A068778 (n + 1) : ℚ)

end A068778

/-! ## A068778.P6567371272568021383

`(Δ[A068790(n+1)]-A068774(n+1))/2`
-/

namespace A068778.P6567371272568021383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068790 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068774 (n + 1) : ℚ) / 2

end

end A068778.P6567371272568021383

namespace A068778

/-- `(Δ[A068790(n+1)]-A068774(n+1))/2` -/
def P6567371272568021383.Spec : Prop :=
  ∀ n, P6567371272568021383.a n = (A068778 (n + 1) : ℚ)

end A068778

/-!
# A068779: Least number k such that floor( k / digit reversal of k ) = n.

The programs for A068779, there is no canonical definition to state claims against.
-/

/-! ## A068779.P1140321377829941562

`fo[A068159(n+1)-1]+1`
-/

namespace A068779.P1140321377829941562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068159 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A068779.P1140321377829941562

/-!
# A068780: Composite numbers n such that n+1 is also composite.

The programs for A068780, the canonical program `A068780.P16299358863831283145` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068780 has offset 1).

The definition of A068780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068780.P14923252473881184559

`A005381(1+n)-1`
-/

namespace A068780.P14923252473881184559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (1 + n) - 1

end

end A068780.P14923252473881184559

namespace A068780

/-- `A005381(1+n)-1` -/
def P14923252473881184559.Spec : Prop :=
  ∀ n, P14923252473881184559.a n = A068780 (n + 1)

end A068780

/-! ## A068780.P10052727713504876285

`lt[0, A323162(1+n)]`
-/

namespace A068780.P10052727713504876285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P10052727713504876285

namespace A068780

/-- `lt[0, A323162(1+n)]` -/
def P10052727713504876285.Spec : Prop :=
  ∀ n, (P10052727713504876285.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P254051081105673172

`eq[1, A323162(n+1)]`
-/

namespace A068780.P254051081105673172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068780.P254051081105673172

namespace A068780

/-- `eq[1, A323162(n+1)]` -/
def P254051081105673172.Spec : Prop :=
  ∀ n, (P254051081105673172.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P8835501358971291601

`lt[1, A121561(1+n)]`
-/

namespace A068780.P8835501358971291601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121561 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P8835501358971291601

namespace A068780

/-- `lt[1, A121561(1+n)]` -/
def P8835501358971291601.Spec : Prop :=
  ∀ n, (P8835501358971291601.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P10397674117395642749

`lt[1, A078772(n+2)]`
-/

namespace A068780.P10397674117395642749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078772 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P10397674117395642749

namespace A068780

/-- `lt[1, A078772(n+2)]` -/
def P10397674117395642749.Spec : Prop :=
  ∀ n, (P10397674117395642749.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P8023856443783534775

`lt[1, A175078(n+2)]`
-/

namespace A068780.P8023856443783534775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175078 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P8023856443783534775

namespace A068780

/-- `lt[1, A175078(n+2)]` -/
def P8023856443783534775.Spec : Prop :=
  ∀ n, (P8023856443783534775.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P17621007071771907946

`lt[2, A175851(n+1)]`
-/

namespace A068780.P17621007071771907946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175851 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P17621007071771907946

namespace A068780

/-- `lt[2, A175851(n+1)]` -/
def P17621007071771907946.Spec : Prop :=
  ∀ n, (P17621007071771907946.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P8851263909466665795

`eq[1, A107393(or(1, n))]`
-/

namespace A068780.P8851263909466665795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068780.P8851263909466665795

namespace A068780

/-- `eq[1, A107393(or(1, n))]` -/
def P8851263909466665795.Spec : Prop :=
  ∀ n, (P8851263909466665795.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P16299358863831283145

`lt[1, A001222(or(1, n))]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A068780

/-- `lt[1, A001222(or(1, n))]` -/
def P16299358863831283145.Spec : Prop :=
  ∀ n, (P16299358863831283145.a n : ℤ) = A068780 (n + 1)

theorem P16299358863831283145.correct : P16299358863831283145.Spec := by
  intro n
  simp only [A068780, Nat.add_sub_cancel]

end A068780

/-! ## A068780.P8467806991746673324

`lt[1, A325937(or(1, n))]`
-/

namespace A068780.P8467806991746673324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P8467806991746673324

namespace A068780

/-- `lt[1, A325937(or(1, n))]` -/
def P8467806991746673324.Spec : Prop :=
  ∀ n, (P8467806991746673324.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P7461178997805128040

`lt[1, A342001(or(1, n))]`
-/

namespace A068780.P7461178997805128040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342001 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P7461178997805128040

namespace A068780

/-- `lt[1, A342001(or(1, n))]` -/
def P7461178997805128040.Spec : Prop :=
  ∀ n, (P7461178997805128040.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P14147323875704698461

`lt[2, A000005(or(1, n))]`
-/

namespace A068780.P14147323875704698461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P14147323875704698461

namespace A068780

/-- `lt[2, A000005(or(1, n))]` -/
def P14147323875704698461.Spec : Prop :=
  ∀ n, (P14147323875704698461.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P15411705941474801483

`lt[A006530(or(1, n)), n]`
-/

namespace A068780.P15411705941474801483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Nat.lor 1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A068780.P15411705941474801483

namespace A068780

/-- `lt[A006530(or(1, n)), n]` -/
def P15411705941474801483.Spec : Prop :=
  ∀ n, (P15411705941474801483.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P15153303604177828982

`lt[A020639(or(1, n)), n]`
-/

namespace A068780.P15153303604177828982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.lor 1 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A068780.P15153303604177828982

namespace A068780

/-- `lt[A020639(or(1, n)), n]` -/
def P15153303604177828982.Spec : Prop :=
  ∀ n, (P15153303604177828982.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P17826143457564211809

`∑[runs[A374214(n+1)]]`
-/

namespace A068780.P17826143457564211809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374214 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A068780.P17826143457564211809

namespace A068780

/-- `∑[runs[A374214(n+1)]]` -/
def P17826143457564211809.Spec : Prop :=
  ∀ n, (P17826143457564211809.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P12795863250845695677

`lt[1, A056898(n+1)]+1`
-/

namespace A068780.P12795863250845695677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056898 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A068780.P12795863250845695677

namespace A068780

/-- `lt[1, A056898(n+1)]+1` -/
def P12795863250845695677.Spec : Prop :=
  ∀ n, (P12795863250845695677.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P2183113692221205160

`lt[A000010(or(1, n)), n-1]`
-/

namespace A068780.P2183113692221205160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lor 1 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A068780.P2183113692221205160

namespace A068780

/-- `lt[A000010(or(1, n)), n-1]` -/
def P2183113692221205160.Spec : Prop :=
  ∀ n, (P2183113692221205160.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P11639138821872014621

`lt[n+2, A000203(or(1, n))]`
-/

namespace A068780.P11639138821872014621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P11639138821872014621

namespace A068780

/-- `lt[n+2, A000203(or(1, n))]` -/
def P11639138821872014621.Spec : Prop :=
  ∀ n, (P11639138821872014621.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P7770078032744120025

`lt[A020639(n+1), A175126(n)]`
-/

namespace A068780.P7770078032744120025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A068780.P7770078032744120025

namespace A068780

/-- `lt[A020639(n+1), A175126(n)]` -/
def P7770078032744120025.Spec : Prop :=
  ∀ n, (P7770078032744120025.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P7983776426605897624

`∪[A079364(n+1), A136798(n+1)]`
-/

namespace A068780.P7983776426605897624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136798 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A068780.P7983776426605897624

namespace A068780

/-- `∪[A079364(n+1), A136798(n+1)]` -/
def P7983776426605897624.Spec : Prop :=
  ∀ n, (P7983776426605897624.a n : ℤ) = A068780 (n + 1)

end A068780

/-! ## A068780.P10223746603046109391

`lt[1, ∏{p}[∑[n], n-#]]`
-/

namespace A068780.P10223746603046109391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), ((n : ℤ) - (p : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068780.P10223746603046109391

namespace A068780

/-- `lt[1, ∏{p}[∑[n], n-#]]` -/
def P10223746603046109391.Spec : Prop :=
  ∀ n, (P10223746603046109391.a n : ℤ) = A068780 (n + 1)

end A068780

/-!
# A068781: Lesser of two consecutive numbers each divisible by a square.

The programs for A068781, the canonical program `A068781.P14060761799375853709` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068781 has offset 1).

The definition of A068781 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068781.P7425512821655316443

`∩[A013929(n+1)-1, A013929(n+1)]`
-/

namespace A068781.P7425512821655316443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068781.P7425512821655316443

namespace A068781

/-- `∩[A013929(n+1)-1, A013929(n+1)]` -/
def P7425512821655316443.Spec : Prop :=
  ∀ n, (P7425512821655316443.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P14060761799375853709

`A013929(eq[1, A013929(n+2)-A013929(n+1)]+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A068781

/-- `A013929(eq[1, A013929(n+2)-A013929(n+1)]+1)` -/
def P14060761799375853709.Spec : Prop :=
  ∀ n, P14060761799375853709.a n = A068781 (n + 1)

theorem P14060761799375853709.correct : P14060761799375853709.Spec := by
  intro n
  simp only [A068781, Nat.add_sub_cancel]

end A068781

/-! ## A068781.P9515105035391172566

`filter[A013929(n+1)-1, A087049(#)]`
-/

namespace A068781.P9515105035391172566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A068781.P9515105035391172566

namespace A068781

/-- `filter[A013929(n+1)-1, A087049(#)]` -/
def P9515105035391172566.Spec : Prop :=
  ∀ n, P9515105035391172566.a n = A068781 (n + 1)

end A068781

/-! ## A068781.P11714812720799489167

`eq[1, A378036(n+1)]+1`
-/

namespace A068781.P11714812720799489167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378036 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A068781.P11714812720799489167

namespace A068781

/-- `eq[1, A378036(n+1)]+1` -/
def P11714812720799489167.Spec : Prop :=
  ∀ n, (P11714812720799489167.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P13209222160606632038

`lt[1, A105570(A105570(n)+1)]`
-/

namespace A068781.P13209222160606632038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A105570 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068781.P13209222160606632038

namespace A068781

/-- `lt[1, A105570(A105570(n)+1)]` -/
def P13209222160606632038.Spec : Prop :=
  ∀ n, (P13209222160606632038.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P1799747982786350361

`lt[A008966(A008966(n+1)+n), 1]`
-/

namespace A068781.P1799747982786350361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A008966 (n + 1) + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A068781.P1799747982786350361

namespace A068781

/-- `lt[A008966(A008966(n+1)+n), 1]` -/
def P1799747982786350361.Spec : Prop :=
  ∀ n, (P1799747982786350361.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P6356809807214151213

`lt[1, A048146(n+1)*A087049(n)]`
-/

namespace A068781.P6356809807214151213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048146 (n + 1) * A087049 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A068781.P6356809807214151213

namespace A068781

/-- `lt[1, A048146(n+1)*A087049(n)]` -/
def P6356809807214151213.Spec : Prop :=
  ∀ n, (P6356809807214151213.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P1931310735722316288

`eq[n, A105570(n)+A008683(n+1)]`
-/

namespace A068781.P1931310735722316288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n + A008683 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068781.P1931310735722316288

namespace A068781

/-- `eq[n, A105570(n)+A008683(n+1)]` -/
def P1931310735722316288.Spec : Prop :=
  ∀ n, (P1931310735722316288.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P17205160196925137950

`eq[A008966(n+1)+n, A105570(n)]`
-/

namespace A068781.P17205160196925137950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A068781.P17205160196925137950

namespace A068781

/-- `eq[A008966(n+1)+n, A105570(n)]` -/
def P17205160196925137950.Spec : Prop :=
  ∀ n, (P17205160196925137950.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P16703561216209241221

`lt[A007913(n+1), n*A087049(n)]`
-/

namespace A068781.P16703561216209241221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A087049 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A068781.P16703561216209241221

namespace A068781

/-- `lt[A007913(n+1), n*A087049(n)]` -/
def P16703561216209241221.Spec : Prop :=
  ∀ n, (P16703561216209241221.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P13156837501611807306

`eq[0, A008683(A008683(n+1)²+n)]`
-/

namespace A068781.P13156837501611807306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A008683 (n + 1) ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068781.P13156837501611807306

namespace A068781

/-- `eq[0, A008683(A008683(n+1)²+n)]` -/
def P13156837501611807306.Spec : Prop :=
  ∀ n, (P13156837501611807306.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P4000338438713539196

`eq[0, A008683(dr(A008683(n+1))+n)]`
-/

namespace A068781.P4000338438713539196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (SequenceMachineLib.digitalRoot (A008683 (n + 1)) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A068781.P4000338438713539196

namespace A068781

/-- `eq[0, A008683(dr(A008683(n+1))+n)]` -/
def P4000338438713539196.Spec : Prop :=
  ∀ n, (P4000338438713539196.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P5727043093642756929

`eq[2*A008683(n+1), A008683(n+2)]+1`
-/

namespace A068781.P5727043093642756929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A068781.P5727043093642756929

namespace A068781

/-- `eq[2*A008683(n+1), A008683(n+2)]+1` -/
def P5727043093642756929.Spec : Prop :=
  ∀ n, (P5727043093642756929.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P17588552460176257468

`eq[A008683(n+2)/2, A008683(n+3)]+2`
-/

namespace A068781.P17588552460176257468
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 2) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n + 2

end

end A068781.P17588552460176257468

namespace A068781

/-- `eq[A008683(n+2)/2, A008683(n+3)]+2` -/
def P17588552460176257468.Spec : Prop :=
  ∀ n, (P17588552460176257468.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P11383606350649061908

`eq[A087049(A087049(n)+n), A132126(n+1)]`
-/

namespace A068781.P11383606350649061908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (A087049 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132126 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A068781.P11383606350649061908

namespace A068781

/-- `eq[A087049(A087049(n)+n), A132126(n+1)]` -/
def P11383606350649061908.Spec : Prop :=
  ∀ n, (P11383606350649061908.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P12948324012143437520

`filter[A064148(n+1), A087049(#)]`
-/

namespace A068781.P12948324012143437520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064148 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A068781.P12948324012143437520

namespace A068781

/-- `filter[A064148(n+1), A087049(#)]` -/
def P12948324012143437520.Spec : Prop :=
  ∀ n, P12948324012143437520.a n = A068781 (n + 1)

end A068781

/-! ## A068781.P12966790519144621469

`∩[A013929(n+1), A064148(n+1)]`
-/

namespace A068781.P12966790519144621469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068781.P12966790519144621469

namespace A068781

/-- `∩[A013929(n+1), A064148(n+1)]` -/
def P12966790519144621469.Spec : Prop :=
  ∀ n, (P12966790519144621469.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P1929863052408607439

`filter[A074819(n+2), A087049(#)]`
-/

namespace A068781.P1929863052408607439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074819 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A068781.P1929863052408607439

namespace A068781

/-- `filter[A074819(n+2), A087049(#)]` -/
def P1929863052408607439.Spec : Prop :=
  ∀ n, P1929863052408607439.a n = A068781 (n + 1)

end A068781

/-! ## A068781.P84576367869861381

`∩[A013929(n+1), A074819(n+1)]`
-/

namespace A068781.P84576367869861381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068781.P84576367869861381

namespace A068781

/-- `∩[A013929(n+1), A074819(n+1)]` -/
def P84576367869861381.Spec : Prop :=
  ∀ n, (P84576367869861381.a n : ℤ) = A068781 (n + 1)

end A068781

/-! ## A068781.P4905386069712674495

`∩[A064148(n+1), A074819(n+1)]`
-/

namespace A068781.P4905386069712674495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074819 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068781.P4905386069712674495

namespace A068781

/-- `∩[A064148(n+1), A074819(n+1)]` -/
def P4905386069712674495.Spec : Prop :=
  ∀ n, (P4905386069712674495.a n : ℤ) = A068781 (n + 1)

end A068781

/-!
# A068782: Lesser of two consecutive numbers each divisible by a fourth power.

The programs for A068782, there is no canonical definition to state claims against.
-/

/-! ## A068782.P7879263296499397406

`∩[A046101(n+1)-1, A046101(n+1)]`
-/

namespace A068782.P7879263296499397406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046101 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068782.P7879263296499397406

/-! ## A068782.P11482359575058574258

`∩[A046101(n+1), A023443(A046101(n+1))]`
-/

namespace A068782.P11482359575058574258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046101 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A046101 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A068782.P11482359575058574258

/-!
# A068785: Number of Cartesian lattice points in or on the circle x^2 + y^2 = 10^n.

The programs for A068785, there is no canonical definition to state claims against.
-/

/-! ## A068785.P7037426766696566577

`A014198(10^n)+1`
-/

namespace A068785.P7037426766696566577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014198 (10 ^ n) + 1

end

end A068785.P7037426766696566577

/-!
# A068786: S(n; 1,0) = S(n; 3,0) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068786, the canonical program `A068786.P11115683845574433875` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068786 has offset 1).

The definition of A068786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068786.P11115683845574433875

`ogf((1-6x+14x^2-16x^3+8x^4-32x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068786

/-- `ogf((1-6x+14x^2-16x^3+8x^4-32x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P11115683845574433875.Spec : Prop :=
  ∀ n, P11115683845574433875.a n = A068786 (n + 1)

theorem P11115683845574433875.correct : P11115683845574433875.Spec := by
  intro n
  simp only [A068786, Nat.add_sub_cancel]

end A068786

/-! ## A068786.P9137344433370396114

`A229138(n+1)/A020707(n)`
-/

namespace A068786.P9137344433370396114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229138 (n + 1) : ℚ) / (A020707 n : ℚ)

end

end A068786.P9137344433370396114

namespace A068786

/-- `A229138(n+1)/A020707(n)` -/
def P9137344433370396114.Spec : Prop :=
  ∀ n, P9137344433370396114.a n = (A068786 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9137344433370396114.correct : P9137344433370396114.Spec := by
  intro n
  simp only [A068786, Nat.add_sub_cancel, A068786.P9137344433370396114.a, A068786.P11115683845574433875.a, A020707, A020707.P16024998955381595964.a, A229138, A229138.P17322225248446268661.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A068786

/-! ## A068786.P5220471121391722312

`A229138(n+1)/record[A112032(n)]`
-/

namespace A068786.P5220471121391722312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112032 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229138 (n + 1) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A068786.P5220471121391722312

namespace A068786

/-- `A229138(n+1)/record[A112032(n)]` -/
def P5220471121391722312.Spec : Prop :=
  ∀ n, P5220471121391722312.a n = (A068786 (n + 1) : ℚ)

end A068786

/-! ## A068786.P7591444581111117392

`A229138(n+1)/A000079(n+2)`
-/

namespace A068786.P7591444581111117392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229138 (n + 1) : ℚ) / (A000079 (n + 2) : ℚ)

end

end A068786.P7591444581111117392

namespace A068786

/-- `A229138(n+1)/A000079(n+2)` -/
def P7591444581111117392.Spec : Prop :=
  ∀ n, P7591444581111117392.a n = (A068786 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7591444581111117392.correct : P7591444581111117392.Spec := by
  intro n
  simp only [A068786, Nat.add_sub_cancel, A068786.P7591444581111117392.a, A068786.P11115683845574433875.a, A000079, A000079.P10855139691139572931.a, A229138, A229138.P17322225248446268661.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A068786

/-! ## A068786.P2410776700567780631

`A229138(n+1)/A112032(2*n)`
-/

namespace A068786.P2410776700567780631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229138 (n + 1) : ℚ) / (A112032 (2 * n) : ℚ)

end

end A068786.P2410776700567780631

namespace A068786

/-- `A229138(n+1)/A112032(2*n)` -/
def P2410776700567780631.Spec : Prop :=
  ∀ n, P2410776700567780631.a n = (A068786 (n + 1) : ℚ)

end A068786

/-! ## A068786.P5296247807116069993

`A229138(n+1)/Δ[A000051(n+2)]`
-/

namespace A068786.P5296247807116069993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229138 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A068786.P5296247807116069993

namespace A068786

/-- `A229138(n+1)/Δ[A000051(n+2)]` -/
def P5296247807116069993.Spec : Prop :=
  ∀ n, P5296247807116069993.a n = (A068786 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5296247807116069993.correct : P5296247807116069993.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A068786] [A068786.P5296247807116069993.f1, A068786.P5296247807116069993.a, A068786.P11115683845574433875.a] [A000051, A000051.P14067217022188782580.a, A229138, A229138.P17322225248446268661.a]

end A068786

/-!
# A068787: Number of strings over Z_4 of length n with trace 1 and subtrace 2.

The programs for A068787, the canonical program `A068787.P11577710082458659170` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068787 has offset 1).

The definition of A068787 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068787.P15189210230687298499

`ogf((2x-10x^2+16x^3+8x^4-32x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`
-/

namespace A068787.P15189210230687298499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -10, 16, 8, -32, 32] [1, -8, 24, -32, 16, -128, 384, -512] n

end

end A068787.P15189210230687298499

namespace A068787

/-- `ogf((2x-10x^2+16x^3+8x^4-32x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P15189210230687298499.Spec : Prop :=
  ∀ n, P15189210230687298499.a n = A068787 (n + 1)

end A068787

/-! ## A068787.P11577710082458659170

`A229136(n+1)/2-A068786(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A068787

/-- `A229136(n+1)/2-A068786(n+1)` -/
def P11577710082458659170.Spec : Prop :=
  ∀ n, P11577710082458659170.a n = (A068787 (n + 1) : ℚ)

end A068787

/-! ## A068787.P9987355935383156348

`(Δ[A068711(n+1)]-A068777(n+1))/2`
-/

namespace A068787.P9987355935383156348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068711 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068777 (n + 1) : ℚ) / 2

end

end A068787.P9987355935383156348

namespace A068787

/-- `(Δ[A068711(n+1)]-A068777(n+1))/2` -/
def P9987355935383156348.Spec : Prop :=
  ∀ n, P9987355935383156348.a n = (A068787 (n + 1) : ℚ)

end A068787

/-! ## A068787.P18065906583898837326

`Δ[A068786(n+1)]-(A068790(n+1)+A068620(n+1))`
-/

namespace A068787.P18065906583898837326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068786 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A068790 (n + 1) + A068620 (n + 1))

end

end A068787.P18065906583898837326

namespace A068787

/-- `Δ[A068786(n+1)]-(A068790(n+1)+A068620(n+1))` -/
def P18065906583898837326.Spec : Prop :=
  ∀ n, P18065906583898837326.a n = A068787 (n + 1)

end A068787

/-! ## A068787.P14633852878589812058

`A245092((n+1)*A074408(n+1))`
-/

namespace A068787.P14633852878589812058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 ((n + 1 : ℤ) * A074408 (n + 1)).toNat

end

end A068787.P14633852878589812058

namespace A068787

/-- `A245092((n+1)*A074408(n+1))` -/
def P14633852878589812058.Spec : Prop :=
  ∀ n, P14633852878589812058.a n = A068787 (n + 1)

end A068787

/-!
# A068788: S(n; 1,3) = S(n; 3,3) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068788, the canonical program `A068788.P8228262933204331409` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068788 has offset 1).

The definition of A068788 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A068788.P13343694082313884440

`ogf((4x^2-16x^3+48x^4-64x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))`
-/

namespace A068788.P13343694082313884440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, -16, 48, -64, 32] [1, -8, 24, -32, 16, -128, 384, -512] n

end

end A068788.P13343694082313884440

namespace A068788

/-- `ogf((4x^2-16x^3+48x^4-64x^5+32x^6)/(1-8x+24x^2-32x^3+16x^4-128x^5+384x^6-512x^7))` -/
def P13343694082313884440.Spec : Prop :=
  ∀ n, P13343694082313884440.a n = A068788 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13343694082313884440.correct : P13343694082313884440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A068788, Nat.add_sub_cancel, A068788.P13343694082313884440.a, A068788.P8228262933204331409.f1, A068788.P8228262933204331409.a, A068711, A068711.P4697989573716452884.a, A068778, A068778.P10395922613221911218.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 4, -16, 48, -64, 32] [1, -8, 24, -32, 16, -128, 384, -512] [1] [1, -8, 24, -32, 16, -128, 384, -512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 16, -48, 64, 32] [1, -8, 24, -32, 16, -128, 384, -512] [1] [1, -8, 24, -32, 16, -128, 384, -512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 0, 16, -48, 64, 32] [1, -8, 24, -32, 16, -128, 384, -512] [1] [1, -8, 24, -32, 16, -128, 384, -512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 6, -24, 32, 16, -32] [1, -8, 24, -32, 16, -128, 384, -512] [1] [1, -8, 24, -32, 16, -128, 384, -512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A068788

/-! ## A068788.P8228262933204331409

`Δ[A068778(n+1)]-2*A068711(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A068788

/-- `Δ[A068778(n+1)]-2*A068711(n+1)` -/
def P8228262933204331409.Spec : Prop :=
  ∀ n, P8228262933204331409.a n = A068788 (n + 1)

theorem P8228262933204331409.correct : P8228262933204331409.Spec := by
  intro n
  simp only [A068788, Nat.add_sub_cancel]

end A068788

/-! ## A068788.P7477088157035372116

`(Δ[A068789(n+1)]-A068620(n+1))/2`
-/

namespace A068788.P7477088157035372116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068789 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068620 (n + 1) : ℚ) / 2

end

end A068788.P7477088157035372116

namespace A068788

/-- `(Δ[A068789(n+1)]-A068620(n+1))/2` -/
def P7477088157035372116.Spec : Prop :=
  ∀ n, P7477088157035372116.a n = (A068788 (n + 1) : ℚ)

end A068788

/-! ## A068788.P10572325817577838449

`(Δ[A068774(n+1)]-A068790(n+1))/2`
-/

namespace A068788.P10572325817577838449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068774 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A068790 (n + 1) : ℚ) / 2

end

end A068788.P10572325817577838449

namespace A068788

/-- `(Δ[A068774(n+1)]-A068790(n+1))/2` -/
def P10572325817577838449.Spec : Prop :=
  ∀ n, P10572325817577838449.a n = (A068788 (n + 1) : ℚ)

end A068788

/-!
# A068789: S(n; 2,0) where S(n; t,s) is the number of length n 4-ary strings whose digits sum to t mod 4 and whose sum of products of all pairs of digits sum to s mod 4.

The programs for A068789, there is no canonical definition to state claims against.
-/

/-! ## A068789.P3992084838935909738

`2^n+A068774(n+1)`
-/

namespace A068789.P3992084838935909738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + A068774 (n + 1)

end

end A068789.P3992084838935909738

/-! ## A068789.P146597123242536807

`A068774(n+1)+A000079(n)`
-/

namespace A068789.P146597123242536807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068774 (n + 1) + A000079 n

end

end A068789.P146597123242536807

/-! ## A068789.P11639343718702364904

`abs(A171449(n)+A068774(n+1))`
-/

namespace A068789.P11639343718702364904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A171449 n + A068774 (n + 1)|

end

end A068789.P11639343718702364904

/-! ## A068789.P10194233033698402001

`A068774(n+1)+A000225(n)+1`
-/

namespace A068789.P10194233033698402001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068774 (n + 1) + A000225 n + 1

end

end A068789.P10194233033698402001

/-!
# A068790: Number of strings over Z_4 of length n with trace 2 and subtrace 2.

The programs for A068790, there is no canonical definition to state claims against.
-/

/-! ## A068790.P10577445735449790589

`A068620(n+1)-2^n`
-/

namespace A068790.P10577445735449790589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068620 (n + 1) - (2 ^ n : ℤ)

end

end A068790.P10577445735449790589

/-! ## A068790.P8216984897575985486

`A157823(1+n)+A068620(n+1)`
-/

namespace A068790.P8216984897575985486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157823 (1 + n) + A068620 (n + 1)

end

end A068790.P8216984897575985486

/-! ## A068790.P5985886271130134306

`A068620(n+1)+1-A000051(n)`
-/

namespace A068790.P5985886271130134306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068620 (n + 1) + 1 - A000051 n

end

end A068790.P5985886271130134306

/-! ## A068790.P5560326318658486912

`A068620(n+1)-1-A000225(n)`
-/

namespace A068790.P5560326318658486912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068620 (n + 1) - 1 - A000225 n

end

end A068790.P5560326318658486912

/-! ## A068790.P970110445845670921

`A068774(n+1)+A068620(n+1)-A068789(n+1)`
-/

namespace A068790.P970110445845670921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068774 (n + 1) + (A068620 (n + 1) - A068789 (n + 1))

end

end A068790.P970110445845670921

/-!
# A068791: Ulam numbers such that 2*n is also an Ulam number.

The programs for A068791, there is no canonical definition to state claims against.
-/

/-! ## A068791.P9714813901165241482

`A068799(n+1)/2`
-/

namespace A068791.P9714813901165241482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068799 (n + 1) : ℚ) / 2

end

end A068791.P9714813901165241482

/-! ## A068791.P11659207116276421880

`A014682(A068799(n+1))`
-/

namespace A068791.P11659207116276421880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A068799 (n + 1)).toNat

end

end A068791.P11659207116276421880

/-! ## A068791.P11157525058043945371

`∩[A002858(n+1), A048951(n+1)]/2`
-/

namespace A068791.P11157525058043945371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048951 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A068791.P11157525058043945371

/-! ## A068791.P10632557082947735097

`A001281(A068799(n+1))`
-/

namespace A068791.P10632557082947735097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A068799 (n + 1)).toNat

end

end A068791.P10632557082947735097

/-! ## A068791.P15229855201504257042

`A345199(A043829(n+1))`
-/

namespace A068791.P15229855201504257042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345199 (A043829 (n + 1)).toNat

end

end A068791.P15229855201504257042

/-!
# A068792: a(n) = (n-1)*n^(n-2) + Sum_{i=1..n} (n-i)*(n^(n-i-1) + n^(n+i-3)).

The programs for A068792, the canonical program `A068792.P1636343819888297812` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068792 has offset 2).

The definition of A068792 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068792.P1636343819888297812

`(((n+2)^(n+1)-1)/(n+1))²`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068792

/-- `(((n+2)^(n+1)-1)/(n+1))²` -/
def P1636343819888297812.Spec : Prop :=
  ∀ n, P1636343819888297812.a n = (A068792 (n + 2) : ℚ)

end A068792

/-! ## A068792.P1607838674375086913

`(A023811(n+2)-(n+2)+1)/(n+2)*(n+2)^(n+1)+A062813(n+2)/(n+2)`
-/

namespace A068792.P1607838674375086913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023811 (n + 2) - (n + 2 : ℤ) + 1 : ℚ) / (n + 2 : ℚ) * ((n + 2) ^ (n + 1) : ℚ) + (A062813 (n + 2) : ℚ) / (n + 2 : ℚ)

end

end A068792.P1607838674375086913

namespace A068792

/-- `(A023811(n+2)-(n+2)+1)/(n+2)*(n+2)^(n+1)+A062813(n+2)/(n+2)` -/
def P1607838674375086913.Spec : Prop :=
  ∀ n, P1607838674375086913.a n = (A068792 (n + 2) : ℚ)

end A068792

/-! ## A068792.P11933631967352539805

`∑{#}[n, (2+n)^#]²`
-/

namespace A068792.P11933631967352539805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (2 + n) ^ k) ^ 2

end

end A068792.P11933631967352539805

namespace A068792

/-- `∑{#}[n, (2+n)^#]²` -/
def P11933631967352539805.Spec : Prop :=
  ∀ n, (P11933631967352539805.a n : ℤ) = A068792 (n + 2)

end A068792

/-! ## A068792.P609833101769958348

`∑{#}[n, (n+2)^#]^2`
-/

namespace A068792.P609833101769958348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (n + 2) ^ k) ^ 2

end

end A068792.P609833101769958348

namespace A068792

/-- `∑{#}[n, (n+2)^#]^2` -/
def P609833101769958348.Spec : Prop :=
  ∀ n, (P609833101769958348.a n : ℤ) = A068792 (n + 2)

end A068792

/-! ## A068792.P16747149236924640004

`A060072(n+2)^2`
-/

namespace A068792.P16747149236924640004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060072 (n + 2) ^ 2

end

end A068792.P16747149236924640004

namespace A068792

/-- `A060072(n+2)^2` -/
def P16747149236924640004.Spec : Prop :=
  ∀ n, P16747149236924640004.a n = A068792 (n + 2)

end A068792

/-!
# A068793: a(n) = Sum_{i=1..n} i*(n^(n-i-1) + n^(n+i-1)).

The programs for A068793, the canonical program `A068793.P10187693016908111173` is in `Seq.B000.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068793 has offset 2).

The definition of A068793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068793.P10187693016908111173

`((n+2)^(n+2)*((n+2)^(n+2)*n+2)-(n+2)²+n+2-1)/(n+1)²`

The canonical program, it is in `Seq.B000.C013`.
-/

namespace A068793

/-- `((n+2)^(n+2)*((n+2)^(n+2)*n+2)-(n+2)²+n+2-1)/(n+1)²` -/
def P10187693016908111173.Spec : Prop :=
  ∀ n, P10187693016908111173.a n = (A068793 (n + 2) : ℚ)

end A068793

/-!
# A068794: In prime factorization of n replace all primes with the least prime factor of n; a(1)=1.

The programs for A068794, the canonical program `A068794.P7643339960368492836` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068794 has offset 1).

The definition of A068794 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068794.P7643339960368492836

`A020639(n+1)^A001222(n+1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A068794

/-- `A020639(n+1)^A001222(n+1)` -/
def P7643339960368492836.Spec : Prop :=
  ∀ n, P7643339960368492836.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P12129039825266026230

`A020639(1+n)^∑{e}[n+1, #]`
-/

namespace A068794.P12129039825266026230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (1 + n) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A068794.P12129039825266026230

namespace A068794

/-- `A020639(1+n)^∑{e}[n+1, #]` -/
def P12129039825266026230.Spec : Prop :=
  ∀ n, P12129039825266026230.a n = A068794 (n + 1)

end A068794

/-! ## A068794.P9430250073660570664

`sqrt(A088377(n+1)^∑{e}[n+1, #])`
-/

namespace A068794.P9430250073660570664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A088377 (n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℝ)

end

end A068794.P9430250073660570664

namespace A068794

/-- `sqrt(A088377(n+1)^∑{e}[n+1, #])` -/
def P9430250073660570664.Spec : Prop :=
  ∀ n, P9430250073660570664.a n = (A068794 (n + 1) : ℝ)

end A068794

/-! ## A068794.P15159190049304835881

`A020639(n+1)^log(∏{e}[n+1, exp(#)])`
-/

namespace A068794.P15159190049304835881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A020639 (n + 1) : ℝ) ^ (Real.log (∏ p ∈ Nat.primeFactors (f1 n), Real.exp (Nat.factorization (f1 n) p : ℝ)))

end

end A068794.P15159190049304835881

namespace A068794

/-- `A020639(n+1)^log(∏{e}[n+1, exp(#)])` -/
def P15159190049304835881.Spec : Prop :=
  ∀ n, P15159190049304835881.a n = (A068794 (n + 1) : ℝ)

end A068794

/-! ## A068794.P12143499284176158817

`A034684(∏{p}[n+1, #])^∑{e}[n+1, #]`
-/

namespace A068794.P12143499284176158817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034684 (∏ p ∈ Nat.primeFactors (f1 n), p) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A068794.P12143499284176158817

namespace A068794

/-- `A034684(∏{p}[n+1, #])^∑{e}[n+1, #]` -/
def P12143499284176158817.Spec : Prop :=
  ∀ n, P12143499284176158817.a n = A068794 (n + 1)

end A068794

/-! ## A068794.P500006192343726376

`A020639(n+1)^Δ[A022559(n)]`
-/

namespace A068794.P500006192343726376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (n + 1) : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A068794.P500006192343726376

namespace A068794

/-- `A020639(n+1)^Δ[A022559(n)]` -/
def P500006192343726376.Spec : Prop :=
  ∀ n, P500006192343726376.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P9376090622228030165

`A020639(n+1)^A086436(n+1)`
-/

namespace A068794.P9376090622228030165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (n + 1) : ℚ) ^ (A086436 (n + 1) : ℤ)

end

end A068794.P9376090622228030165

namespace A068794

/-- `A020639(n+1)^A086436(n+1)` -/
def P9376090622228030165.Spec : Prop :=
  ∀ n, P9376090622228030165.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P15540394190965881542

`A020639(n+1)^val(A061142(n+1), 2)`
-/

namespace A068794.P15540394190965881542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) ^ SequenceMachineLib.valuation (A061142 (n + 1)).toNat 2

end

end A068794.P15540394190965881542

namespace A068794

/-- `A020639(n+1)^val(A061142(n+1), 2)` -/
def P15540394190965881542.Spec : Prop :=
  ∀ n, P15540394190965881542.a n = A068794 (n + 1)

end A068794

/-! ## A068794.P1948620036572466435

`A014963(A028233(n+1))^A001222(n+1)`
-/

namespace A068794.P1948620036572466435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014963 (A028233 (n + 1)).toNat : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068794.P1948620036572466435

namespace A068794

/-- `A014963(A028233(n+1))^A001222(n+1)` -/
def P1948620036572466435.Spec : Prop :=
  ∀ n, P1948620036572466435.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P17534359519066224063

`A020639(n+1)^A056239(A181819(n+1))`
-/

namespace A068794.P17534359519066224063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (n + 1) : ℚ) ^ (A056239 (A181819 (n + 1)).toNat : ℤ)

end

end A068794.P17534359519066224063

namespace A068794

/-- `A020639(n+1)^A056239(A181819(n+1))` -/
def P17534359519066224063.Spec : Prop :=
  ∀ n, P17534359519066224063.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P18364949959297920572

`A014673(2*(n+1))^Δ[A022559(n)]`
-/

namespace A068794.P18364949959297920572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014673 (2 * (n + 1)) : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A068794.P18364949959297920572

namespace A068794

/-- `A014673(2*(n+1))^Δ[A022559(n)]` -/
def P18364949959297920572.Spec : Prop :=
  ∀ n, P18364949959297920572.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P17606318375756527260

`A014673(2*(n+1))^A001222(n+1)`
-/

namespace A068794.P17606318375756527260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014673 (2 * (n + 1)) : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068794.P17606318375756527260

namespace A068794

/-- `A014673(2*(n+1))^A001222(n+1)` -/
def P17606318375756527260.Spec : Prop :=
  ∀ n, P17606318375756527260.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P2787000514371986546

`A115561(4*(n+1))^Δ[A022559(n)]`
-/

namespace A068794.P2787000514371986546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115561 (4 * (n + 1)) : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A068794.P2787000514371986546

namespace A068794

/-- `A115561(4*(n+1))^Δ[A022559(n)]` -/
def P2787000514371986546.Spec : Prop :=
  ∀ n, P2787000514371986546.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P16348786380967332333

`A020639(n+1)^A001221(A086568(n+1))`
-/

namespace A068794.P16348786380967332333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020639 (n + 1) : ℚ) ^ (A001221 (A086568 (n + 1)).toNat : ℤ)

end

end A068794.P16348786380967332333

namespace A068794

/-- `A020639(n+1)^A001221(A086568(n+1))` -/
def P16348786380967332333.Spec : Prop :=
  ∀ n, P16348786380967332333.a n = (A068794 (n + 1) : ℚ)

end A068794

/-! ## A068794.P8407076489243676579

`A347043(A347043((n+1)²)²)`
-/

namespace A068794.P8407076489243676579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347043 (A347043 ((n + 1) ^ 2) ^ 2).toNat

end

end A068794.P8407076489243676579

namespace A068794

/-- `A347043(A347043((n+1)²)²)` -/
def P8407076489243676579.Spec : Prop :=
  ∀ n, P8407076489243676579.a n = A068794 (n + 1)

end A068794

/-! ## A068794.P2679366171187075712

`A347045(A347045((n+1)²)²)`
-/

namespace A068794.P2679366171187075712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347045 (A347045 ((n + 1) ^ 2) ^ 2).toNat

end

end A068794.P2679366171187075712

namespace A068794

/-- `A347045(A347045((n+1)²)²)` -/
def P2679366171187075712.Spec : Prop :=
  ∀ n, P2679366171187075712.a n = A068794 (n + 1)

end A068794

/-!
# A068795: In prime factorization of n replace all primes with the greatest prime factor of n; a(1)=1.

The programs for A068795, the canonical program `A068795.P4272193032143847322` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A068795 has offset 1).

The definition of A068795 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A068795.P4272193032143847322

`A006530(n+1)^A001222(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A068795

/-- `A006530(n+1)^A001222(n+1)` -/
def P4272193032143847322.Spec : Prop :=
  ∀ n, P4272193032143847322.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P10348101613747353845

`A006530(n+1)^∑{e}[1+n, #]`
-/

namespace A068795.P10348101613747353845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A068795.P10348101613747353845

namespace A068795

/-- `A006530(n+1)^∑{e}[1+n, #]` -/
def P10348101613747353845.Spec : Prop :=
  ∀ n, P10348101613747353845.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P12621948457726353068

`A111089(n+1)^∑{e}[n+1, #]`
-/

namespace A068795.P12621948457726353068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (n + 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A068795.P12621948457726353068

namespace A068795

/-- `A111089(n+1)^∑{e}[n+1, #]` -/
def P12621948457726353068.Spec : Prop :=
  ∀ n, P12621948457726353068.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P14055304216352758835

`∏{e}[1+n, A006530(1+n)^#]`
-/

namespace A068795.P14055304216352758835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A006530 (1 + n) ^ Nat.factorization (f1 n) p

end

end A068795.P14055304216352758835

namespace A068795

/-- `∏{e}[1+n, A006530(1+n)^#]` -/
def P14055304216352758835.Spec : Prop :=
  ∀ n, P14055304216352758835.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P10130279022351803336

`A002034(∏{p}[n+1, #])^∑{e}[n+1, #]`
-/

namespace A068795.P10130279022351803336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (∏ p ∈ Nat.primeFactors (f1 n), p) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A068795.P10130279022351803336

namespace A068795

/-- `A002034(∏{p}[n+1, #])^∑{e}[n+1, #]` -/
def P10130279022351803336.Spec : Prop :=
  ∀ n, P10130279022351803336.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P6651156607068905917

`A139171(∏{p}[n+1, #])^∑{e}[n+1, #]`
-/

namespace A068795.P6651156607068905917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139171 (∏ p ∈ Nat.primeFactors (f1 n), p) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A068795.P6651156607068905917

namespace A068795

/-- `A139171(∏{p}[n+1, #])^∑{e}[n+1, #]` -/
def P6651156607068905917.Spec : Prop :=
  ∀ n, P6651156607068905917.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P4334251407028116613

`A025492(∏{p}[n+1, #])^val(∏{e}[n+1, 2^#], 2)`
-/

namespace A068795.P4334251407028116613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025492 (∏ p ∈ Nat.primeFactors (f1 n), p) ^ SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f2 n), 2 ^ Nat.factorization (f2 n) p) 2

end

end A068795.P4334251407028116613

namespace A068795

/-- `A025492(∏{p}[n+1, #])^val(∏{e}[n+1, 2^#], 2)` -/
def P4334251407028116613.Spec : Prop :=
  ∀ n, P4334251407028116613.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P4426259465425234672

`A006530(n+1)^Δ[A022559(n)]`
-/

namespace A068795.P4426259465425234672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A068795.P4426259465425234672

namespace A068795

/-- `A006530(n+1)^Δ[A022559(n)]` -/
def P4426259465425234672.Spec : Prop :=
  ∀ n, P4426259465425234672.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P5447527310245076693

`A006530(n+1)^A086436(n+1)`
-/

namespace A068795.P5447527310245076693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (A086436 (n + 1) : ℤ)

end

end A068795.P5447527310245076693

namespace A068795

/-- `A006530(n+1)^A086436(n+1)` -/
def P5447527310245076693.Spec : Prop :=
  ∀ n, P5447527310245076693.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P16749988056216390228

`A111089(n+1)^A001222(n+1)`
-/

namespace A068795.P16749988056216390228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111089 (n + 1) : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068795.P16749988056216390228

namespace A068795

/-- `A111089(n+1)^A001222(n+1)` -/
def P16749988056216390228.Spec : Prop :=
  ∀ n, P16749988056216390228.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P2269901140897783576

`A006530(n+1)^val(A165825(n+1), 4)`
-/

namespace A068795.P2269901140897783576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) ^ SequenceMachineLib.valuation (A165825 (n + 1)).toNat 4

end

end A068795.P2269901140897783576

namespace A068795

/-- `A006530(n+1)^val(A165825(n+1), 4)` -/
def P2269901140897783576.Spec : Prop :=
  ∀ n, P2269901140897783576.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P8139928114372363714

`((n+1)/A052126(n+1))^A001222(n+1)`
-/

namespace A068795.P8139928114372363714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (A052126 (n + 1) : ℚ)) ^ (A001222 (n + 1) : ℤ)

end

end A068795.P8139928114372363714

namespace A068795

/-- `((n+1)/A052126(n+1))^A001222(n+1)` -/
def P8139928114372363714.Spec : Prop :=
  ∀ n, P8139928114372363714.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P1022294981394323737

`A014963(A345941(n+1))^A001222(n+1)`
-/

namespace A068795.P1022294981394323737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014963 (A345941 (n + 1)).toNat : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068795.P1022294981394323737

namespace A068795

/-- `A014963(A345941(n+1))^A001222(n+1)` -/
def P1022294981394323737.Spec : Prop :=
  ∀ n, P1022294981394323737.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P10304944462351937904

`A006530(n+1)^A252736(2*(n+1))`
-/

namespace A068795.P10304944462351937904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) ^ (A252736 (2 * (n + 1)) : ℤ)

end

end A068795.P10304944462351937904

namespace A068795

/-- `A006530(n+1)^A252736(2*(n+1))` -/
def P10304944462351937904.Spec : Prop :=
  ∀ n, P10304944462351937904.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P5931859795324303918

`(A051664(n+1)-A070536(n+1))^A001222(n+1)`
-/

namespace A068795.P5931859795324303918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051664 (n + 1) - A070536 (n + 1) : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A068795.P5931859795324303918

namespace A068795

/-- `(A051664(n+1)-A070536(n+1))^A001222(n+1)` -/
def P5931859795324303918.Spec : Prop :=
  ∀ n, P5931859795324303918.a n = (A068795 (n + 1) : ℚ)

end A068795

/-! ## A068795.P7932542732930790858

`A377070(∑[A377071(n+1)])`
-/

namespace A068795.P7932542732930790858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377070 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A068795.P7932542732930790858

namespace A068795

/-- `A377070(∑[A377071(n+1)])` -/
def P7932542732930790858.Spec : Prop :=
  ∀ n, P7932542732930790858.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P10568770269572550042

`A376248(∑[A376567(n+1)])`
-/

namespace A068795.P10568770269572550042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376248 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A068795.P10568770269572550042

namespace A068795

/-- `A376248(∑[A376567(n+1)])` -/
def P10568770269572550042.Spec : Prop :=
  ∀ n, P10568770269572550042.a n = A068795 (n + 1)

end A068795

/-! ## A068795.P5954001281941527293

`gcd(A046021(n+1), A306329(n+1))`
-/

namespace A068795.P5954001281941527293
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046021 (n + 1)) (A306329 (n + 1))

end

end A068795.P5954001281941527293

namespace A068795

/-- `gcd(A046021(n+1), A306329(n+1))` -/
def P5954001281941527293.Spec : Prop :=
  ∀ n, (P5954001281941527293.a n : ℤ) = A068795 (n + 1)

end A068795

/-!
# A068796: Maximum k such that k consecutive integers starting at n have distinct numbers of prime factors (counted with multiplicity).

The programs for A068796, there is no canonical definition to state claims against.
-/

/-! ## A068796.P2411711416745595955

`A001221(∑[A315987(∑[19*n]+1)])`
-/

namespace A068796.P2411711416745595955
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315987 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A068796.P2411711416745595955

/-! ## A068796.P11040949159162914680

`A057515(A220644(n+2)+A000975(n))`
-/

namespace A068796.P11040949159162914680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057515 (A220644 (n + 2) + A000975 n).toNat

end

end A068796.P11040949159162914680

/-! ## A068796.P14850057726038631754

`A329028(A116891(n+1)+A079467(n+3))`
-/

namespace A068796.P14850057726038631754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329028 (A116891 (n + 1) + A079467 (n + 3)).toNat

end

end A068796.P14850057726038631754

/-! ## A068796.P3031151713910851152

`A099910(A073723(n+1))`
-/

namespace A068796.P3031151713910851152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099910 (A073723 (n + 1)).toNat

end

end A068796.P3031151713910851152

/-! ## A068796.P11036394294149074920

`A023589(A240047(n+2))`
-/

namespace A068796.P11036394294149074920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023589 (A240047 (n + 2)).toNat

end

end A068796.P11036394294149074920

/-!
# A068797: Minimum x such that f(x)=n, where f(x)=A068796(x) is the maximum k such that k consecutive integers starting at x have distinct numbers of prime factors (counted with multiplicity).

The programs for A068797, there is no canonical definition to state claims against.
-/

/-! ## A068797.P203789416812035509

`floor(A067665(A028310(n))+acot(n))`
-/

namespace A068797.P203789416812035509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A067665 (A028310 n).toNat : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A068797.P203789416812035509

/-! ## A068797.P11324475113283698958

`floor(A067665(A274933(n+1))+acot(n))`
-/

namespace A068797.P11324475113283698958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A067665 (A274933 (n + 1)).toNat : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A068797.P11324475113283698958

/-! ## A068797.P7008842428972806266

`A067665(A028310(n))+A000007(n)`
-/

namespace A068797.P7008842428972806266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067665 (A028310 n).toNat + A000007 n

end

end A068797.P7008842428972806266

/-! ## A068797.P9326409969539178130

`A321936(n)+A067665(A028310(n))`
-/

namespace A068797.P9326409969539178130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321936 n + A067665 (A028310 n).toNat

end

end A068797.P9326409969539178130

/-! ## A068797.P1781265400930626567

`A067665(A274933(n+1))+A000007(n)`
-/

namespace A068797.P1781265400930626567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067665 (A274933 (n + 1)).toNat + A000007 n

end

end A068797.P1781265400930626567

/-!
# A068798: Integers n such that n = A067030(j) for some j and A067286(j) < A067034(j).

The programs for A068798, there is no canonical definition to state claims against.
-/

/-! ## A068798.P11044192623084788108

`A067030(lt[A067286(n), A067034(n)])`
-/

namespace A068798.P11044192623084788108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067030 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A068798.P11044192623084788108

/-! ## A068798.P10424735092226590856

`xor(n*A292342(n+1), A292364(n+1))`
-/

namespace A068798.P10424735092226590856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n : ℤ) * A292342 (n + 1)) (A292364 (n + 1))

end

end A068798.P10424735092226590856

/-!
# A068799: Ulam numbers such that n/2 is also an Ulam number.

The programs for A068799, there is no canonical definition to state claims against.
-/

/-! ## A068799.P4346712377571522359

`2*A068791(n+1)`
-/

namespace A068799.P4346712377571522359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A068791 (n + 1)

end

end A068799.P4346712377571522359

/-! ## A068799.P11304433738376172254

`A068791(C(n+1, n))+A068791(n+1)`
-/

namespace A068799.P11304433738376172254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068791 (Nat.choose (n + 1) n) + A068791 (n + 1)

end

end A068799.P11304433738376172254

/-! ## A068799.P5487095028441995190

`A068791(n+1)+A068791(-xor(n, -1))`
-/

namespace A068799.P5487095028441995190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068791 (n + 1) + A068791 (-Int.xor (n : ℤ) (-1)).toNat

end

end A068799.P5487095028441995190

/-! ## A068799.P803330182002179069

`A068791(n+1)+A068791(gcd(n, n+1)+n)`
-/

namespace A068799.P803330182002179069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068791 (n + 1) + A068791 (Nat.gcd n (n + 1) + n)

end

end A068799.P803330182002179069

/-! ## A068799.P4103461335503621100

`A068791(n+1)+Δ[A068791(n)+a(n-1)]` with `a(0)=0`
-/

namespace A068799.P4103461335503621100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A068791 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068791 (n + 1) + (f1 (n + 1) - f1 n)

end

end A068799.P4103461335503621100

