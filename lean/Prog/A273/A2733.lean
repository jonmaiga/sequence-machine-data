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
import Seq.B000.C014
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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A273300: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A273300, there is no canonical definition to state claims against.
-/

/-! ## A273300.P7938310244847052405

`A273299(2^n-1)`
-/

namespace A273300.P7938310244847052405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (2 ^ n - 1)

end

end A273300.P7938310244847052405

/-! ## A273300.P15340319242634760023

`record[A273299(A038573(n))]`
-/

namespace A273300.P15340319242634760023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (A038573 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273300.P15340319242634760023

/-! ## A273300.P13299156460204214956

`record[A273299(A091264(n))]`
-/

namespace A273300.P13299156460204214956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (A091264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273300.P13299156460204214956

/-! ## A273300.P965414400618317309

`record[A273299(A227351(n))]`
-/

namespace A273300.P965414400618317309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (A227351 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273300.P965414400618317309

/-! ## A273300.P11536796464331519

`record[A273299(A232751(n))]`
-/

namespace A273300.P11536796464331519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (A232751 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273300.P11536796464331519

/-!
# A273301: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A273301, there is no canonical definition to state claims against.
-/

/-! ## A273301.P15716791316897567510

`∑[A273299(n)]`
-/

namespace A273301.P15716791316897567510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273301.P15716791316897567510

/-! ## A273301.P12633977866516347107

`∑[A273303(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A273301.P12633977866516347107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273303 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273301.P12633977866516347107

/-! ## A273301.P13107724620556564284

`∑[1+∑[A273303(n)]-A273303(n)]`
-/

namespace A273301.P13107724620556564284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273303 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f2 j - A273303 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273301.P13107724620556564284

/-! ## A273301.P12259355443881022175

`a(n-1)+A273299(n)+A000007(n)` with `a(0)=1`
-/

namespace A273301.P12259355443881022175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A273299 n + A000007 n)

end

end A273301.P12259355443881022175

/-! ## A273301.P5090627305145730109

`a(n-1)+A273299(n)%A016754(n)` with `a(0)=1`
-/

namespace A273301.P5090627305145730109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A273299 n) (A016754 n)

end

end A273301.P5090627305145730109

/-! ## A273301.P8797924931775357306

`A273299(n%A273299(n))+a(n-1)` with `a(0)=1`
-/

namespace A273301.P8797924931775357306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273299 (Int.tmod (n : ℤ) (A273299 n)).toNat + a (n - 1)

end

end A273301.P8797924931775357306

/-! ## A273301.P15553360531036339619

`A273299(n+1)+a(n-1)-A273303(n)` with `a(0)=1`
-/

namespace A273301.P15553360531036339619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273299 (n + 1) + (a (n - 1) - A273303 n)

end

end A273301.P15553360531036339619

/-! ## A273301.P7225335142849274684

`∑[A181385(A016825(n))-A271598(n)]`
-/

namespace A273301.P7225335142849274684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181385 (A016825 n).toNat - A271598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273301.P7225335142849274684

/-! ## A273301.P15993552394891212291

`∑[A181385(A016825(n))]-A271600(n)`
-/

namespace A273301.P15993552394891212291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181385 (A016825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A271600 n

end

end A273301.P15993552394891212291

/-! ## A273301.P4472854247397129007

`∑[A016754(n)-A271598(n)%A016754(n)]`
-/

namespace A273301.P4472854247397129007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n - Int.tmod (A271598 n) (A016754 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273301.P4472854247397129007

/-!
# A273302: Least nonnegative integer x such that n = x^2 + y^2 + z^2 + w^2 for some nonnegative integer y,z,w with x + 3*y + 5*z a square.

The programs for A273302, there is no canonical definition to state claims against.
-/

/-! ## A273302.P9919795438865573951

`A000586(gcd(A030717(n+1), A057513(n)))`
-/

namespace A273302.P9919795438865573951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (Int.gcd (A030717 (n + 1)) (A057513 n))

end

end A273302.P9919795438865573951

/-! ## A273302.P13624820030622244262

`and(A032741(n), A322092(A185419(n+1)))`
-/

namespace A273302.P13624820030622244262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A032741 n) (A322092 (A185419 (n + 1)).toNat)

end

end A273302.P13624820030622244262

/-! ## A273302.P8273503774164234758

`A056170(A254963(2*(n+2))-1)`
-/

namespace A273302.P8273503774164234758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A254963 (2 * (n + 2)) - 1).toNat

end

end A273302.P8273503774164234758

/-! ## A273302.P10616279471251483625

`and(A004525(n), A287160(A001845(n)))`
-/

namespace A273302.P10616279471251483625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004525 n) (A287160 (A001845 n).toNat)

end

end A273302.P10616279471251483625

/-! ## A273302.P10446652092462993177

`and(A006003(n), A287160(A001845(n)))`
-/

namespace A273302.P10446652092462993177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006003 n) (A287160 (A001845 n).toNat)

end

end A273302.P10446652092462993177

/-!
# A273303: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 633", based on the 5-celled von Neumann neighborhood.

The programs for A273303, there is no canonical definition to state claims against.
-/

/-! ## A273303.P8347628706460763803

`Δ[A016754(n)-A271598(n)%A016754(n)]`
-/

namespace A273303.P8347628706460763803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n - Int.tmod (A271598 n) (A016754 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273303.P8347628706460763803

/-! ## A273303.P8336217975142404052

`Δ[A273299(n)]`
-/

namespace A273303.P8336217975142404052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273303.P8336217975142404052

/-! ## A273303.P2305329850149633458

`A273299(1+n)-A273299(n)`
-/

namespace A273303.P2305329850149633458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273299 (1 + n) - A273299 n

end

end A273303.P2305329850149633458

/-! ## A273303.P2115615416833050558

`Δ[A181385(A016825(n))-A271598(n)]`
-/

namespace A273303.P2115615416833050558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181385 (A016825 n).toNat - A271598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273303.P2115615416833050558

/-! ## A273303.P16214014481398498068

`Δ[A008740(A008458(n))-A271598(n)]`
-/

namespace A273303.P16214014481398498068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008740 (A008458 n).toNat - A271598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273303.P16214014481398498068

/-! ## A273303.P15629697758803358610

`Δ[A008740(A008458(n))]-A271601(n)`
-/

namespace A273303.P15629697758803358610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008740 (A008458 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A271601 n

end

end A273303.P15629697758803358610

/-!
# A273304: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A273304, there is no canonical definition to state claims against.
-/

/-! ## A273304.P13032838105931488674

`A273307(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273304.P13032838105931488674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273307 (n - 1) + a (n - 1)

end

end A273304.P13032838105931488674

/-! ## A273304.P14175225598584722678

`Δ[A273306(n)]-A273307(n)`
-/

namespace A273304.P14175225598584722678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273307 n

end

end A273304.P14175225598584722678

/-! ## A273304.P16718046796202664401

`A273306(n+1)-(A273307(n)+A273306(n))`
-/

namespace A273304.P16718046796202664401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273306 (n + 1) - (A273307 n + A273306 n)

end

end A273304.P16718046796202664401

/-! ## A273304.P17641472756083175375

`A273306(C(n+1, n))%(A273307(n)+A273306(n))`
-/

namespace A273304.P17641472756083175375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273306 (Nat.choose (n + 1) n)) (A273307 n + A273306 n)

end

end A273304.P17641472756083175375

/-! ## A273304.P8376165908759807525

`A273306(A008619(2*n))%(A273307(n)+A273306(n))`
-/

namespace A273304.P8376165908759807525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273306 (A008619 (2 * n)).toNat) (A273307 n + A273306 n)

end

end A273304.P8376165908759807525

/-! ## A273304.P10643234950961615613

`A273306(n+1)%((A273307(n)+A273306(n))*A062157(n+1))`
-/

namespace A273304.P10643234950961615613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273306 (n + 1)) ((A273307 n + A273306 n) * A062157 (n + 1))

end

end A273304.P10643234950961615613

/-!
# A273305: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A273305, there is no canonical definition to state claims against.
-/

/-! ## A273305.P3710756364848718548

`A273304(2^n-1)`
-/

namespace A273305.P3710756364848718548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (2 ^ n - 1)

end

end A273305.P3710756364848718548

/-! ## A273305.P17432883054961280799

`record[A273304(A153151(n))]`
-/

namespace A273305.P17432883054961280799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (A153151 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273305.P17432883054961280799

/-! ## A273305.P5321604654482911874

`record[A273304(A173787(n))]`
-/

namespace A273305.P5321604654482911874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (A173787 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273305.P5321604654482911874

/-! ## A273305.P11495854835871370138

`record[A273304(A232751(n))]`
-/

namespace A273305.P11495854835871370138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (A232751 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273305.P11495854835871370138

/-! ## A273305.P15940053106335305176

`record[A273304(A255067(n))]`
-/

namespace A273305.P15940053106335305176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (A255067 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273305.P15940053106335305176

/-!
# A273306: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A273306, there is no canonical definition to state claims against.
-/

/-! ## A273306.P12796450907172460066

`∑[A273307(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A273306.P12796450907172460066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273307 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273306.P12796450907172460066

/-! ## A273306.P7538386494931107866

`∑[∑[A273307(n)]+1-A273307(n)]`
-/

namespace A273306.P7538386494931107866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273307 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (1 - A273307 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273306.P7538386494931107866

/-! ## A273306.P12652273267490842419

`∑[A273304(n)]`
-/

namespace A273306.P12652273267490842419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273306.P12652273267490842419

/-! ## A273306.P14755835054292417601

`A273304(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A273306.P14755835054292417601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273304 n + a (A023443 n).toNat

end

end A273306.P14755835054292417601

/-! ## A273306.P151298144068540711

`A273304(n)+a(A004273(n)-n)` with `a(0)=1`
-/

namespace A273306.P151298144068540711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273304 n + a (A004273 n - (n : ℤ)).toNat

end

end A273306.P151298144068540711

/-!
# A273307: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 637", based on the 5-celled von Neumann neighborhood.

The programs for A273307, there is no canonical definition to state claims against.
-/

/-! ## A273307.P15727423741996258039

`Δ[A273304(n)]`
-/

namespace A273307.P15727423741996258039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273307.P15727423741996258039

/-! ## A273307.P14379484530383496968

`A273304(1+n)-A273304(n)`
-/

namespace A273307.P14379484530383496968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273304 (1 + n) - A273304 n

end

end A273307.P14379484530383496968

/-!
# A273308: Maximum population of a 2 X n still life in Conway's Game of Life.

The programs for A273308, the canonical program `A273308.P1266086608549206382` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273308 has offset 1).

The definition of A273308 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273308.P15140551166592926843

`ogf((4x+2x^3-2x^4)/(1-x-x^3+x^4))`
-/

namespace A273308.P15140551166592926843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 0, 2, -2] [1, -1, 0, -1, 1] n

end

end A273308.P15140551166592926843

namespace A273308

/-- `ogf((4x+2x^3-2x^4)/(1-x-x^3+x^4))` -/
def P15140551166592926843.Spec : Prop :=
  ∀ n, P15140551166592926843.a n = A273308 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15140551166592926843.correct : P15140551166592926843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273308, Nat.add_sub_cancel, A273308.P15140551166592926843.a, A273308.P1266086608549206382.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273308

/-! ## A273308.P1266086608549206382

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=4, a(2)=4, a(3)=6, a(4)=8`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273308

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P1266086608549206382.Spec : Prop :=
  ∀ n, P1266086608549206382.a n = A273308 (n + 1)

theorem P1266086608549206382.correct : P1266086608549206382.Spec := by
  intro n
  simp only [A273308, Nat.add_sub_cancel]

end A273308

/-! ## A273308.P9628747231390826283

`4+a(n-3)` with `a(0)=0, a(1)=4, a(2)=4, a(3)=6`
-/

namespace A273308.P9628747231390826283
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 4, 6] fun n a =>
  4 + a (n - 3)

end

end A273308.P9628747231390826283

namespace A273308

/-- `4+a(n-3)` -/
def P9628747231390826283.Spec : Prop :=
  ∀ n, (P9628747231390826283.a n : ℤ) = A273308 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9628747231390826283.correct : P9628747231390826283.Spec := by
  sequence_tactic Tactics.keepers_merged [A273308] [A273308.P9628747231390826283.a, A273308.P1266086608549206382.a] []

end A273308

/-! ## A273308.P4220427153682963121

`∑[floor(a(n-3))]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A273308.P4220427153682963121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 0, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P4220427153682963121

namespace A273308

/-- `∑[floor(a(n-3))]` -/
def P4220427153682963121.Spec : Prop :=
  ∀ n, (P4220427153682963121.a n : ℤ) = A273308 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4220427153682963121.correct : P4220427153682963121.Spec := by
  sequence_tactic Tactics.keepers_merged [A273308] [A273308.P4220427153682963121.f1, A273308.P4220427153682963121.a, A273308.P1266086608549206382.a] []

end A273308

/-! ## A273308.P18299684703713743997

`∑[ceil(a(n-3))]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2, a(4)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A273308.P18299684703713743997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 0, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P18299684703713743997

namespace A273308

/-- `∑[ceil(a(n-3))]` -/
def P18299684703713743997.Spec : Prop :=
  ∀ n, (P18299684703713743997.a n : ℤ) = A273308 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18299684703713743997.correct : P18299684703713743997.Spec := by
  sequence_tactic Tactics.keepers_merged [A273308] [A273308.P18299684703713743997.f1, A273308.P18299684703713743997.a, A273308.P1266086608549206382.a] []

end A273308

/-! ## A273308.P15303121277519430411

`∑[a(n-3)%3]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2, a(4)=2`
-/

namespace A273308.P15303121277519430411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 0, 2, 2] fun n f1 =>
  f1 (n - 3) % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P15303121277519430411

namespace A273308

/-- `∑[a(n-3)%3]` -/
def P15303121277519430411.Spec : Prop :=
  ∀ n, (P15303121277519430411.a n : ℤ) = A273308 (n + 1)

end A273308

/-! ## A273308.P11389185203160336928

`∑[a((n+1)²%3)/2]` with `a(0)=0, a(1)=4`
-/

namespace A273308.P11389185203160336928
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  f1 ((n + 1) ^ 2 % 3) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P11389185203160336928

namespace A273308

/-- `∑[a((n+1)²%3)/2]` -/
def P11389185203160336928.Spec : Prop :=
  ∀ n, P11389185203160336928.a n = (A273308 (n + 1) : ℚ)

end A273308

/-! ## A273308.P13802899668102806001

`fp[(lcm(2, n-1)+n-1)/4]`
-/

namespace A273308.P13802899668102806001
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Int.lcm 2 ((n : ℤ) - 1) : ℤ) + ((n : ℤ) - 1) : ℚ) / 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A273308.P13802899668102806001

namespace A273308

/-- `fp[(lcm(2, n-1)+n-1)/4]` -/
def P13802899668102806001.Spec : Prop :=
  ∀ n, (P13802899668102806001.a n : ℤ) = A273308 (n + 1)

end A273308

/-! ## A273308.P10802755417206627132

`∑[∑[n+2]%3]%∑[n+2]`
-/

namespace A273308.P10802755417206627132
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A273308.P10802755417206627132

namespace A273308

/-- `∑[∑[n+2]%3]%∑[n+2]` -/
def P10802755417206627132.Spec : Prop :=
  ∀ n, (P10802755417206627132.a n : ℤ) = A273308 (n + 1)

end A273308

/-! ## A273308.P17664749412196563638

`2*∑[a(n-3)²]` with `a(0)=0, a(1)=2, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A273308.P17664749412196563638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 0, 1, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273308.P17664749412196563638

namespace A273308

/-- `2*∑[a(n-3)²]` -/
def P17664749412196563638.Spec : Prop :=
  ∀ n, (P17664749412196563638.a n : ℤ) = A273308 (n + 1)

end A273308

/-! ## A273308.P3633545117412421747

`∑[a(n-3)²/2]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2, a(4)=2`
-/

namespace A273308.P3633545117412421747
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 4, 0, 2, 2] fun n f1 =>
  f1 (n - 3) ^ 2 / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P3633545117412421747

namespace A273308

/-- `∑[a(n-3)²/2]` -/
def P3633545117412421747.Spec : Prop :=
  ∀ n, P3633545117412421747.a n = (A273308 (n + 1) : ℚ)

end A273308

/-! ## A273308.P3482493632267270222

`3-(gcd(3, 2-n)-a(n-1))` with `a(0)=0, a(1)=4`
-/

namespace A273308.P3482493632267270222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  3 - ((Int.gcd 3 (2 - (n : ℤ)) : ℤ) - a (n - 1))

end

end A273308.P3482493632267270222

namespace A273308

/-- `3-(gcd(3, 2-n)-a(n-1))` -/
def P3482493632267270222.Spec : Prop :=
  ∀ n, P3482493632267270222.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P11777946777033555010

`2*(1-floor(a(n-1)/4-n))` with `a(0)=0`
-/

namespace A273308.P11777946777033555010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * (1 - ⌊(a (n - 1) : ℚ) / 4 - (n : ℚ)⌋)

end

end A273308.P11777946777033555010

namespace A273308

/-- `2*(1-floor(a(n-1)/4-n))` -/
def P11777946777033555010.Spec : Prop :=
  ∀ n, P11777946777033555010.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P11976325344283313775

`2*(n+2-ceil(abs(1-n)/3))-2`
-/

namespace A273308.P11976325344283313775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 2 : ℤ) - ⌈(|1 - (n : ℤ)| : ℚ) / 3⌉) - 2

end

end A273308.P11976325344283313775

namespace A273308

/-- `2*(n+2-ceil(abs(1-n)/3))-2` -/
def P11976325344283313775.Spec : Prop :=
  ∀ n, P11976325344283313775.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P11048486653049086911

`2-(a(n-2)%4-a(n-1))` with `a(0)=0, a(1)=4, a(2)=4`
-/

namespace A273308.P11048486653049086911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 4] fun n a =>
  2 - (Int.tmod (a (n - 2)) 4 - a (n - 1))

end

end A273308.P11048486653049086911

namespace A273308

/-- `2-(a(n-2)%4-a(n-1))` -/
def P11048486653049086911.Spec : Prop :=
  ∀ n, P11048486653049086911.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P5033122974507886072

`∑[4-a(n-1)-a(n-2)]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2`
-/

namespace A273308.P5033122974507886072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 0, 2] fun n f1 =>
  4 - f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273308.P5033122974507886072

namespace A273308

/-- `∑[4-a(n-1)-a(n-2)]` -/
def P5033122974507886072.Spec : Prop :=
  ∀ n, P5033122974507886072.a n = A273308 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5033122974507886072.correct : P5033122974507886072.Spec := by
  sequence_tactic Tactics.keepers_merged [A273308] [A273308.P5033122974507886072.f1, A273308.P5033122974507886072.a, A273308.P1266086608549206382.a] []

end A273308

/-! ## A273308.P2034871566915627322

`abs(abs(1-n)-A047376(n+1))`
-/

namespace A273308.P2034871566915627322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|1 - (n : ℤ)| - A047376 (n + 1))|

end

end A273308.P2034871566915627322

namespace A273308

/-- `abs(abs(1-n)-A047376(n+1))` -/
def P2034871566915627322.Spec : Prop :=
  ∀ n, P2034871566915627322.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P9324951526989997371

`2*∑[A000045(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=0, a(3)=1`
-/

namespace A273308.P9324951526989997371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0, 1] fun n f1 =>
  A000045 (f1 (n - 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273308.P9324951526989997371

namespace A273308

/-- `2*∑[A000045(a(n-3))]` -/
def P9324951526989997371.Spec : Prop :=
  ∀ n, P9324951526989997371.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P13308421236574528877

`A017545(n)%A219529(n)`
-/

namespace A273308.P13308421236574528877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017545 n) (A219529 n)

end

end A273308.P13308421236574528877

namespace A273308

/-- `A017545(n)%A219529(n)` -/
def P13308421236574528877.Spec : Prop :=
  ∀ n, P13308421236574528877.a n = A273308 (n + 1)

end A273308

/-! ## A273308.P8124237423738271966

`2*(A057427(n)+A004396(n))`
-/

namespace A273308.P8124237423738271966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A057427 n + A004396 n)

end

end A273308.P8124237423738271966

namespace A273308

/-- `2*(A057427(n)+A004396(n))` -/
def P8124237423738271966.Spec : Prop :=
  ∀ n, P8124237423738271966.a n = A273308 (n + 1)

end A273308

/-!
# A273309: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A273309, the canonical program `A273309.P8169876199379165272` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273309 has offset 0).

The definition of A273309 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2906 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273309.P2377788622710437851

`ogf((1+2x+9x^2+8x^3-4x^5)/(1-2x+2x^3-x^4))`
-/

namespace A273309.P2377788622710437851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 9, 8, 0, -4] [1, -2, 0, 2, -1] n

end

end A273309.P2377788622710437851

namespace A273309

/-- `ogf((1+2x+9x^2+8x^3-4x^5)/(1-2x+2x^3-x^4))` -/
def P2377788622710437851.Spec : Prop :=
  ∀ n, P2377788622710437851.a n = A273309 n

/-- Found by the tactic `generating_function`. -/
theorem P2377788622710437851.correct : P2377788622710437851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273309, Nat.add_sub_cancel, A273309.P2377788622710437851.a, A273309.P8169876199379165272.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273309

/-! ## A273309.P8169876199379165272

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=4, a(2)=17, a(3)=40, a(4)=73, a(5)=112`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273309

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P8169876199379165272.Spec : Prop :=
  ∀ n, P8169876199379165272.a n = A273309 n

theorem P8169876199379165272.correct : P8169876199379165272.Spec := by
  intro n
  simp only [A273309]

end A273309

/-! ## A273309.P17359167555361426666

`∑[a(n-1)+a(n-2)-a(n-3)]` with `a(0)=1, a(1)=3, a(2)=13, a(3)=23, a(4)=33, a(5)=39`
-/

namespace A273309.P17359167555361426666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 13, 23, 33, 39] fun n f1 =>
  f1 (n - 1) + f1 (n - 2) - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273309.P17359167555361426666

namespace A273309

/-- `∑[a(n-1)+a(n-2)-a(n-3)]` -/
def P17359167555361426666.Spec : Prop :=
  ∀ n, P17359167555361426666.a n = A273309 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17359167555361426666.correct : P17359167555361426666.Spec := by
  sequence_tactic Tactics.keepers_merged [A273309] [A273309.P17359167555361426666.f1, A273309.P17359167555361426666.a, A273309.P8169876199379165272.a] []

end A273309

/-! ## A273309.P9671321249587929683

`∑[A005943(2*n)-a(n-1)]` with `a(0)=1`
-/

namespace A273309.P9671321249587929683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A005943 (2 * n) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273309.P9671321249587929683

namespace A273309

/-- `∑[A005943(2*n)-a(n-1)]` -/
def P9671321249587929683.Spec : Prop :=
  ∀ n, P9671321249587929683.a n = A273309 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9671321249587929683.correct : P9671321249587929683.Spec := by
  sequence_tactic Tactics.window7_closers_references [A273309] [A273309.P9671321249587929683.f1, A273309.P9671321249587929683.a, A273309.P8169876199379165272.a] [A005943, A005943.P11284135039896815669.a]

end A273309

/-! ## A273309.P13184154160003622005

`A211623(n)+A116728(n+1)`
-/

namespace A273309.P13184154160003622005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211623 n + A116728 (n + 1)

end

end A273309.P13184154160003622005

namespace A273309

/-- `A211623(n)+A116728(n+1)` -/
def P13184154160003622005.Spec : Prop :=
  ∀ n, P13184154160003622005.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13184154160003622005.correct : P13184154160003622005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P13184154160003622005.a, A273309.P8169876199379165272.a] [A116728, A116728.P8573362658644240194.a, A211623, A211623.P17830369151984547661.a]

end A273309

/-! ## A273309.P10660903031467873228

`A002939(n)+A360927(n)+1`
-/

namespace A273309.P10660903031467873228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002939 n + (A360927 n + 1)

end

end A273309.P10660903031467873228

namespace A273309

/-- `A002939(n)+A360927(n)+1` -/
def P10660903031467873228.Spec : Prop :=
  ∀ n, P10660903031467873228.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10660903031467873228.correct : P10660903031467873228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P10660903031467873228.a, A273309.P8169876199379165272.a] [A002939, A002939.P11095602872349887610.a, A360927, A360927.P3978124309396208725.a]

end A273309

/-! ## A273309.P11473921635507522863

`A360927(n)+A054554(n+1)`
-/

namespace A273309.P11473921635507522863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360927 n + A054554 (n + 1)

end

end A273309.P11473921635507522863

namespace A273309

/-- `A360927(n)+A054554(n+1)` -/
def P11473921635507522863.Spec : Prop :=
  ∀ n, P11473921635507522863.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11473921635507522863.correct : P11473921635507522863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P11473921635507522863.a, A273309.P8169876199379165272.a] [A054554, A054554.P10059529129339584182.a, A360927, A360927.P3978124309396208725.a]

end A273309

/-! ## A273309.P1342908514122173520

`A273312(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273309.P1342908514122173520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273312 (n - 1) + a (n - 1)

end

end A273309.P1342908514122173520

namespace A273309

/-- `A273312(n-1)+a(n-1)` -/
def P1342908514122173520.Spec : Prop :=
  ∀ n, P1342908514122173520.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1342908514122173520.correct : P1342908514122173520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P1342908514122173520.a, A273309.P8169876199379165272.a] [A273312, A273312.P7603145436069608143.a]

end A273309

/-! ## A273309.P18026184734157172930

`∑[A273312(n-a(n-1)%2)]` with `a(0)=1`
-/

namespace A273309.P18026184734157172930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273312 ((n : ℤ) - Int.tmod (f1 (n - 1)) 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273309.P18026184734157172930

namespace A273309

/-- `∑[A273312(n-a(n-1)%2)]` -/
def P18026184734157172930.Spec : Prop :=
  ∀ n, P18026184734157172930.a n = A273309 n

end A273309

/-! ## A273309.P3621283369858142855

`∑[A273312(n-and(1, a(n-1)))]` with `a(0)=1`
-/

namespace A273309.P3621283369858142855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273312 ((n : ℤ) - Int.land 1 (f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273309.P3621283369858142855

namespace A273309

/-- `∑[A273312(n-and(1, a(n-1)))]` -/
def P3621283369858142855.Spec : Prop :=
  ∀ n, P3621283369858142855.a n = A273309 n

end A273309

/-! ## A273309.P6370675799902784024

`∑[A273312(n)]+1-A273312(n)`
-/

namespace A273309.P6370675799902784024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A273312 n)

end

end A273309.P6370675799902784024

namespace A273309

/-- `∑[A273312(n)]+1-A273312(n)` -/
def P6370675799902784024.Spec : Prop :=
  ∀ n, P6370675799902784024.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6370675799902784024.correct : P6370675799902784024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P6370675799902784024.f1, A273309.P6370675799902784024.a, A273309.P8169876199379165272.a] [A273312, A273312.P7603145436069608143.a]

end A273309

/-! ## A273309.P15600110616435545972

`A273311(n+1)-(A273312(n)+A273311(n))`
-/

namespace A273309.P15600110616435545972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273311 (n + 1) - (A273312 n + A273311 n)

end

end A273309.P15600110616435545972

namespace A273309

/-- `A273311(n+1)-(A273312(n)+A273311(n))` -/
def P15600110616435545972.Spec : Prop :=
  ∀ n, P15600110616435545972.a n = A273309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15600110616435545972.correct : P15600110616435545972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273309] [A273309.P15600110616435545972.a, A273309.P8169876199379165272.a] [A273311, A273311.P7967218362444120176.a, A273312, A273312.P7603145436069608143.a]

end A273309

/-! ## A273309.P16065797410112409866

`A273405(n)-4%A008574(n)`
-/

namespace A273309.P16065797410112409866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273405 n - Int.tmod 4 (A008574 n)

end

end A273309.P16065797410112409866

namespace A273309

/-- `A273405(n)-4%A008574(n)` -/
def P16065797410112409866.Spec : Prop :=
  ∀ n, P16065797410112409866.a n = A273309 n

end A273309

/-! ## A273309.P15595893217146073015

`A273405(n)-(2%A002061(n))²`
-/

namespace A273309.P15595893217146073015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273405 n - Int.tmod 2 (A002061 n) ^ 2

end

end A273309.P15595893217146073015

namespace A273309

/-- `A273405(n)-(2%A002061(n))²` -/
def P15595893217146073015.Spec : Prop :=
  ∀ n, P15595893217146073015.a n = A273309 n

end A273309

/-! ## A273309.P5906865817441636071

`4*A004275(∑[n])+1-n%2`
-/

namespace A273309.P5906865817441636071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004275 (∑ j ∈ Finset.range (n + 1), f1 j) + 1 - ((n % 2 : ℕ) : ℤ)

end

end A273309.P5906865817441636071

namespace A273309

/-- `4*A004275(∑[n])+1-n%2` -/
def P5906865817441636071.Spec : Prop :=
  ∀ n, P5906865817441636071.a n = A273309 n

end A273309

/-! ## A273309.P4742944319308007407

`A059841(n)+4*A004275(∑[n])`
-/

namespace A273309.P4742944319308007407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n + 4 * A004275 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273309.P4742944319308007407

namespace A273309

/-- `A059841(n)+4*A004275(∑[n])` -/
def P4742944319308007407.Spec : Prop :=
  ∀ n, P4742944319308007407.a n = A273309 n

end A273309

/-! ## A273309.P14061942856487578259

`A056594(n)²+4*A004275(∑[n])`
-/

namespace A273309.P14061942856487578259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 n ^ 2 + 4 * A004275 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273309.P14061942856487578259

namespace A273309

/-- `A056594(n)²+4*A004275(∑[n])` -/
def P14061942856487578259.Spec : Prop :=
  ∀ n, P14061942856487578259.a n = A273309 n

end A273309

/-! ## A273309.P10792294115637320042

`Δ[A110654(n)]+4*A004275(∑[n])`
-/

namespace A273309.P10792294115637320042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A273309.P10792294115637320042

namespace A273309

/-- `Δ[A110654(n)]+4*A004275(∑[n])` -/
def P10792294115637320042.Spec : Prop :=
  ∀ n, P10792294115637320042.a n = A273309 n

end A273309

/-! ## A273309.P1931154651635057123

`char[A005843(n)]+4*A004275(∑[n])`
-/

namespace A273309.P1931154651635057123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A273309.P1931154651635057123

namespace A273309

/-- `char[A005843(n)]+4*A004275(∑[n])` -/
def P1931154651635057123.Spec : Prop :=
  ∀ n, P1931154651635057123.a n = A273309 n

end A273309

/-! ## A273309.P6854996050595507944

`char[A253885(n)]+4*A004275(∑[n])`
-/

namespace A273309.P6854996050595507944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253885 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A273309.P6854996050595507944

namespace A273309

/-- `char[A253885(n)]+4*A004275(∑[n])` -/
def P6854996050595507944.Spec : Prop :=
  ∀ n, P6854996050595507944.a n = A273309 n

end A273309

/-!
# A273310: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A273310, the canonical program `A273310.P7831146037449978620` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273310 has offset 0).

The definition of A273310 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273310.P7831146037449978620

`ogf((1-3x+26x^2-16x^3-32x^4)/(1-7x+14x^2-8x^3))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273310

/-- `ogf((1-3x+26x^2-16x^3-32x^4)/(1-7x+14x^2-8x^3))` -/
def P7831146037449978620.Spec : Prop :=
  ∀ n, P7831146037449978620.a n = A273310 n

theorem P7831146037449978620.correct : P7831146037449978620.Spec := by
  intro n
  simp only [A273310]

end A273310

/-! ## A273310.P2645729378442460177

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=4, a(2)=40, a(3)=216, a(4)=952`
-/

namespace A273310.P2645729378442460177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 40, 216, 952] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A273310.P2645729378442460177

namespace A273310

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P2645729378442460177.Spec : Prop :=
  ∀ n, P2645729378442460177.a n = A273310 n

/-- Found by the tactic `generating_function`. -/
theorem P2645729378442460177.correct : P2645729378442460177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273310, Nat.add_sub_cancel, A273310.P2645729378442460177.a, A273310.P7831146037449978620.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273310

/-! ## A273310.P4172597231035839745

`A271092(n)-char[1]`
-/

namespace A273310.P4172597231035839745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271092 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A273310.P4172597231035839745

namespace A273310

/-- `A271092(n)-char[1]` -/
def P4172597231035839745.Spec : Prop :=
  ∀ n, P4172597231035839745.a n = A273310 n

end A273310

/-! ## A273310.P6313600837468254110

`floor(A273313(n)-n/(n+1))`
-/

namespace A273310.P6313600837468254110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A273313 n : ℚ) - (n : ℚ) / (n + 1 : ℚ)⌋

end

end A273310.P6313600837468254110

namespace A273310

/-- `floor(A273313(n)-n/(n+1))` -/
def P6313600837468254110.Spec : Prop :=
  ∀ n, P6313600837468254110.a n = A273310 n

end A273310

/-! ## A273310.P11628581121584456884

`A270935(n)-4%record[xor(1, (1-2^n)²)]`
-/

namespace A273310.P11628581121584456884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - (2 ^ n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270935 n - Int.tmod 4 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A273310.P11628581121584456884

namespace A273310

/-- `A270935(n)-4%record[xor(1, (1-2^n)²)]` -/
def P11628581121584456884.Spec : Prop :=
  ∀ n, P11628581121584456884.a n = A273310 n

end A273310

/-! ## A273310.P16206148011206220121

`record[xor(1, (1-2^n)²)]-and(12, A270682(n))`
-/

namespace A273310.P16206148011206220121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - (2 ^ n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - Int.land 12 (A270682 n)

end

end A273310.P16206148011206220121

namespace A273310

/-- `record[xor(1, (1-2^n)²)]-and(12, A270682(n))` -/
def P16206148011206220121.Spec : Prop :=
  ∀ n, P16206148011206220121.a n = A273310 n

end A273310

/-! ## A273310.P8799936025198976658

`record[xor(1, (1-2^n)²)]-and(12, A271017(n))`
-/

namespace A273310.P8799936025198976658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - (2 ^ n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - Int.land 12 (A271017 n)

end

end A273310.P8799936025198976658

namespace A273310

/-- `record[xor(1, (1-2^n)²)]-and(12, A271017(n))` -/
def P8799936025198976658.Spec : Prop :=
  ∀ n, P8799936025198976658.a n = A273310 n

end A273310

/-! ## A273310.P5813915423987120461

`∑[2^n]²-5%(n+1)²-and(4, A270985(n))`
-/

namespace A273310.P5813915423987120461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ((5 % (n + 1) ^ 2 : ℕ) : ℤ) - Int.land 4 (A270985 n)

end

end A273310.P5813915423987120461

namespace A273310

/-- `∑[2^n]²-5%(n+1)²-and(4, A270985(n))` -/
def P5813915423987120461.Spec : Prop :=
  ∀ n, P5813915423987120461.a n = A273310 n

end A273310

/-! ## A273310.P16299922997212544071

`A273335(n)-8%and(7*C(2^n, 2)+1, -or(1, 2^n-1))`
-/

namespace A273310.P16299922997212544071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273335 n - Int.tmod 8 (Int.land (7 * Nat.choose (2 ^ n) 2 + 1 : ℤ) (-Int.lor 1 ((2 ^ n : ℤ) - 1)))

end

end A273310.P16299922997212544071

namespace A273310

/-- `A273335(n)-8%and(7*C(2^n, 2)+1, -or(1, 2^n-1))` -/
def P16299922997212544071.Spec : Prop :=
  ∀ n, P16299922997212544071.a n = A273310 n

end A273310

/-! ## A273310.P3516757922701001509

`A273313(n)+A057428(n)`
-/

namespace A273310.P3516757922701001509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273313 n + A057428 n

end

end A273310.P3516757922701001509

namespace A273310

/-- `A273313(n)+A057428(n)` -/
def P3516757922701001509.Spec : Prop :=
  ∀ n, P3516757922701001509.a n = A273310 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3516757922701001509.correct : P3516757922701001509.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273310, Nat.add_sub_cancel, A273310.P3516757922701001509.a, A273310.P7831146037449978620.a, A057428, A057428.P8574537373872850588.a, A273313, A273313.P15542650037905279331.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 26, -16, -32] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, -1] [1, -1] [1, -6, 8] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273310

/-! ## A273310.P7836693938140349976

`A273313(n)-A057427(n)`
-/

namespace A273310.P7836693938140349976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273313 n - A057427 n

end

end A273310.P7836693938140349976

namespace A273310

/-- `A273313(n)-A057427(n)` -/
def P7836693938140349976.Spec : Prop :=
  ∀ n, P7836693938140349976.a n = A273310 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7836693938140349976.correct : P7836693938140349976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273310, Nat.add_sub_cancel, A273310.P7836693938140349976.a, A273310.P7831146037449978620.a, A057427, A057427.P17645173493419391152.a, A273313, A273313.P15542650037905279331.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 26, -16, -32] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1] [1, -1] [1, -6, 8] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273310

/-! ## A273310.P4011752345989000847

`A273418(n)-A157928(n)`
-/

namespace A273310.P4011752345989000847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273418 n - A157928 n

end

end A273310.P4011752345989000847

namespace A273310

/-- `A273418(n)-A157928(n)` -/
def P4011752345989000847.Spec : Prop :=
  ∀ n, P4011752345989000847.a n = A273310 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4011752345989000847.correct : P4011752345989000847.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273310, Nat.add_sub_cancel, A273310.P4011752345989000847.a, A273310.P7831146037449978620.a, A157928, A157928.P16800723605722859619.a, A273418, A273418.P17721237976631171030.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 26, -16, -32] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -1] [1, -6, 8] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273310

/-! ## A273310.P9058999847372325733

`and(A269907(n), A271092(n))`
-/

namespace A273310.P9058999847372325733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A269907 n) (A271092 n)

end

end A273310.P9058999847372325733

namespace A273310

/-- `and(A269907(n), A271092(n))` -/
def P9058999847372325733.Spec : Prop :=
  ∀ n, P9058999847372325733.a n = A273310 n

end A273310

/-! ## A273310.P15623606494761857059

`and(A269907(n), A273313(n))`
-/

namespace A273310.P15623606494761857059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A269907 n) (A273313 n)

end

end A273310.P15623606494761857059

namespace A273310

/-- `and(A269907(n), A273313(n))` -/
def P15623606494761857059.Spec : Prop :=
  ∀ n, P15623606494761857059.a n = A273310 n

end A273310

/-! ## A273310.P10563433024679031315

`and(A269907(n), A273418(n))`
-/

namespace A273310.P10563433024679031315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A269907 n) (A273418 n)

end

end A273310.P10563433024679031315

namespace A273310

/-- `and(A269907(n), A273418(n))` -/
def P10563433024679031315.Spec : Prop :=
  ∀ n, P10563433024679031315.a n = A273310 n

end A273310

/-! ## A273310.P1215986790429773939

`and(A271092(n), A273418(n))`
-/

namespace A273310.P1215986790429773939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A271092 n) (A273418 n)

end

end A273310.P1215986790429773939

namespace A273310

/-- `and(A271092(n), A273418(n))` -/
def P1215986790429773939.Spec : Prop :=
  ∀ n, P1215986790429773939.a n = A273310 n

end A273310

/-! ## A273310.P3345464810034537021

`and(A271092(n), A273832(n))`
-/

namespace A273310.P3345464810034537021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A271092 n) (A273832 n)

end

end A273310.P3345464810034537021

namespace A273310

/-- `and(A271092(n), A273832(n))` -/
def P3345464810034537021.Spec : Prop :=
  ∀ n, P3345464810034537021.a n = A273310 n

end A273310

/-! ## A273310.P14167431220926106460

`xor(A063524(n), A271092(n))`
-/

namespace A273310.P14167431220926106460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A063524 n) (A271092 n)

end

end A273310.P14167431220926106460

namespace A273310

/-- `xor(A063524(n), A271092(n))` -/
def P14167431220926106460.Spec : Prop :=
  ∀ n, P14167431220926106460.a n = A273310 n

end A273310

/-! ## A273310.P16519599321368734201

`and(-A000689(n), A273313(n))`
-/

namespace A273310.P16519599321368734201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A000689 n) (A273313 n)

end

end A273310.P16519599321368734201

namespace A273310

/-- `and(-A000689(n), A273313(n))` -/
def P16519599321368734201.Spec : Prop :=
  ∀ n, P16519599321368734201.a n = A273310 n

end A273310

/-! ## A273310.P18420930243419770121

`A000007(n)+A273313(n)-1`
-/

namespace A273310.P18420930243419770121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A273313 n - 1)

end

end A273310.P18420930243419770121

namespace A273310

/-- `A000007(n)+A273313(n)-1` -/
def P18420930243419770121.Spec : Prop :=
  ∀ n, P18420930243419770121.a n = A273310 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18420930243419770121.correct : P18420930243419770121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273310] [A273310.P18420930243419770121.a, A273310.P7831146037449978620.a] [A000007, A000007.P6599383543502402472.a, A273313, A273313.P15542650037905279331.a]

end A273310

/-!
# A273311: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A273311, the canonical program `A273311.P7967218362444120176` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273311 has offset 0).

The definition of A273311 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2782 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273311.P3240729199885839984

`ogf((1+2x+9x^2+8x^3-4x^5)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A273311.P3240729199885839984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 9, 8, 0, -4] [1, -3, 2, 2, -3, 1] n

end

end A273311.P3240729199885839984

namespace A273311

/-- `ogf((1+2x+9x^2+8x^3-4x^5)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P3240729199885839984.Spec : Prop :=
  ∀ n, P3240729199885839984.a n = A273311 n

/-- Found by the tactic `generating_function`. -/
theorem P3240729199885839984.correct : P3240729199885839984.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273311, Nat.add_sub_cancel, A273311.P3240729199885839984.a, A273311.P7967218362444120176.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273311

/-! ## A273311.P7967218362444120176

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=5, a(2)=22, a(3)=62, a(4)=135, a(5)=247`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273311

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P7967218362444120176.Spec : Prop :=
  ∀ n, P7967218362444120176.a n = A273311 n

theorem P7967218362444120176.correct : P7967218362444120176.Spec := by
  intro n
  simp only [A273311]

end A273311

/-! ## A273311.P13989382712417949341

`∑[A273309(n)]`
-/

namespace A273311.P13989382712417949341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P13989382712417949341

namespace A273311

/-- `∑[A273309(n)]` -/
def P13989382712417949341.Spec : Prop :=
  ∀ n, P13989382712417949341.a n = A273311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13989382712417949341.correct : P13989382712417949341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273311] [A273311.P13989382712417949341.f1, A273311.P13989382712417949341.a, A273311.P7967218362444120176.a] [A273309, A273309.P8169876199379165272.a]

end A273311

/-! ## A273311.P7630486790520767662

`floor(A273314(n)-n/2)`
-/

namespace A273311.P7630486790520767662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A273314 n : ℚ) - (n : ℚ) / 2⌋

end

end A273311.P7630486790520767662

namespace A273311

/-- `floor(A273314(n)-n/2)` -/
def P7630486790520767662.Spec : Prop :=
  ∀ n, P7630486790520767662.a n = A273311 n

end A273311

/-! ## A273311.P17380063513350631120

`A273314(n)-A110654(n)`
-/

namespace A273311.P17380063513350631120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - A110654 n

end

end A273311.P17380063513350631120

namespace A273311

/-- `A273314(n)-A110654(n)` -/
def P17380063513350631120.Spec : Prop :=
  ∀ n, P17380063513350631120.a n = A273311 n

end A273311

/-! ## A273311.P17457188642831149632

`A273314(n)-abs(A001057(n))`
-/

namespace A273311.P17457188642831149632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - |A001057 n|

end

end A273311.P17457188642831149632

namespace A273311

/-- `A273314(n)-abs(A001057(n))` -/
def P17457188642831149632.Spec : Prop :=
  ∀ n, P17457188642831149632.a n = A273311 n

end A273311

/-! ## A273311.P5907397946696979301

`A273314(n)-∑[A000035(n)]`
-/

namespace A273311.P5907397946696979301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P5907397946696979301

namespace A273311

/-- `A273314(n)-∑[A000035(n)]` -/
def P5907397946696979301.Spec : Prop :=
  ∀ n, P5907397946696979301.a n = A273311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5907397946696979301.correct : P5907397946696979301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273311] [A273311.P5907397946696979301.f1, A273311.P5907397946696979301.a, A273311.P7967218362444120176.a] [A000035, A000035.P2023072528413494694.a, A273314, A273314.P3518847398812258515.a]

end A273311

/-! ## A273311.P16293281169968207259

`A273314(n)-Δ[A002620(n)]`
-/

namespace A273311.P16293281169968207259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - (f1 (n + 1) - f1 n)

end

end A273311.P16293281169968207259

namespace A273311

/-- `A273314(n)-Δ[A002620(n)]` -/
def P16293281169968207259.Spec : Prop :=
  ∀ n, P16293281169968207259.a n = A273311 n

end A273311

/-! ## A273311.P82485200595421931

`A273314(n)-A004526(n+1)`
-/

namespace A273311.P82485200595421931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - A004526 (n + 1)

end

end A273311.P82485200595421931

namespace A273311

/-- `A273314(n)-A004526(n+1)` -/
def P82485200595421931.Spec : Prop :=
  ∀ n, P82485200595421931.a n = A273311 n

end A273311

/-! ## A273311.P7811635417988822691

`A273314(n)-(n-A004526(n))`
-/

namespace A273311.P7811635417988822691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - ((n : ℤ) - A004526 n)

end

end A273311.P7811635417988822691

namespace A273311

/-- `A273314(n)-(n-A004526(n))` -/
def P7811635417988822691.Spec : Prop :=
  ∀ n, P7811635417988822691.a n = A273311 n

end A273311

/-! ## A273311.P12536266912069627331

`∑[A211623(n)+A116728(n+1)]`
-/

namespace A273311.P12536266912069627331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211623 n + A116728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P12536266912069627331

namespace A273311

/-- `∑[A211623(n)+A116728(n+1)]` -/
def P12536266912069627331.Spec : Prop :=
  ∀ n, P12536266912069627331.a n = A273311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12536266912069627331.correct : P12536266912069627331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273311] [A273311.P12536266912069627331.f1, A273311.P12536266912069627331.a, A273311.P7967218362444120176.a] [A116728, A116728.P8573362658644240194.a, A211623, A211623.P17830369151984547661.a]

end A273311

/-! ## A273311.P7598579446416326472

`A273309(A005843(n)-n)+a(n-1)` with `a(0)=1`
-/

namespace A273311.P7598579446416326472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273309 (A005843 n - (n : ℤ)).toNat + a (n - 1)

end

end A273311.P7598579446416326472

namespace A273311

/-- `A273309(A005843(n)-n)+a(n-1)` -/
def P7598579446416326472.Spec : Prop :=
  ∀ n, P7598579446416326472.a n = A273311 n

end A273311

/-! ## A273311.P7758098798917204600

`A273314(n)-A065033(n)%A273314(n)`
-/

namespace A273311.P7758098798917204600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273314 n - Int.tmod (A065033 n) (A273314 n)

end

end A273311.P7758098798917204600

namespace A273311

/-- `A273314(n)-A065033(n)%A273314(n)` -/
def P7758098798917204600.Spec : Prop :=
  ∀ n, P7758098798917204600.a n = A273311 n

end A273311

/-! ## A273311.P5543319503047645502

`∑[A273312(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A273311.P5543319503047645502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273312 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P5543319503047645502

namespace A273311

/-- `∑[A273312(n-1)+a(n-1)]` -/
def P5543319503047645502.Spec : Prop :=
  ∀ n, P5543319503047645502.a n = A273311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5543319503047645502.correct : P5543319503047645502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273311] [A273311.P5543319503047645502.f1, A273311.P5543319503047645502.a, A273311.P7967218362444120176.a] [A273312, A273312.P7603145436069608143.a]

end A273311

/-! ## A273311.P11736488256480308353

`∑[A273405(n)-(2%(n+1))²]`
-/

namespace A273311.P11736488256480308353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273405 n - (((2 % (n + 1)) ^ 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P11736488256480308353

namespace A273311

/-- `∑[A273405(n)-(2%(n+1))²]` -/
def P11736488256480308353.Spec : Prop :=
  ∀ n, P11736488256480308353.a n = A273311 n

end A273311

/-! ## A273311.P3277566964043126551

`∑[4*A004275(∑[n])+1-n%2]`
-/

namespace A273311.P3277566964043126551
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j) + 1 - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P3277566964043126551

namespace A273311

/-- `∑[4*A004275(∑[n])+1-n%2]` -/
def P3277566964043126551.Spec : Prop :=
  ∀ n, P3277566964043126551.a n = A273311 n

end A273311

/-! ## A273311.P3080374476795519525

`∑[4*A004275(∑[n])+1-A000035(n)]`
-/

namespace A273311.P3080374476795519525
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j) + 1 - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273311.P3080374476795519525

namespace A273311

/-- `∑[4*A004275(∑[n])+1-A000035(n)]` -/
def P3080374476795519525.Spec : Prop :=
  ∀ n, P3080374476795519525.a n = A273311 n

end A273311

/-!
# A273312: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

The programs for A273312, the canonical program `A273312.P7603145436069608143` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273312 has offset 0).

The definition of A273312 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2748 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273312.P53510515356498362

`ogf((3+10x+7x^2-4x^4)/(1-x-x^2+x^3))`
-/

namespace A273312.P53510515356498362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 10, 7, 0, -4] [1, -1, -1, 1] n

end

end A273312.P53510515356498362

namespace A273312

/-- `ogf((3+10x+7x^2-4x^4)/(1-x-x^2+x^3))` -/
def P53510515356498362.Spec : Prop :=
  ∀ n, P53510515356498362.a n = A273312 n

/-- Found by the tactic `generating_function`. -/
theorem P53510515356498362.correct : P53510515356498362.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273312, Nat.add_sub_cancel, A273312.P53510515356498362.a, A273312.P7603145436069608143.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273312

/-! ## A273312.P7603145436069608143

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=3, a(1)=13, a(2)=23, a(3)=33, a(4)=39`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273312

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P7603145436069608143.Spec : Prop :=
  ∀ n, P7603145436069608143.a n = A273312 n

theorem P7603145436069608143.correct : P7603145436069608143.Spec := by
  intro n
  simp only [A273312]

end A273312

/-! ## A273312.P13157111167432625050

`∑[floor(a(n-2))]` with `a(0)=3, a(1)=10, a(2)=10, a(3)=10, a(4)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A273312.P13157111167432625050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 10, 10, 10, 6] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273312.P13157111167432625050

namespace A273312

/-- `∑[floor(a(n-2))]` -/
def P13157111167432625050.Spec : Prop :=
  ∀ n, (P13157111167432625050.a n : ℤ) = A273312 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13157111167432625050.correct : P13157111167432625050.Spec := by
  sequence_tactic Tactics.keepers_merged [A273312] [A273312.P13157111167432625050.f1, A273312.P13157111167432625050.a, A273312.P7603145436069608143.a] []

end A273312

/-! ## A273312.P13418776730253839396

`Δ[A273309(n)]`
-/

namespace A273312.P13418776730253839396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273312.P13418776730253839396

namespace A273312

/-- `Δ[A273309(n)]` -/
def P13418776730253839396.Spec : Prop :=
  ∀ n, P13418776730253839396.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13418776730253839396.correct : P13418776730253839396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P13418776730253839396.f1, A273312.P13418776730253839396.a, A273312.P7603145436069608143.a] [A273309, A273309.P8169876199379165272.a]

end A273312

/-! ## A273312.P9615825552914840405

`∑[A010726(n+T(n-1,k-1))]` with `a(0)=3`
-/

namespace A273312.P9615825552914840405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  A010726 ((n : ℤ) + SequenceMachineLib.triUpLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273312.P9615825552914840405

namespace A273312

/-- `∑[A010726(n+T(n-1,k-1))]` -/
def P9615825552914840405.Spec : Prop :=
  ∀ n, P9615825552914840405.a n = A273312 n

end A273312

/-! ## A273312.P14874167497106471097

`A273315(n)-(-1)^n`
-/

namespace A273312.P14874167497106471097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273315 n - (-1) ^ n

end

end A273312.P14874167497106471097

namespace A273312

/-- `A273315(n)-(-1)^n` -/
def P14874167497106471097.Spec : Prop :=
  ∀ n, P14874167497106471097.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14874167497106471097.correct : P14874167497106471097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P14874167497106471097.a, A273312.P7603145436069608143.a] [A273315, A273315.P9162026310776951281.a]

end A273312

/-! ## A273312.P3373266599530405058

`A005943(2*(n+1))-a(n-1)` with `a(0)=3`
-/

namespace A273312.P3373266599530405058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A005943 (2 * (n + 1)) - a (n - 1)

end

end A273312.P3373266599530405058

namespace A273312

/-- `A005943(2*(n+1))-a(n-1)` -/
def P3373266599530405058.Spec : Prop :=
  ∀ n, P3373266599530405058.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3373266599530405058.correct : P3373266599530405058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P3373266599530405058.a, A273312.P7603145436069608143.a] [A005943, A005943.P11284135039896815669.a]

end A273312

/-! ## A273312.P17237133357629766593

`A273309(n+1)-A273309(n)`
-/

namespace A273312.P17237133357629766593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273309 (n + 1) - A273309 n

end

end A273312.P17237133357629766593

namespace A273312

/-- `A273309(n+1)-A273309(n)` -/
def P17237133357629766593.Spec : Prop :=
  ∀ n, P17237133357629766593.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17237133357629766593.correct : P17237133357629766593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P17237133357629766593.a, A273312.P7603145436069608143.a] [A273309, A273309.P8169876199379165272.a]

end A273312

/-! ## A273312.P6046501549204863259

`Δ[A211623(n)+A116728(n+1)]`
-/

namespace A273312.P6046501549204863259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211623 n + A116728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273312.P6046501549204863259

namespace A273312

/-- `Δ[A211623(n)+A116728(n+1)]` -/
def P6046501549204863259.Spec : Prop :=
  ∀ n, P6046501549204863259.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6046501549204863259.correct : P6046501549204863259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P6046501549204863259.f1, A273312.P6046501549204863259.a, A273312.P7603145436069608143.a] [A116728, A116728.P8573362658644240194.a, A211623, A211623.P17830369151984547661.a]

end A273312

/-! ## A273312.P8581236894970273027

`A017101(n)+A017137(n)%A047461(n+1)`
-/

namespace A273312.P8581236894970273027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017101 n + Int.tmod (A017137 n) (A047461 (n + 1))

end

end A273312.P8581236894970273027

namespace A273312

/-- `A017101(n)+A017137(n)%A047461(n+1)` -/
def P8581236894970273027.Spec : Prop :=
  ∀ n, P8581236894970273027.a n = A273312 n

end A273312

/-! ## A273312.P18119082181155227102

`Δ[A273405(n)-(2%(n+1))²]`
-/

namespace A273312.P18119082181155227102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273405 n - (((2 % (n + 1)) ^ 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273312.P18119082181155227102

namespace A273312

/-- `Δ[A273405(n)-(2%(n+1))²]` -/
def P18119082181155227102.Spec : Prop :=
  ∀ n, P18119082181155227102.a n = A273312 n

end A273312

/-! ## A273312.P13061222317961105323

`A004277(A158478(n)+4*n+1)+1`
-/

namespace A273312.P13061222317961105323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A158478 n + (4 * n + 1 : ℤ)).toNat + 1

end

end A273312.P13061222317961105323

namespace A273312

/-- `A004277(A158478(n)+4*n+1)+1` -/
def P13061222317961105323.Spec : Prop :=
  ∀ n, P13061222317961105323.a n = A273312 n

end A273312

/-! ## A273312.P8799694370632554683

`A005408(A158478(n)+A016813(n))`
-/

namespace A273312.P8799694370632554683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A158478 n + A016813 n).toNat

end

end A273312.P8799694370632554683

namespace A273312

/-- `A005408(A158478(n)+A016813(n))` -/
def P8799694370632554683.Spec : Prop :=
  ∀ n, P8799694370632554683.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8799694370632554683.correct : P8799694370632554683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P8799694370632554683.a, A273312.P7603145436069608143.a] [A005408, A005408.P17437947328870227736.a, A016813, A016813.P15626904835145642280.a, A158478, A158478.P14224120277923389740.a]

end A273312

/-! ## A273312.P12672955040715060875

`A004273(A158478(n)+A016825(n))`
-/

namespace A273312.P12672955040715060875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A158478 n + A016825 n).toNat

end

end A273312.P12672955040715060875

namespace A273312

/-- `A004273(A158478(n)+A016825(n))` -/
def P12672955040715060875.Spec : Prop :=
  ∀ n, P12672955040715060875.a n = A273312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12672955040715060875.correct : P12672955040715060875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273312] [A273312.P12672955040715060875.a, A273312.P7603145436069608143.a] [A004273, A004273.P9524693812682207658.a, A016825, A016825.P4712696052905976233.a, A158478, A158478.P14224120277923389740.a]

end A273312

/-!
# A273313: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A273313, the canonical program `A273313.P15542650037905279331` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273313 has offset 0).

The definition of A273313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273313.P17049016211762525583

`ogf((1-2x+20x^2-8x^3-32x^4)/(1-7x+14x^2-8x^3))`
-/

namespace A273313.P17049016211762525583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 20, -8, -32] [1, -7, 14, -8] n

end

end A273313.P17049016211762525583

namespace A273313

/-- `ogf((1-2x+20x^2-8x^3-32x^4)/(1-7x+14x^2-8x^3))` -/
def P17049016211762525583.Spec : Prop :=
  ∀ n, P17049016211762525583.a n = A273313 n

/-- Found by the tactic `generating_function`. -/
theorem P17049016211762525583.correct : P17049016211762525583.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273313, Nat.add_sub_cancel, A273313.P17049016211762525583.a, A273313.P15542650037905279331.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273313

/-! ## A273313.P15542650037905279331

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=5, a(2)=41, a(3)=217, a(4)=953`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273313

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P15542650037905279331.Spec : Prop :=
  ∀ n, P15542650037905279331.a n = A273313 n

theorem P15542650037905279331.correct : P15542650037905279331.Spec := by
  intro n
  simp only [A273313]

end A273313

/-! ## A273313.P6387177290524517392

`or(1, A271092(n))`
-/

namespace A273313.P6387177290524517392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A271092 n)

end

end A273313.P6387177290524517392

namespace A273313

/-- `or(1, A271092(n))` -/
def P6387177290524517392.Spec : Prop :=
  ∀ n, P6387177290524517392.a n = A273313 n

end A273313

/-! ## A273313.P4746209946504195356

`or(1, A273310(n))`
-/

namespace A273313.P4746209946504195356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273310 n)

end

end A273313.P4746209946504195356

namespace A273313

/-- `or(1, A273310(n))` -/
def P4746209946504195356.Spec : Prop :=
  ∀ n, P4746209946504195356.a n = A273313 n

end A273313

/-! ## A273313.P4071120082698755272

`or(1, A273418(n))`
-/

namespace A273313.P4071120082698755272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273418 n)

end

end A273313.P4071120082698755272

namespace A273313

/-- `or(1, A273418(n))` -/
def P4071120082698755272.Spec : Prop :=
  ∀ n, P4071120082698755272.a n = A273313 n

end A273313

/-! ## A273313.P16098674700443749901

`A273310(n)+A057427(n)`
-/

namespace A273313.P16098674700443749901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + A057427 n

end

end A273313.P16098674700443749901

namespace A273313

/-- `A273310(n)+A057427(n)` -/
def P16098674700443749901.Spec : Prop :=
  ∀ n, P16098674700443749901.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16098674700443749901.correct : P16098674700443749901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P16098674700443749901.a, A273313.P15542650037905279331.a] [A057427, A057427.P17645173493419391152.a, A273310, A273310.P7831146037449978620.a]

end A273313

/-! ## A273313.P9241109845527902489

`A273418(n)+A063524(n)`
-/

namespace A273313.P9241109845527902489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273418 n + A063524 n

end

end A273313.P9241109845527902489

namespace A273313

/-- `A273418(n)+A063524(n)` -/
def P9241109845527902489.Spec : Prop :=
  ∀ n, P9241109845527902489.a n = A273313 n

end A273313

/-! ## A273313.P4658378029624716457

`A271092(n)+A157928(n)`
-/

namespace A273313.P4658378029624716457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271092 n + A157928 n

end

end A273313.P4658378029624716457

namespace A273313

/-- `A271092(n)+A157928(n)` -/
def P4658378029624716457.Spec : Prop :=
  ∀ n, P4658378029624716457.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4658378029624716457.correct : P4658378029624716457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P4658378029624716457.a, A273313.P15542650037905279331.a] [A157928, A157928.P16800723605722859619.a, A271092, A271092.P17829346138673400981.a]

end A273313

/-! ## A273313.P17124229583177098569

`A273310(n)-A057428(n)`
-/

namespace A273313.P17124229583177098569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n - A057428 n

end

end A273313.P17124229583177098569

namespace A273313

/-- `A273310(n)-A057428(n)` -/
def P17124229583177098569.Spec : Prop :=
  ∀ n, P17124229583177098569.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17124229583177098569.correct : P17124229583177098569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P17124229583177098569.a, A273313.P15542650037905279331.a] [A057428, A057428.P8574537373872850588.a, A273310, A273310.P7831146037449978620.a]

end A273313

/-! ## A273313.P8025069268781611982

`A273418(n)-A159075(n)`
-/

namespace A273313.P8025069268781611982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273418 n - A159075 n

end

end A273313.P8025069268781611982

namespace A273313

/-- `A273418(n)-A159075(n)` -/
def P8025069268781611982.Spec : Prop :=
  ∀ n, P8025069268781611982.a n = A273313 n

end A273313

/-! ## A273313.P8511554574391125611

`A273310(n)+A157928(n+1)`
-/

namespace A273313.P8511554574391125611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + A157928 (n + 1)

end

end A273313.P8511554574391125611

namespace A273313

/-- `A273310(n)+A157928(n+1)` -/
def P8511554574391125611.Spec : Prop :=
  ∀ n, P8511554574391125611.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8511554574391125611.correct : P8511554574391125611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P8511554574391125611.a, A273313.P15542650037905279331.a] [A157928, A157928.P16800723605722859619.a, A273310, A273310.P7831146037449978620.a]

end A273313

/-! ## A273313.P10288799890353979168

`A273310(n)+1-A000007(n)`
-/

namespace A273313.P10288799890353979168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + (1 - A000007 n)

end

end A273313.P10288799890353979168

namespace A273313

/-- `A273310(n)+1-A000007(n)` -/
def P10288799890353979168.Spec : Prop :=
  ∀ n, P10288799890353979168.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10288799890353979168.correct : P10288799890353979168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P10288799890353979168.a, A273313.P15542650037905279331.a] [A000007, A000007.P6599383543502402472.a, A273310, A273310.P7831146037449978620.a]

end A273313

/-! ## A273313.P11329527784804274229

`A273310(n)+A019426(2*n)`
-/

namespace A273313.P11329527784804274229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + A019426 (2 * n)

end

end A273313.P11329527784804274229

namespace A273313

/-- `A273310(n)+A019426(2*n)` -/
def P11329527784804274229.Spec : Prop :=
  ∀ n, P11329527784804274229.a n = A273313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11329527784804274229.correct : P11329527784804274229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273313] [A273313.P11329527784804274229.a, A273313.P15542650037905279331.a] [A019426, A019426.P5184335410156883328.a, A273310, A273310.P7831146037449978620.a]

end A273313

/-! ## A273313.P887100390716109592

`A273310(n)+char[A038722(n+1)]`
-/

namespace A273313.P887100390716109592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A273313.P887100390716109592

namespace A273313

/-- `A273310(n)+char[A038722(n+1)]` -/
def P887100390716109592.Spec : Prop :=
  ∀ n, P887100390716109592.a n = A273313 n

end A273313

/-! ## A273313.P11905381755215170191

`A273310(n)+A001221(A000015(n+1))`
-/

namespace A273313.P11905381755215170191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + A001221 (A000015 (n + 1)).toNat

end

end A273313.P11905381755215170191

namespace A273313

/-- `A273310(n)+A001221(A000015(n+1))` -/
def P11905381755215170191.Spec : Prop :=
  ∀ n, P11905381755215170191.a n = A273313 n

end A273313

/-! ## A273313.P14080710547035686402

`A271092(n)+A057427(n-A057427(n))`
-/

namespace A273313.P14080710547035686402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271092 n + A057427 ((n : ℤ) - A057427 n).toNat

end

end A273313.P14080710547035686402

namespace A273313

/-- `A271092(n)+A057427(n-A057427(n))` -/
def P14080710547035686402.Spec : Prop :=
  ∀ n, P14080710547035686402.a n = A273313 n

end A273313

/-! ## A273313.P1613822761581680455

`A271092(n)+A057427(n²-n)`
-/

namespace A273313.P1613822761581680455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271092 n + A057427 (n ^ 2 - n)

end

end A273313.P1613822761581680455

namespace A273313

/-- `A271092(n)+A057427(n²-n)` -/
def P1613822761581680455.Spec : Prop :=
  ∀ n, P1613822761581680455.a n = A273313 n

end A273313

/-!
# A273314: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A273314, the canonical program `A273314.P3518847398812258515` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273314 has offset 0).

The definition of A273314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273314.P9011606153144658361

`ogf((1+2x+5x^2+4x^3-4x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A273314.P9011606153144658361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 5, 4, -4] [1, -4, 6, -4, 1] n

end

end A273314.P9011606153144658361

namespace A273314

/-- `ogf((1+2x+5x^2+4x^3-4x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P9011606153144658361.Spec : Prop :=
  ∀ n, P9011606153144658361.a n = A273314 n

/-- Found by the tactic `generating_function`. -/
theorem P9011606153144658361.correct : P9011606153144658361.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273314, Nat.add_sub_cancel, A273314.P9011606153144658361.a, A273314.P3518847398812258515.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273314

/-! ## A273314.P3518847398812258515

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=23, a(3)=64, a(4)=137`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273314

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P3518847398812258515.Spec : Prop :=
  ∀ n, P3518847398812258515.a n = A273314 n

theorem P3518847398812258515.correct : P3518847398812258515.Spec := by
  intro n
  simp only [A273314]

end A273314

/-! ## A273314.P18179603702631506904

`∑[∑[a(n-1)+8]]` with `a(0)=1, a(1)=4, a(2)=12, a(3)=24`
-/

namespace A273314.P18179603702631506904
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 12, 24] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273314.P18179603702631506904

namespace A273314

/-- `∑[∑[a(n-1)+8]]` -/
def P18179603702631506904.Spec : Prop :=
  ∀ n, (P18179603702631506904.a n : ℤ) = A273314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18179603702631506904.correct : P18179603702631506904.Spec := by
  sequence_tactic Tactics.keepers_merged [A273314] [A273314.P18179603702631506904.f2, A273314.P18179603702631506904.f1, A273314.P18179603702631506904.a, A273314.P3518847398812258515.a] []

end A273314

/-! ## A273314.P15033909388174636225

`∑[(2*n+1)²]-record[lcm(4, n)]`
-/

namespace A273314.P15033909388174636225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ)

end

end A273314.P15033909388174636225

namespace A273314

/-- `∑[(2*n+1)²]-record[lcm(4, n)]` -/
def P15033909388174636225.Spec : Prop :=
  ∀ n, P15033909388174636225.a n = A273314 n

end A273314

/-! ## A273314.P1321799486033279168

`a(n-1)+(2*n+1)²-8` with `a(0)=1, a(1)=6`
-/

namespace A273314.P1321799486033279168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) + ((2 * n + 1) ^ 2 : ℤ) - 8

end

end A273314.P1321799486033279168

namespace A273314

/-- `a(n-1)+(2*n+1)²-8` -/
def P1321799486033279168.Spec : Prop :=
  ∀ n, P1321799486033279168.a n = A273314 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1321799486033279168.correct : P1321799486033279168.Spec := by
  sequence_tactic Tactics.keepers_merged [A273314] [A273314.P1321799486033279168.a, A273314.P3518847398812258515.a] []

end A273314

/-! ## A273314.P5657201359532026642

`∑[(2*n+1)²]-record[and(n, -and(4, n))]`
-/

namespace A273314.P5657201359532026642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(Nat.land 4 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A273314.P5657201359532026642

namespace A273314

/-- `∑[(2*n+1)²]-record[and(n, -and(4, n))]` -/
def P5657201359532026642.Spec : Prop :=
  ∀ n, P5657201359532026642.a n = A273314 n

end A273314

/-! ## A273314.P4361452685667936647

`A166147(n)+a(n-1)` with `a(0)=1, a(1)=6`
-/

namespace A273314.P4361452685667936647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  A166147 n + a (n - 1)

end

end A273314.P4361452685667936647

namespace A273314

/-- `A166147(n)+a(n-1)` -/
def P4361452685667936647.Spec : Prop :=
  ∀ n, P4361452685667936647.a n = A273314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4361452685667936647.correct : P4361452685667936647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273314] [A273314.P4361452685667936647.a, A273314.P3518847398812258515.a] [A166147, A166147.P8240369530521258348.a]

end A273314

/-! ## A273314.P1797231095145289197

`C(2*n+3, 3)-record[4*A006257(n)]`
-/

namespace A273314.P1797231095145289197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 3) 3 : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273314.P1797231095145289197

namespace A273314

/-- `C(2*n+3, 3)-record[4*A006257(n)]` -/
def P1797231095145289197.Spec : Prop :=
  ∀ n, P1797231095145289197.a n = A273314 n

end A273314

/-! ## A273314.P9280530388851312173

`∑[A004280(n+1)²]+A004273(n)²`
-/

namespace A273314.P9280530388851312173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A004273 n ^ 2

end

end A273314.P9280530388851312173

namespace A273314

/-- `∑[A004280(n+1)²]+A004273(n)²` -/
def P9280530388851312173.Spec : Prop :=
  ∀ n, P9280530388851312173.a n = A273314 n

end A273314

/-! ## A273314.P12337131945147574992

`A000447(n+1)-2*A004275(2*n)`
-/

namespace A273314.P12337131945147574992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (n + 1) - 2 * A004275 (2 * n)

end

end A273314.P12337131945147574992

namespace A273314

/-- `A000447(n+1)-2*A004275(2*n)` -/
def P12337131945147574992.Spec : Prop :=
  ∀ n, P12337131945147574992.a n = A273314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12337131945147574992.correct : P12337131945147574992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273314] [A273314.P12337131945147574992.a, A273314.P3518847398812258515.a] [A000447, A000447.P17250821094733215500.a, A004275, A004275.P15310428355396401406.a]

end A273314

/-! ## A273314.P4616989859006108735

`A000292(2*n+1)-2*A004275(2*n)`
-/

namespace A273314.P4616989859006108735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (2 * n + 1) - 2 * A004275 (2 * n)

end

end A273314.P4616989859006108735

namespace A273314

/-- `A000292(2*n+1)-2*A004275(2*n)` -/
def P4616989859006108735.Spec : Prop :=
  ∀ n, P4616989859006108735.a n = A273314 n

end A273314

/-! ## A273314.P12504250918909667993

`∑[or(1, A273309(n))]`
-/

namespace A273314.P12504250918909667993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273309 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273314.P12504250918909667993

namespace A273314

/-- `∑[or(1, A273309(n))]` -/
def P12504250918909667993.Spec : Prop :=
  ∀ n, P12504250918909667993.a n = A273314 n

end A273314

/-! ## A273314.P4064635144356258597

`∑[A273309(n)+A000035(n)]`
-/

namespace A273314.P4064635144356258597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273309 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273314.P4064635144356258597

namespace A273314

/-- `∑[A273309(n)+A000035(n)]` -/
def P4064635144356258597.Spec : Prop :=
  ∀ n, P4064635144356258597.a n = A273314 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4064635144356258597.correct : P4064635144356258597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273314] [A273314.P4064635144356258597.f1, A273314.P4064635144356258597.a, A273314.P3518847398812258515.a] [A000035, A000035.P2023072528413494694.a, A273309, A273309.P8169876199379165272.a]

end A273314

/-! ## A273314.P8961158490700394713

`A273311(n)+A110654(n)`
-/

namespace A273314.P8961158490700394713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273311 n + A110654 n

end

end A273314.P8961158490700394713

namespace A273314

/-- `A273311(n)+A110654(n)` -/
def P8961158490700394713.Spec : Prop :=
  ∀ n, P8961158490700394713.a n = A273314 n

end A273314

/-! ## A273314.P12407830387894021546

`A000292(2*n+1)-A058992(A058992(2*(n+1)))`
-/

namespace A273314.P12407830387894021546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (2 * n + 1) - A058992 (A058992 (2 * (n + 1))).toNat

end

end A273314.P12407830387894021546

namespace A273314

/-- `A000292(2*n+1)-A058992(A058992(2*(n+1)))` -/
def P12407830387894021546.Spec : Prop :=
  ∀ n, P12407830387894021546.a n = A273314 n

end A273314

/-! ## A273314.P187745658633120826

`∑[4*A004275(∑[n])+1]`
-/

namespace A273314.P187745658633120826
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004275 (∑ j ∈ Finset.range (n + 1), f2 j) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273314.P187745658633120826

namespace A273314

/-- `∑[4*A004275(∑[n])+1]` -/
def P187745658633120826.Spec : Prop :=
  ∀ n, P187745658633120826.a n = A273314 n

end A273314

/-! ## A273314.P9712112492736538207

`∑[4*record[2*n/A004736(n+1)]+1]`
-/

namespace A273314.P9712112492736538207
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (A004736 (n + 1) : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273314.P9712112492736538207

namespace A273314

/-- `∑[4*record[2*n/A004736(n+1)]+1]` -/
def P9712112492736538207.Spec : Prop :=
  ∀ n, P9712112492736538207.a n = (A273314 n : ℚ)

end A273314

/-!
# A273315: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 643", based on the 5-celled von Neumann neighborhood.

The programs for A273315, the canonical program `A273315.P9162026310776951281` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273315 has offset 0).

The definition of A273315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273315.P9162026310776951281

`ogf((4+4x+4x^2-4x^3)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273315

/-- `ogf((4+4x+4x^2-4x^3)/(1-2x+x^2))` -/
def P9162026310776951281.Spec : Prop :=
  ∀ n, P9162026310776951281.a n = A273315 n

theorem P9162026310776951281.correct : P9162026310776951281.Spec := by
  intro n
  simp only [A273315]

end A273315

/-!
# A273316: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 645", based on the 5-celled von Neumann neighborhood.

The programs for A273316, the canonical program `A273316.P233706607829265150` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273316 has offset 0).

The definition of A273316 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273316.P233706607829265150

`ogf((1+5x+3x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273316

/-- `ogf((1+5x+3x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P233706607829265150.Spec : Prop :=
  ∀ n, P233706607829265150.a n = A273316 n

theorem P233706607829265150.correct : P233706607829265150.Spec := by
  intro n
  simp only [A273316]

end A273316

/-! ## A273316.P4193951680918840200

`(4*n^3+12*n²+8*n+3)/3`
-/

namespace A273316.P4193951680918840200
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * n ^ 3 + 12 * n ^ 2 + 8 * n + 3 : ℚ) / 3

end

end A273316.P4193951680918840200

namespace A273316

/-- `(4*n^3+12*n²+8*n+3)/3` -/
def P4193951680918840200.Spec : Prop :=
  ∀ n, P4193951680918840200.a n = (A273316 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4193951680918840200.correct : P4193951680918840200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P4193951680918840200.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P698485891696351456

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=9, a(2)=33, a(3)=81`
-/

namespace A273316.P698485891696351456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 33, 81] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A273316.P698485891696351456

namespace A273316

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P698485891696351456.Spec : Prop :=
  ∀ n, P698485891696351456.a n = A273316 n

/-- Found by the tactic `generating_function`. -/
theorem P698485891696351456.correct : P698485891696351456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P698485891696351456.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P16867364665830560234

`or(1, ∑[∑[8*n]])`
-/

namespace A273316.P16867364665830560234
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273316.P16867364665830560234

namespace A273316

/-- `or(1, ∑[∑[8*n]])` -/
def P16867364665830560234.Spec : Prop :=
  ∀ n, (P16867364665830560234.a n : ℤ) = A273316 n

end A273316

/-! ## A273316.P6759419372943456738

`xor(1, ∑[∑[8*n]])`
-/

namespace A273316.P6759419372943456738
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273316.P6759419372943456738

namespace A273316

/-- `xor(1, ∑[∑[8*n]])` -/
def P6759419372943456738.Spec : Prop :=
  ∀ n, (P6759419372943456738.a n : ℤ) = A273316 n

end A273316

/-! ## A273316.P6680401181115059632

`8*C(n+2, 3)+1`
-/

namespace A273316.P6680401181115059632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (n + 2) 3 + 1

end

end A273316.P6680401181115059632

namespace A273316

/-- `8*C(n+2, 3)+1` -/
def P6680401181115059632.Spec : Prop :=
  ∀ n, (P6680401181115059632.a n : ℤ) = A273316 n

/-- Found by the tactic `generating_function`. -/
theorem P6680401181115059632.correct : P6680401181115059632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P6680401181115059632.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P9035623340483760403

`abs(∑[record[xor(1, n)²]]-n)`
-/

namespace A273316.P9035623340483760403
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)|

end

end A273316.P9035623340483760403

namespace A273316

/-- `abs(∑[record[xor(1, n)²]]-n)` -/
def P9035623340483760403.Spec : Prop :=
  ∀ n, P9035623340483760403.a n = A273316 n

end A273316

/-! ## A273316.P13229974721848170077

`∑[record[xor(-n², (-1)^n)]]`
-/

namespace A273316.P13229974721848170077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(n ^ 2 : ℤ)) ((-1) ^ n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P13229974721848170077

namespace A273316

/-- `∑[record[xor(-n², (-1)^n)]]` -/
def P13229974721848170077.Spec : Prop :=
  ∀ n, P13229974721848170077.a n = A273316 n

end A273316

/-! ## A273316.P13079902184463270631

`∑[record[ogf((1+3x)/(1+3x+3x^2+x^3))]]`
-/

namespace A273316.P13079902184463270631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 3, 3, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P13079902184463270631

namespace A273316

/-- `∑[record[ogf((1+3x)/(1+3x+3x^2+x^3))]]` -/
def P13079902184463270631.Spec : Prop :=
  ∀ n, P13079902184463270631.a n = A273316 n

end A273316

/-! ## A273316.P6299433032103623410

`∑[∑[a(n-1)+8]]` with `a(0)=1, a(1)=7, a(2)=16`
-/

namespace A273316.P6299433032103623410
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 16] fun n f2 =>
  f2 (n - 1) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P6299433032103623410

namespace A273316

/-- `∑[∑[a(n-1)+8]]` -/
def P6299433032103623410.Spec : Prop :=
  ∀ n, (P6299433032103623410.a n : ℤ) = A273316 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6299433032103623410.correct : P6299433032103623410.Spec := by
  sequence_tactic Tactics.offset_window_closers [A273316] [A273316.P6299433032103623410.f2, A273316.P6299433032103623410.f1, A273316.P6299433032103623410.a, A273316.P233706607829265150.a] []

end A273316

/-! ## A273316.P11360013361047534688

`a(n-2)+8*n²` with `a(0)=1, a(1)=9`
-/

namespace A273316.P11360013361047534688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  a (n - 2) + 8 * n ^ 2

end

end A273316.P11360013361047534688

namespace A273316

/-- `a(n-2)+8*n²` -/
def P11360013361047534688.Spec : Prop :=
  ∀ n, (P11360013361047534688.a n : ℤ) = A273316 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11360013361047534688.correct : P11360013361047534688.Spec := by
  sequence_tactic Tactics.keepers_merged [A273316] [A273316.P11360013361047534688.a, A273316.P233706607829265150.a] []

end A273316

/-! ## A273316.P607720264414863962

`1-∑[∑[a(n-1)-8]]` with `a(0)=0`
-/

namespace A273316.P607720264414863962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P607720264414863962

namespace A273316

/-- `1-∑[∑[a(n-1)-8]]` -/
def P607720264414863962.Spec : Prop :=
  ∀ n, P607720264414863962.a n = A273316 n

/-- Found by the tactic `keepers_merged`. -/
theorem P607720264414863962.correct : P607720264414863962.Spec := by
  sequence_tactic Tactics.keepers_merged [A273316] [A273316.P607720264414863962.f2, A273316.P607720264414863962.f1, A273316.P607720264414863962.a, A273316.P233706607829265150.a] []

end A273316

/-! ## A273316.P3175366760444390400

`∑[∑[ogf((1+5x+3x^2-x^3)/(1-2x+x^2))]]`
-/

namespace A273316.P3175366760444390400
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 3, -1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P3175366760444390400

namespace A273316

/-- `∑[∑[ogf((1+5x+3x^2-x^3)/(1-2x+x^2))]]` -/
def P3175366760444390400.Spec : Prop :=
  ∀ n, P3175366760444390400.a n = A273316 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3175366760444390400.correct : P3175366760444390400.Spec := by
  sequence_tactic Tactics.keepers_merged [A273316] [A273316.P3175366760444390400.f2, A273316.P3175366760444390400.f1, A273316.P3175366760444390400.a, A273316.P233706607829265150.a] []

end A273316

/-! ## A273316.P5067284384117773284

`a(n-1)+Δ[n²]²-1` with `a(0)=1`
-/

namespace A273316.P5067284384117773284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 - 1

end

end A273316.P5067284384117773284

namespace A273316

/-- `a(n-1)+Δ[n²]²-1` -/
def P5067284384117773284.Spec : Prop :=
  ∀ n, P5067284384117773284.a n = A273316 n

/-- Found by the tactic `generating_function`. -/
theorem P5067284384117773284.correct : P5067284384117773284.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P5067284384117773284.f1, A273316.P5067284384117773284.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P1433477282302631553

`floor(a(n-1)+4*n*(n+1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A273316.P1433477282302631553
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 4 * n * (n + 1)

end

end A273316.P1433477282302631553

namespace A273316

/-- `floor(a(n-1)+4*n*(n+1))` -/
def P1433477282302631553.Spec : Prop :=
  ∀ n, (P1433477282302631553.a n : ℤ) = A273316 n

/-- Found by the tactic `generating_function`. -/
theorem P1433477282302631553.correct : P1433477282302631553.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P1433477282302631553.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P16823273604813550341

`4*(a(n-1)/4+n*(n+1))` with `a(0)=1`
-/

namespace A273316.P16823273604813550341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * (a (n - 1) / 4 + (n * (n + 1) : ℚ))

end

end A273316.P16823273604813550341

namespace A273316

/-- `4*(a(n-1)/4+n*(n+1))` -/
def P16823273604813550341.Spec : Prop :=
  ∀ n, P16823273604813550341.a n = (A273316 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16823273604813550341.correct : P16823273604813550341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P16823273604813550341.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P15455312675871798699

`floor((n+1+n)²+a(n-1)-1)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A273316.P15455312675871798699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1 + n) ^ 2 : ℤ) + (a (n - 1) - 1)

end

end A273316.P15455312675871798699

namespace A273316

/-- `floor((n+1+n)²+a(n-1)-1)` -/
def P15455312675871798699.Spec : Prop :=
  ∀ n, P15455312675871798699.a n = A273316 n

/-- Found by the tactic `generating_function`. -/
theorem P15455312675871798699.correct : P15455312675871798699.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273316, Nat.add_sub_cancel, A273316.P15455312675871798699.a, A273316.P233706607829265150.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273316

/-! ## A273316.P15017496472231829048

`A213845(n+1)%A131464(n+1)`
-/

namespace A273316.P15017496472231829048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213845 (n + 1)) (A131464 (n + 1))

end

end A273316.P15017496472231829048

namespace A273316

/-- `A213845(n+1)%A131464(n+1)` -/
def P15017496472231829048.Spec : Prop :=
  ∀ n, P15017496472231829048.a n = A273316 n

end A273316

/-! ## A273316.P14588362126143491043

`∑[∑[A336705(2*n)]]`
-/

namespace A273316.P14588362126143491043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336705 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273316.P14588362126143491043

namespace A273316

/-- `∑[∑[A336705(2*n)]]` -/
def P14588362126143491043.Spec : Prop :=
  ∀ n, P14588362126143491043.a n = A273316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14588362126143491043.correct : P14588362126143491043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273316] [A273316.P14588362126143491043.f2, A273316.P14588362126143491043.f1, A273316.P14588362126143491043.a, A273316.P233706607829265150.a] [A336705, A336705.P9449591139332398669.a]

end A273316

/-! ## A273316.P1641692849292994203

`A064843(2*(n+1))`
-/

namespace A273316.P1641692849292994203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064843 (2 * (n + 1))

end

end A273316.P1641692849292994203

namespace A273316

/-- `A064843(2*(n+1))` -/
def P1641692849292994203.Spec : Prop :=
  ∀ n, P1641692849292994203.a n = A273316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1641692849292994203.correct : P1641692849292994203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273316] [A273316.P1641692849292994203.a, A273316.P233706607829265150.a] [A064843, A064843.P1542976873437180701.a]

end A273316

/-!
# A273319: a(n) = ((2*n+1)^(n+1) + (-1)^n)/(n+1)^2.

The programs for A273319, the canonical program `A273319.P12900120918908300898` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273319 has offset 0).

The definition of A273319 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273319.P11937445410219507913

`∑{#}[n, (-1)^(n-#)*2^(#+1)*(n+1)^(#-1)*C(n+1, n-#)]`
-/

namespace A273319.P11937445410219507913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (2 ^ (k + 1) : ℚ) * (n + 1 : ℚ) ^ ((k : ℤ) - 1 : ℤ) * (Nat.choose (n + 1) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A273319.P11937445410219507913

namespace A273319

/-- `∑{#}[n, (-1)^(n-#)*2^(#+1)*(n+1)^(#-1)*C(n+1, n-#)]` -/
def P11937445410219507913.Spec : Prop :=
  ∀ n, P11937445410219507913.a n = (A273319 n : ℚ)

end A273319

/-! ## A273319.P12900120918908300898

`((2*n+1)^(n+1)+(-1)^n)/(n+1)²`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273319

/-- `((2*n+1)^(n+1)+(-1)^n)/(n+1)²` -/
def P12900120918908300898.Spec : Prop :=
  ∀ n, P12900120918908300898.a n = (A273319 n : ℚ)

end A273319

/-!
# A273320: G.f. A(x) satisfies: A(x)^2 - 2*A(x)^3 = -A(-x^2).

The programs for A273320, there is no canonical definition to state claims against.
-/

/-! ## A273320.P2557949509981884534

`A209081(A149343(n))`
-/

namespace A273320.P2557949509981884534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209081 (A149343 n).toNat

end

end A273320.P2557949509981884534

/-! ## A273320.P950847047661608243

`A187186(A149973(n+1))`
-/

namespace A273320.P950847047661608243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187186 (A149973 (n + 1)).toNat

end

end A273320.P950847047661608243

/-! ## A273320.P10678614997800685290

`A369489(n)+A369461(A369485(n))`
-/

namespace A273320.P10678614997800685290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369489 n + A369461 (A369485 n).toNat

end

end A273320.P10678614997800685290

/-!
# A273321: Wiener index of graph of b.c.c. unit cells in a line = Sum of distances in a b.c.c. row graph.

The programs for A273321, the canonical program `A273321.P13151398585970775755` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273321 has offset 1).

The definition of A273321 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273321.P647961387538987538

`ogf((64-50x+48x^2-12x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A273321.P647961387538987538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [64, -50, 48, -12] [1, -4, 6, -4, 1] n

end

end A273321.P647961387538987538

namespace A273321

/-- `ogf((64-50x+48x^2-12x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P647961387538987538.Spec : Prop :=
  ∀ n, P647961387538987538.a n = A273321 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P647961387538987538.correct : P647961387538987538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273321, Nat.add_sub_cancel, A273321.P647961387538987538.a, A273321.P13151398585970775755.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273321

/-! ## A273321.P1195414414841167633

`25/3*(n+1)^3+20*(n+1)²+71/3*(n+1)+12`
-/

namespace A273321.P1195414414841167633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (25 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) + (20 * (n + 1) ^ 2 : ℚ) + (71 : ℚ) / 3 * (n + 1 : ℚ) + 12

end

end A273321.P1195414414841167633

namespace A273321

/-- `25/3*(n+1)^3+20*(n+1)²+71/3*(n+1)+12` -/
def P1195414414841167633.Spec : Prop :=
  ∀ n, P1195414414841167633.a n = (A273321 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1195414414841167633.correct : P1195414414841167633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A273321, Nat.add_sub_cancel, A273321.P1195414414841167633.a, A273321.P13151398585970775755.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A273321, Nat.add_sub_cancel, A273321.P1195414414841167633.a, A273321.P13151398585970775755.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A273321

/-! ## A273321.P13151398585970775755

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=64, a(1)=206, a(2)=488, a(3)=960`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273321

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13151398585970775755.Spec : Prop :=
  ∀ n, P13151398585970775755.a n = A273321 (n + 1)

theorem P13151398585970775755.correct : P13151398585970775755.Spec := by
  intro n
  simp only [A273321, Nat.add_sub_cancel]

end A273321

/-!
# A273322: Wiener index of graphs of f.c.c. unit cells in a line = Sum of distances in face-centered cubic grid unit cells connected in a row.

The programs for A273322, the canonical program `A273322.P7165609310493147010` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273322 has offset 1).

The definition of A273322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273322.P10109002591505868701

`ogf((150-64x+92x^2-16x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A273322.P10109002591505868701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [150, -64, 92, -16] [1, -4, 6, -4, 1] n

end

end A273322.P10109002591505868701

namespace A273322

/-- `ogf((150-64x+92x^2-16x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P10109002591505868701.Spec : Prop :=
  ∀ n, P10109002591505868701.a n = A273322 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10109002591505868701.correct : P10109002591505868701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273322, Nat.add_sub_cancel, A273322.P10109002591505868701.a, A273322.P7165609310493147010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273322

/-! ## A273322.P7165609310493147010

`27*(n+1)^3+45*(n+1)²+62*(n+1)+16`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273322

/-- `27*(n+1)^3+45*(n+1)²+62*(n+1)+16` -/
def P7165609310493147010.Spec : Prop :=
  ∀ n, (P7165609310493147010.a n : ℤ) = A273322 (n + 1)

theorem P7165609310493147010.correct : P7165609310493147010.Spec := by
  intro n
  simp only [A273322, Nat.add_sub_cancel]

end A273322

/-!
# A273324: Integers m such that m^2 + 3 is the sum of 4 but no fewer nonzero squares.

The programs for A273324, the canonical program `A273324.P15973917214182213865` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273324 has offset 1).

The definition of A273324 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A278491, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A273324.P15628426980454434048

`ogf((2+3x+x^2+4x^3+x^4+3x^5+2x^6)/(1-x-x^6+x^7))`
-/

namespace A273324.P15628426980454434048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, 1, 4, 1, 3, 2] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A273324.P15628426980454434048

namespace A273324

/-- `ogf((2+3x+x^2+4x^3+x^4+3x^5+2x^6)/(1-x-x^6+x^7))` -/
def P15628426980454434048.Spec : Prop :=
  ∀ n, P15628426980454434048.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P15973917214182213865

`A000196(1+A278491(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A273324

/-- `A000196(1+A278491(n+1))` -/
def P15973917214182213865.Spec : Prop :=
  ∀ n, P15973917214182213865.a n = A273324 (n + 1)

theorem P15973917214182213865.correct : P15973917214182213865.Spec := by
  intro n
  simp only [A273324, Nat.add_sub_cancel]

end A273324

/-! ## A273324.P11441205994710050702

`∑[4-a(n-3)%4]` with `a(0)=2, a(1)=3, a(2)=1, a(3)=4`
-/

namespace A273324.P11441205994710050702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1, 4] fun n f1 =>
  4 - Int.tmod (f1 (n - 3)) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273324.P11441205994710050702

namespace A273324

/-- `∑[4-a(n-3)%4]` -/
def P11441205994710050702.Spec : Prop :=
  ∀ n, P11441205994710050702.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P16950289388122716008

`∑[floor(a(a(n-3)))]+n` with `a(0)=2, a(1)=2, a(2)=0, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A273324.P16950289388122716008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 0, 3] fun n f1 =>
  f1 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A273324.P16950289388122716008

namespace A273324

/-- `∑[floor(a(a(n-3)))]+n` -/
def P16950289388122716008.Spec : Prop :=
  ∀ n, (P16950289388122716008.a n : ℤ) = A273324 (n + 1)

end A273324

/-! ## A273324.P14717260627067379572

`lt[1, a(floor(n/2))*n%2-a(n-2)]` with `a(0)=-2, a(1)=1`
-/

namespace A273324.P14717260627067379572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2, 1] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat * ((n % 2 : ℕ) : ℤ) - f2 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A273324.P14717260627067379572

namespace A273324

/-- `lt[1, a(floor(n/2))*n%2-a(n-2)]` -/
def P14717260627067379572.Spec : Prop :=
  ∀ n, (P14717260627067379572.a n : ℤ) = A273324 (n + 1)

end A273324

/-! ## A273324.P8906391447545336232

`ceil(sqrt(A278491(n+1)))`
-/

namespace A273324.P8906391447545336232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A278491 (n + 1) : ℝ)⌉

end

end A273324.P8906391447545336232

namespace A273324

/-- `ceil(sqrt(A278491(n+1)))` -/
def P8906391447545336232.Spec : Prop :=
  ∀ n, P8906391447545336232.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P11282034381302845106

`A278536(n)+a(n-1)` with `a(0)=2`
-/

namespace A273324.P11282034381302845106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A278536 n + a (n - 1)

end

end A273324.P11282034381302845106

namespace A273324

/-- `A278536(n)+a(n-1)` -/
def P11282034381302845106.Spec : Prop :=
  ∀ n, P11282034381302845106.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P1981850692428371315

`∑[A174828(a(n-3)+3)]` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A273324.P1981850692428371315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n f1 =>
  A174828 (f1 (n - 3) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273324.P1981850692428371315

namespace A273324

/-- `∑[A174828(a(n-3)+3)]` -/
def P1981850692428371315.Spec : Prop :=
  ∀ n, P1981850692428371315.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P18004626496191655935

`∑[A249783(a(n-3)+10)]` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A273324.P18004626496191655935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n f1 =>
  A249783 (f1 (n - 3) + 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273324.P18004626496191655935

namespace A273324

/-- `∑[A249783(a(n-3)+10)]` -/
def P18004626496191655935.Spec : Prop :=
  ∀ n, P18004626496191655935.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P13401022705053148894

`A359380(n+1)+A130823(n+1)`
-/

namespace A273324.P13401022705053148894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359380 (n + 1) + A130823 (n + 1)

end

end A273324.P13401022705053148894

namespace A273324

/-- `A359380(n+1)+A130823(n+1)` -/
def P13401022705053148894.Spec : Prop :=
  ∀ n, P13401022705053148894.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P8069212390065769935

`A047556(n+1)-Δ[A047549(n+1)]`
-/

namespace A273324.P8069212390065769935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047549 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047556 (n + 1) - (f1 (n + 1) - f1 n)

end

end A273324.P8069212390065769935

namespace A273324

/-- `A047556(n+1)-Δ[A047549(n+1)]` -/
def P8069212390065769935.Spec : Prop :=
  ∀ n, P8069212390065769935.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P16374084956205206675

`A302402(A109613(n+1)+1)+A047240(n+1)`
-/

namespace A273324.P16374084956205206675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302402 (A109613 (n + 1) + 1).toNat + A047240 (n + 1)

end

end A273324.P16374084956205206675

namespace A273324

/-- `A302402(A109613(n+1)+1)+A047240(n+1)` -/
def P16374084956205206675.Spec : Prop :=
  ∀ n, P16374084956205206675.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P9090364063966706355

`A047556(n+1)-Δ[A047581(n+5)]`
-/

namespace A273324.P9090364063966706355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047581 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047556 (n + 1) - (f1 (n + 1) - f1 n)

end

end A273324.P9090364063966706355

namespace A273324

/-- `A047556(n+1)-Δ[A047581(n+5)]` -/
def P9090364063966706355.Spec : Prop :=
  ∀ n, P9090364063966706355.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P2993728571487256089

`A047447(A047428(n+2))`
-/

namespace A273324.P2993728571487256089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047447 (A047428 (n + 2)).toNat

end

end A273324.P2993728571487256089

namespace A273324

/-- `A047447(A047428(n+2))` -/
def P2993728571487256089.Spec : Prop :=
  ∀ n, P2993728571487256089.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P4300260035986733107

`A047514(A047503(n+1)+1)-1`
-/

namespace A273324.P4300260035986733107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047514 (A047503 (n + 1) + 1).toNat - 1

end

end A273324.P4300260035986733107

namespace A273324

/-- `A047514(A047503(n+1)+1)-1` -/
def P4300260035986733107.Spec : Prop :=
  ∀ n, P4300260035986733107.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P18261291111608674168

`A047593(A359380(n+1))`
-/

namespace A273324.P18261291111608674168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047593 (A359380 (n + 1)).toNat

end

end A273324.P18261291111608674168

namespace A273324

/-- `A047593(A359380(n+1))` -/
def P18261291111608674168.Spec : Prop :=
  ∀ n, P18261291111608674168.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P5422336651510812883

`A008611(2*n)+record[A237109(n+1)]`
-/

namespace A273324.P5422336651510812883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (2 * n) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273324.P5422336651510812883

namespace A273324

/-- `A008611(2*n)+record[A237109(n+1)]` -/
def P5422336651510812883.Spec : Prop :=
  ∀ n, P5422336651510812883.a n = A273324 (n + 1)

end A273324

/-! ## A273324.P5112000957654540566

`eq[0, A253414(n)+1]`
-/

namespace A273324.P5112000957654540566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253414 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A273324.P5112000957654540566

namespace A273324

/-- `eq[0, A253414(n)+1]` -/
def P5112000957654540566.Spec : Prop :=
  ∀ n, (P5112000957654540566.a n : ℤ) = A273324 (n + 1)

end A273324

/-!
# A273325: Number of endofunctions on [2n] such that the minimal cardinality of the nonempty preimages equals n.

The programs for A273325, the canonical program `A273325.P16843386311213055868` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273325 has offset 0).

The definition of A273325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273325.P16843386311213055868

`2*(2*n-1)²*a(n-1)/((n-1)*(2*n-3))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273325

/-- `2*(2*n-1)²*a(n-1)/((n-1)*(2*n-3))` -/
def P16843386311213055868.Spec : Prop :=
  ∀ n, P16843386311213055868.a n = (A273325 n : ℚ)

end A273325

/-! ## A273325.P5977737500432296319

`A245687(C(2*n+1, 2)+n)`
-/

namespace A273325.P5977737500432296319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245687 (Nat.choose (2 * n + 1) 2 + n)

end

end A273325.P5977737500432296319

namespace A273325

/-- `A245687(C(2*n+1, 2)+n)` -/
def P5977737500432296319.Spec : Prop :=
  ∀ n, P5977737500432296319.a n = A273325 n

end A273325

/-! ## A273325.P6098645173632794741

`A088218(n)*A118239(n+1)`
-/

namespace A273325.P6098645173632794741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 n * A118239 (n + 1)

end

end A273325.P6098645173632794741

namespace A273325

/-- `A088218(n)*A118239(n+1)` -/
def P6098645173632794741.Spec : Prop :=
  ∀ n, P6098645173632794741.a n = A273325 n

end A273325

/-! ## A273325.P11512204987652946119

`A088218(n)*A103505(2*n)`
-/

namespace A273325.P11512204987652946119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 n * A103505 (2 * n)

end

end A273325.P11512204987652946119

namespace A273325

/-- `A088218(n)*A103505(2*n)` -/
def P11512204987652946119.Spec : Prop :=
  ∀ n, P11512204987652946119.a n = A273325 n

end A273325

/-! ## A273325.P6170052589649741624

`A000384(A028310(n))*A000984(n)`
-/

namespace A273325.P6170052589649741624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (A028310 n).toNat * A000984 n

end

end A273325.P6170052589649741624

namespace A273325

/-- `A000384(A028310(n))*A000984(n)` -/
def P6170052589649741624.Spec : Prop :=
  ∀ n, P6170052589649741624.a n = A273325 n

end A273325

/-! ## A273325.P799924392855415807

`A056040(A004273(n))*A111284(n+1)`
-/

namespace A273325.P799924392855415807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (A004273 n).toNat * A111284 (n + 1)

end

end A273325.P799924392855415807

namespace A273325

/-- `A056040(A004273(n))*A111284(n+1)` -/
def P799924392855415807.Spec : Prop :=
  ∀ n, P799924392855415807.a n = A273325 n

end A273325

/-! ## A273325.P7307005124332405672

`A000384(A000007(n)+n)*A000984(n)`
-/

namespace A273325.P7307005124332405672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 (A000007 n + (n : ℤ)).toNat * A000984 n

end

end A273325.P7307005124332405672

namespace A273325

/-- `A000384(A000007(n)+n)*A000984(n)` -/
def P7307005124332405672.Spec : Prop :=
  ∀ n, P7307005124332405672.a n = A273325 n

end A273325

/-! ## A273325.P6656334788043414595

`A068875(n)*A171822(∑[A028310(n)])`
-/

namespace A273325.P6656334788043414595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068875 n * A171822 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A273325.P6656334788043414595

namespace A273325

/-- `A068875(n)*A171822(∑[A028310(n)])` -/
def P6656334788043414595.Spec : Prop :=
  ∀ n, P6656334788043414595.a n = A273325 n

end A273325

/-! ## A273325.P9482469260200688658

`A132813(A000124(n))*A214775(A000124(n))`
-/

namespace A273325.P9482469260200688658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132813 (A000124 n).toNat * A214775 (A000124 n).toNat

end

end A273325.P9482469260200688658

namespace A273325

/-- `A132813(A000124(n))*A214775(A000124(n))` -/
def P9482469260200688658.Spec : Prop :=
  ∀ n, P9482469260200688658.a n = A273325 n

end A273325

/-! ## A273325.P11448315433683396533

`∑{#}[n, C(n, #)²]*A028310(A000384(n))`
-/

namespace A273325.P11448315433683396533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℤ) * A028310 (A000384 n).toNat

end

end A273325.P11448315433683396533

namespace A273325

/-- `∑{#}[n, C(n, #)²]*A028310(A000384(n))` -/
def P11448315433683396533.Spec : Prop :=
  ∀ n, P11448315433683396533.a n = A273325 n

end A273325

/-!
# A273326: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 646", based on the 5-celled von Neumann neighborhood.

The programs for A273326, there is no canonical definition to state claims against.
-/

/-! ## A273326.P14068731314848874961

`A273329(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273326.P14068731314848874961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273329 (n - 1) + a (n - 1)

end

end A273326.P14068731314848874961

/-! ## A273326.P11649163604974311720

`Δ[A273328(n)]-A273329(n)`
-/

namespace A273326.P11649163604974311720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273328 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273329 n

end

end A273326.P11649163604974311720

/-! ## A273326.P13325448711588081585

`A273328(n+1)-(A273329(n)+A273328(n))`
-/

namespace A273326.P13325448711588081585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273328 (n + 1) - (A273329 n + A273328 n)

end

end A273326.P13325448711588081585

/-! ## A273326.P2122976304466276330

`(∑[A273329(n)]-A273329(n))%A255412(n+1)+1`
-/

namespace A273326.P2122976304466276330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j - A273329 n) (A255412 (n + 1)) + 1

end

end A273326.P2122976304466276330

/-! ## A273326.P420835310843478975

`A005408((∑[A273329(n)]-A273329(n))/2)`
-/

namespace A273326.P420835310843478975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j - A273329 n : ℤ) : ℚ) / 2)).toNat

end

end A273326.P420835310843478975

/-! ## A273326.P7323589683735248131

`A141310(∑[A273329(n)]-A273329(n))`
-/

namespace A273326.P7323589683735248131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (∑ j ∈ Finset.range (n + 1), f1 j - A273329 n).toNat

end

end A273326.P7323589683735248131

/-! ## A273326.P11261960963909300375

`A109613(∑[A273329(n)]-A273329(n))`
-/

namespace A273326.P11261960963909300375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273329 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (∑ j ∈ Finset.range (n + 1), f1 j - A273329 n).toNat

end

end A273326.P11261960963909300375

/-!
# A273327: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 646", based on the 5-celled von Neumann neighborhood.

The programs for A273327, there is no canonical definition to state claims against.
-/

/-! ## A273327.P14690358217516706689

`A273326(2^n-1)`
-/

namespace A273327.P14690358217516706689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 (2 ^ n - 1)

end

end A273327.P14690358217516706689

/-! ## A273327.P16379115214190210976

`record[A273326(A173787(n))]`
-/

namespace A273327.P16379115214190210976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 (A173787 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273327.P16379115214190210976

/-! ## A273327.P18106243261799804277

`record[A273326(A218616(n))]`
-/

namespace A273327.P18106243261799804277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 (A218616 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273327.P18106243261799804277

/-! ## A273327.P4164515424283422131

`record[A273326(A303763(n))]`
-/

namespace A273327.P4164515424283422131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 (A303763 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273327.P4164515424283422131

/-!
# A273328: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 646", based on the 5-celled von Neumann neighborhood.

The programs for A273328, there is no canonical definition to state claims against.
-/

/-! ## A273328.P3232473093439364987

`∑[∑[A273329(n)]-A273329(n)+1]`
-/

namespace A273328.P3232473093439364987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273329 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A273329 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273328.P3232473093439364987

/-! ## A273328.P4803590216701688668

`∑[A273326(n)]`
-/

namespace A273328.P4803590216701688668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273328.P4803590216701688668

/-! ## A273328.P15980163811168206078

`A273326(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A273328.P15980163811168206078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273326 n + a (A023443 n).toNat

end

end A273328.P15980163811168206078

/-! ## A273328.P4967306442627632206

`a(n-1)+or(A098457(2*(n+1)), A273326(n))` with `a(0)=1`
-/

namespace A273328.P4967306442627632206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lor (A098457 (2 * (n + 1))) (A273326 n)

end

end A273328.P4967306442627632206

/-! ## A273328.P7185455306139955514

`A273423(A087051(n))`
-/

namespace A273328.P7185455306139955514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273423 (A087051 n).toNat

end

end A273328.P7185455306139955514

/-!
# A273329: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 646", based on the 5-celled von Neumann neighborhood.

The programs for A273329, there is no canonical definition to state claims against.
-/

/-! ## A273329.P15721285637335035564

`Δ[A273326(n)]`
-/

namespace A273329.P15721285637335035564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273329.P15721285637335035564

/-! ## A273329.P9205733567460099262

`A273326(1+n)-A273326(n)`
-/

namespace A273329.P9205733567460099262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273326 (1 + n) - A273326 n

end

end A273329.P9205733567460099262

/-! ## A273329.P8876609590143189545

`A273424(n)-A184955(A135017(n+1))`
-/

namespace A273329.P8876609590143189545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273424 n - A184955 (A135017 (n + 1)).toNat

end

end A273329.P8876609590143189545

/-! ## A273329.P13563580903804425291

`A273424(n)-A184955(A303431(n+1))`
-/

namespace A273329.P13563580903804425291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273424 n - A184955 (A303431 (n + 1)).toNat

end

end A273329.P13563580903804425291

/-! ## A273329.P2637443605065655142

`Δ[A273421(n)]-A184955(A135017(n+1))`
-/

namespace A273329.P2637443605065655142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273421 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A184955 (A135017 (n + 1)).toNat

end

end A273329.P2637443605065655142

/-!
# A273330: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 654", based on the 5-celled von Neumann neighborhood.

The programs for A273330, there is no canonical definition to state claims against.
-/

/-! ## A273330.P12193384450008473238

`∑[A273333(abs(1-n))]-3`
-/

namespace A273330.P12193384450008473238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273333 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A273330.P12193384450008473238

/-! ## A273330.P16779174809378056906

`A273333(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273330.P16779174809378056906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273333 (n - 1) + a (n - 1)

end

end A273330.P16779174809378056906

/-! ## A273330.P6210933108946669373

`Δ[A273332(n)]-A273333(n)`
-/

namespace A273330.P6210933108946669373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273332 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273333 n

end

end A273330.P6210933108946669373

/-! ## A273330.P4537997908205611425

`A273332(n+1)-(A273333(n)+A273332(n))`
-/

namespace A273330.P4537997908205611425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273332 (n + 1) - (A273333 n + A273332 n)

end

end A273330.P4537997908205611425

/-! ## A273330.P11834028886799230380

`A005408((∑[A273333(n)]-A273333(n))/2)`
-/

namespace A273330.P11834028886799230380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j - A273333 n : ℤ) : ℚ) / 2)).toNat

end

end A273330.P11834028886799230380

/-! ## A273330.P9417153574491265794

`A004442(∑[A273333(n)]-A273333(n))`
-/

namespace A273330.P9417153574491265794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (∑ j ∈ Finset.range (n + 1), f1 j - A273333 n).toNat

end

end A273330.P9417153574491265794

/-!
# A273331: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 654", based on the 5-celled von Neumann neighborhood.

The programs for A273331, there is no canonical definition to state claims against.
-/

/-! ## A273331.P7632105591263004982

`ogf((1-4x^2+4x^3+4x^4)/(1-5x+4x^2))`
-/

namespace A273331.P7632105591263004982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 4, 4] [1, -5, 4] n

end

end A273331.P7632105591263004982

/-! ## A273331.P10533687382814023298

`2*2*xor(3%n, a(n-1))+1` with `a(0)=1`
-/

namespace A273331.P10533687382814023298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (2 * Nat.xor (3 % n) (a (n - 1))) + 1

end

end A273331.P10533687382814023298

/-! ## A273331.P10667065322203593028

`A273330(2^n-1)`
-/

namespace A273331.P10667065322203593028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 (2 ^ n - 1)

end

end A273331.P10667065322203593028

/-! ## A273331.P17975282455525956702

`record[A273330(A006068(n))]`
-/

namespace A273331.P17975282455525956702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 (A006068 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273331.P17975282455525956702

/-! ## A273331.P5858309817050040713

`record[A273330(A091264(n))]`
-/

namespace A273331.P5858309817050040713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 (A091264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273331.P5858309817050040713

/-!
# A273332: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 654", based on the 5-celled von Neumann neighborhood.

The programs for A273332, there is no canonical definition to state claims against.
-/

/-! ## A273332.P14991674209401500550

`∑[A273330(n)]`
-/

namespace A273332.P14991674209401500550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273332.P14991674209401500550

/-! ## A273332.P13579056654749007955

`A273330(n)+a(A004273(n)-n)` with `a(0)=1`
-/

namespace A273332.P13579056654749007955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273330 n + a (A004273 n - (n : ℤ)).toNat

end

end A273332.P13579056654749007955

/-! ## A273332.P8181945826685135445

`∑[∑[A273333(abs(1-n))]-3]`
-/

namespace A273332.P8181945826685135445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273333 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273332.P8181945826685135445

/-! ## A273332.P8133458655491213348

`∑[∑[A273333(n)]-A273333(n)+1]`
-/

namespace A273332.P8133458655491213348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273333 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A273333 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273332.P8133458655491213348

/-! ## A273332.P12874739028951660292

`a(-A024000(n))-A001489(A273330(n))` with `a(0)=1`
-/

namespace A273332.P12874739028951660292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (-A024000 n).toNat - A001489 (A273330 n).toNat

end

end A273332.P12874739028951660292

/-!
# A273333: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 654", based on the 5-celled von Neumann neighborhood.

The programs for A273333, there is no canonical definition to state claims against.
-/

/-! ## A273333.P7605425363766426100

`Δ[A273330(n)]`
-/

namespace A273333.P7605425363766426100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273333.P7605425363766426100

/-! ## A273333.P12469612627652597561

`A273330(1+n)-A273330(n)`
-/

namespace A273333.P12469612627652597561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273330 (1 + n) - A273330 n

end

end A273333.P12469612627652597561

/-! ## A273333.P12436350117118456200

`or(2, A173452(2*(n+2)))+2`
-/

namespace A273333.P12436350117118456200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A173452 (2 * (n + 2))) + 2

end

end A273333.P12436350117118456200

/-! ## A273333.P13252586634115237459

`A071051(A288808(n+1))`
-/

namespace A273333.P13252586634115237459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071051 (A288808 (n + 1)).toNat

end

end A273333.P13252586634115237459

/-! ## A273333.P13840119778579721016

`A267584(A283909(n+1))`
-/

namespace A273333.P13840119778579721016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267584 (A283909 (n + 1)).toNat

end

end A273333.P13840119778579721016

/-!
# A273334: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 657", based on the 5-celled von Neumann neighborhood.

The programs for A273334, the canonical program `A273334.P16083105356873057138` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273334 has offset 0).

The definition of A273334 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2886 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273334.P7046784155474761441

`ogf((1+x+8x^2+8x^3-17x^4+7x^5)/(1-3x+3x^2-x^3))`
-/

namespace A273334.P7046784155474761441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 8, 8, -17, 7] [1, -3, 3, -1] n

end

end A273334.P7046784155474761441

namespace A273334

/-- `ogf((1+x+8x^2+8x^3-17x^4+7x^5)/(1-3x+3x^2-x^3))` -/
def P7046784155474761441.Spec : Prop :=
  ∀ n, P7046784155474761441.a n = A273334 n

/-- Found by the tactic `generating_function`. -/
theorem P7046784155474761441.correct : P7046784155474761441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273334, Nat.add_sub_cancel, A273334.P7046784155474761441.a, A273334.P16083105356873057138.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273334

/-! ## A273334.P16083105356873057138

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=17, a(3)=48, a(4)=80, a(5)=120`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273334

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P16083105356873057138.Spec : Prop :=
  ∀ n, P16083105356873057138.a n = A273334 n

theorem P16083105356873057138.correct : P16083105356873057138.Spec := by
  intro n
  simp only [A273334]

end A273334

/-! ## A273334.P9716222607970921813

`A273337(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273334.P9716222607970921813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273337 (n - 1) + a (n - 1)

end

end A273334.P9716222607970921813

namespace A273334

/-- `A273337(n-1)+a(n-1)` -/
def P9716222607970921813.Spec : Prop :=
  ∀ n, P9716222607970921813.a n = A273334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9716222607970921813.correct : P9716222607970921813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273334] [A273334.P9716222607970921813.a, A273334.P16083105356873057138.a] [A273337, A273337.P17419789877131986677.a]

end A273334

/-! ## A273334.P12990172190549241104

`A273336(n+1)-(A273337(n)+A273336(n))`
-/

namespace A273334.P12990172190549241104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273336 (n + 1) - (A273337 n + A273336 n)

end

end A273334.P12990172190549241104

namespace A273334

/-- `A273336(n+1)-(A273337(n)+A273336(n))` -/
def P12990172190549241104.Spec : Prop :=
  ∀ n, P12990172190549241104.a n = A273334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12990172190549241104.correct : P12990172190549241104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273334] [A273334.P12990172190549241104.a, A273334.P16083105356873057138.a] [A273336, A273336.P13409179200167229508.a, A273337, A273337.P17419789877131986677.a]

end A273334

/-! ## A273334.P9324093658433856889

`A273766(n)-A130543(n)`
-/

namespace A273334.P9324093658433856889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A130543 n

end

end A273334.P9324093658433856889

namespace A273334

/-- `A273766(n)-A130543(n)` -/
def P9324093658433856889.Spec : Prop :=
  ∀ n, P9324093658433856889.a n = A273334 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9324093658433856889.correct : P9324093658433856889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273334] [A273334.P9324093658433856889.a, A273334.P16083105356873057138.a] [A130543, A130543.P6521367802147579919.a, A273766, A273766.P8401041428016886495.a]

end A273334

/-! ## A273334.P18441336431829752226

`A273766(n)-A015325(C(3, n))`
-/

namespace A273334.P18441336431829752226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A015325 (Nat.choose 3 n)

end

end A273334.P18441336431829752226

namespace A273334

/-- `A273766(n)-A015325(C(3, n))` -/
def P18441336431829752226.Spec : Prop :=
  ∀ n, P18441336431829752226.a n = A273334 n

end A273334

/-! ## A273334.P1028974410189852059

`and(-gcd(2, A273769(n)), A273766(n))`
-/

namespace A273334.P1028974410189852059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(Int.gcd 2 (A273769 n) : ℤ)) (A273766 n)

end

end A273334.P1028974410189852059

namespace A273334

/-- `and(-gcd(2, A273769(n)), A273766(n))` -/
def P1028974410189852059.Spec : Prop :=
  ∀ n, P1028974410189852059.a n = A273334 n

end A273334

/-! ## A273334.P9189466218006626771

`A273766(n)-A057427(A002265(n))`
-/

namespace A273334.P9189466218006626771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A057427 (A002265 n).toNat

end

end A273334.P9189466218006626771

namespace A273334

/-- `A273766(n)-A057427(A002265(n))` -/
def P9189466218006626771.Spec : Prop :=
  ∀ n, P9189466218006626771.a n = A273334 n

end A273334

/-! ## A273334.P13152112963661069624

`A273766(n)-A060576(A008621(n))`
-/

namespace A273334.P13152112963661069624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A060576 (A008621 n).toNat

end

end A273334.P13152112963661069624

namespace A273334

/-- `A273766(n)-A060576(A008621(n))` -/
def P13152112963661069624.Spec : Prop :=
  ∀ n, P13152112963661069624.a n = A273334 n

end A273334

/-! ## A273334.P4326135807108236953

`A273766(n)-A055396(A092533(n))`
-/

namespace A273334.P4326135807108236953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A055396 (A092533 n).toNat

end

end A273334.P4326135807108236953

namespace A273334

/-- `A273766(n)-A055396(A092533(n))` -/
def P4326135807108236953.Spec : Prop :=
  ∀ n, P4326135807108236953.a n = A273334 n

end A273334

/-! ## A273334.P14387511237647731133

`A273766(n)-A060576(A129756(n))`
-/

namespace A273334.P14387511237647731133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A060576 (A129756 n).toNat

end

end A273334.P14387511237647731133

namespace A273334

/-- `A273766(n)-A060576(A129756(n))` -/
def P14387511237647731133.Spec : Prop :=
  ∀ n, P14387511237647731133.a n = A273334 n

end A273334

/-! ## A273334.P17984504093925764703

`A273766(n)-A057427(A172264(n))`
-/

namespace A273334.P17984504093925764703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A057427 (A172264 n).toNat

end

end A273334.P17984504093925764703

namespace A273334

/-- `A273766(n)-A057427(A172264(n))` -/
def P17984504093925764703.Spec : Prop :=
  ∀ n, P17984504093925764703.a n = A273334 n

end A273334

/-! ## A273334.P3260962882481564991

`A273766(n)-A035263(A230775(n+1))`
-/

namespace A273334.P3260962882481564991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A035263 (A230775 (n + 1)).toNat

end

end A273334.P3260962882481564991

namespace A273334

/-- `A273766(n)-A035263(A230775(n+1))` -/
def P3260962882481564991.Spec : Prop :=
  ∀ n, P3260962882481564991.a n = A273334 n

end A273334

/-! ## A273334.P15928919081920446688

`A273766(n)-A273766(n)%A065033(n)`
-/

namespace A273334.P15928919081920446688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - Int.tmod (A273766 n) (A065033 n)

end

end A273334.P15928919081920446688

namespace A273334

/-- `A273766(n)-A273766(n)%A065033(n)` -/
def P15928919081920446688.Spec : Prop :=
  ∀ n, P15928919081920446688.a n = A273334 n

end A273334

/-! ## A273334.P7250493291409080379

`A273384(n)-A267870(n+1)`
-/

namespace A273334.P7250493291409080379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A267870 (n + 1)

end

end A273334.P7250493291409080379

namespace A273334

/-- `A273384(n)-A267870(n+1)` -/
def P7250493291409080379.Spec : Prop :=
  ∀ n, P7250493291409080379.a n = A273334 n

end A273334

/-! ## A273334.P17173896426894334355

`A273384(n)-A267878(n+1)`
-/

namespace A273334.P17173896426894334355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A267878 (n + 1)

end

end A273334.P17173896426894334355

namespace A273334

/-- `A273384(n)-A267878(n+1)` -/
def P17173896426894334355.Spec : Prop :=
  ∀ n, P17173896426894334355.a n = A273334 n

end A273334

/-! ## A273334.P5672802039993266854

`A273384(n)-floor(atan(A160016(n)))`
-/

namespace A273334.P5672802039993266854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - ⌊Real.arctan (A160016 n : ℝ)⌋

end

end A273334.P5672802039993266854

namespace A273334

/-- `A273384(n)-floor(atan(A160016(n)))` -/
def P5672802039993266854.Spec : Prop :=
  ∀ n, P5672802039993266854.a n = A273334 n

end A273334

/-! ## A273334.P3768686196933230450

`A273766(n)-A165471(A295643(n))`
-/

namespace A273334.P3768686196933230450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A165471 (A295643 n).toNat

end

end A273334.P3768686196933230450

namespace A273334

/-- `A273766(n)-A165471(A295643(n))` -/
def P3768686196933230450.Spec : Prop :=
  ∀ n, P3768686196933230450.a n = A273334 n

end A273334

/-! ## A273334.P2895233522465808670

`A273384(n)-A049240(A077169(n))`
-/

namespace A273334.P2895233522465808670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A049240 (A077169 n).toNat

end

end A273334.P2895233522465808670

namespace A273334

/-- `A273384(n)-A049240(A077169(n))` -/
def P2895233522465808670.Spec : Prop :=
  ∀ n, P2895233522465808670.a n = A273334 n

end A273334

/-! ## A273334.P16194242959767319915

`A273384(n)-A049240(A082562(n))`
-/

namespace A273334.P16194242959767319915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A049240 (A082562 n).toNat

end

end A273334.P16194242959767319915

namespace A273334

/-- `A273384(n)-A049240(A082562(n))` -/
def P16194242959767319915.Spec : Prop :=
  ∀ n, P16194242959767319915.a n = A273334 n

end A273334

/-!
# A273335: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 657", based on the 5-celled von Neumann neighborhood.

The programs for A273335, the canonical program `A273335.P15709176737785964179` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273335 has offset 0).

The definition of A273335 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273335.P15709176737785964179

`ogf((1-2x+32x^2-32x^3)/(1-6x+8x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273335

/-- `ogf((1-2x+32x^2-32x^3)/(1-6x+8x^2))` -/
def P15709176737785964179.Spec : Prop :=
  ∀ n, P15709176737785964179.a n = A273335 n

theorem P15709176737785964179.correct : P15709176737785964179.Spec := by
  intro n
  simp only [A273335]

end A273335

/-! ## A273335.P4923644614604299063

`6*a(n-1)-8*a(n-2)` with `a(0)=1, a(1)=4, a(2)=48, a(3)=224`
-/

namespace A273335.P4923644614604299063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 48, 224] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2)

end

end A273335.P4923644614604299063

namespace A273335

/-- `6*a(n-1)-8*a(n-2)` -/
def P4923644614604299063.Spec : Prop :=
  ∀ n, P4923644614604299063.a n = A273335 n

/-- Found by the tactic `generating_function`. -/
theorem P4923644614604299063.correct : P4923644614604299063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273335, Nat.add_sub_cancel, A273335.P4923644614604299063.a, A273335.P15709176737785964179.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273335

/-! ## A273335.P12322215249746211564

`4*or(a(n-1), A007283(n))` with `a(0)=1, a(1)=4`
-/

namespace A273335.P12322215249746211564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * Int.lor (a (n - 1)) (A007283 n)

end

end A273335.P12322215249746211564

namespace A273335

/-- `4*or(a(n-1), A007283(n))` -/
def P12322215249746211564.Spec : Prop :=
  ∀ n, P12322215249746211564.a n = A273335 n

end A273335

/-! ## A273335.P18414729756212375756

`4*or(a(n-1), A003945(n+1))` with `a(0)=1, a(1)=4`
-/

namespace A273335.P18414729756212375756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * Int.lor (a (n - 1)) (A003945 (n + 1))

end

end A273335.P18414729756212375756

namespace A273335

/-- `4*or(a(n-1), A003945(n+1))` -/
def P18414729756212375756.Spec : Prop :=
  ∀ n, P18414729756212375756.a n = A273335 n

end A273335

/-! ## A273335.P13500675776329287828

`gcd(A270935(n)+4, record[xor(1, (1-2^n)²)])`
-/

namespace A273335.P13500675776329287828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - (2 ^ n : ℤ)) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A270935 n + 4) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A273335.P13500675776329287828

namespace A273335

/-- `gcd(A270935(n)+4, record[xor(1, (1-2^n)²)])` -/
def P13500675776329287828.Spec : Prop :=
  ∀ n, (P13500675776329287828.a n : ℤ) = A273335 n

end A273335

/-! ## A273335.P8296632447354243424

`A273310(n)+8%record[xor(1, (1-2^n)²)]`
-/

namespace A273335.P8296632447354243424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((1 - (2 ^ n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273310 n + Int.tmod 8 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A273335.P8296632447354243424

namespace A273335

/-- `A273310(n)+8%record[xor(1, (1-2^n)²)]` -/
def P8296632447354243424.Spec : Prop :=
  ∀ n, P8296632447354243424.a n = A273335 n

end A273335

/-! ## A273335.P741438535884973493

`A273385(n)+A057428(n)`
-/

namespace A273335.P741438535884973493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273385 n + A057428 n

end

end A273335.P741438535884973493

namespace A273335

/-- `A273385(n)+A057428(n)` -/
def P741438535884973493.Spec : Prop :=
  ∀ n, P741438535884973493.a n = A273335 n

end A273335

/-! ## A273335.P1479374733772391672

`A267851(n)+A087291(n)`
-/

namespace A273335.P1479374733772391672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267851 n + A087291 n

end

end A273335.P1479374733772391672

namespace A273335

/-- `A267851(n)+A087291(n)` -/
def P1479374733772391672.Spec : Prop :=
  ∀ n, P1479374733772391672.a n = A273335 n

end A273335

/-! ## A273335.P12138094639964655444

`A273385(n)-A057427(n)`
-/

namespace A273335.P12138094639964655444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273385 n - A057427 n

end

end A273335.P12138094639964655444

namespace A273335

/-- `A273385(n)-A057427(n)` -/
def P12138094639964655444.Spec : Prop :=
  ∀ n, P12138094639964655444.a n = A273335 n

end A273335

/-! ## A273335.P9816648028567580941

`A271061(n)/A373565(n)`
-/

namespace A273335.P9816648028567580941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271061 n : ℚ) / (A373565 n : ℚ)

end

end A273335.P9816648028567580941

namespace A273335

/-- `A271061(n)/A373565(n)` -/
def P9816648028567580941.Spec : Prop :=
  ∀ n, P9816648028567580941.a n = (A273335 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9816648028567580941.correct : P9816648028567580941.Spec := by
  sequence_tactic Tactics.window7_closers_references [A273335] [A273335.P9816648028567580941.a, A273335.P15709176737785964179.a] [A271061, A271061.P16707271264990171137.a, A373565, A373565.P16782235386161217431.a]

end A273335

/-! ## A273335.P17770489799436676289

`and(A157823(n), A273767(n))`
-/

namespace A273335.P17770489799436676289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A157823 n) (A273767 n)

end

end A273335.P17770489799436676289

namespace A273335

/-- `and(A157823(n), A273767(n))` -/
def P17770489799436676289.Spec : Prop :=
  ∀ n, P17770489799436676289.a n = A273335 n

end A273335

/-! ## A273335.P17078847912380105628

`and(A165751(n), A273385(n))`
-/

namespace A273335.P17078847912380105628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165751 n) (A273385 n)

end

end A273335.P17078847912380105628

namespace A273335

/-- `and(A165751(n), A273385(n))` -/
def P17078847912380105628.Spec : Prop :=
  ∀ n, P17078847912380105628.a n = A273335 n

end A273335

/-! ## A273335.P13831797249700664180

`and(A165751(n), A273767(n))`
-/

namespace A273335.P13831797249700664180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165751 n) (A273767 n)

end

end A273335.P13831797249700664180

namespace A273335

/-- `and(A165751(n), A273767(n))` -/
def P13831797249700664180.Spec : Prop :=
  ∀ n, P13831797249700664180.a n = A273335 n

end A273335

/-! ## A273335.P8795018937551861973

`and(A171499(n), A273385(n))`
-/

namespace A273335.P8795018937551861973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171499 n) (A273385 n)

end

end A273335.P8795018937551861973

namespace A273335

/-- `and(A171499(n), A273385(n))` -/
def P8795018937551861973.Spec : Prop :=
  ∀ n, P8795018937551861973.a n = A273335 n

end A273335

/-! ## A273335.P13995380512570007879

`and(A171499(n), A273767(n))`
-/

namespace A273335.P13995380512570007879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171499 n) (A273767 n)

end

end A273335.P13995380512570007879

namespace A273335

/-- `and(A171499(n), A273767(n))` -/
def P13995380512570007879.Spec : Prop :=
  ∀ n, P13995380512570007879.a n = A273335 n

end A273335

/-! ## A273335.P847211768477400825

`and(A186100(n), A273385(n))`
-/

namespace A273335.P847211768477400825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A186100 n) (A273385 n)

end

end A273335.P847211768477400825

namespace A273335

/-- `and(A186100(n), A273385(n))` -/
def P847211768477400825.Spec : Prop :=
  ∀ n, P847211768477400825.a n = A273335 n

end A273335

/-! ## A273335.P13403216767855781242

`and(A186100(n), A273767(n))`
-/

namespace A273335.P13403216767855781242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A186100 n) (A273767 n)

end

end A273335.P13403216767855781242

namespace A273335

/-- `and(A186100(n), A273767(n))` -/
def P13403216767855781242.Spec : Prop :=
  ∀ n, P13403216767855781242.a n = A273335 n

end A273335

/-! ## A273335.P1307249083837190741

`and(A230057(n), A273385(n))`
-/

namespace A273335.P1307249083837190741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A230057 n) (A273385 n)

end

end A273335.P1307249083837190741

namespace A273335

/-- `and(A230057(n), A273385(n))` -/
def P1307249083837190741.Spec : Prop :=
  ∀ n, P1307249083837190741.a n = A273335 n

end A273335

/-! ## A273335.P6946880472802739233

`and(A230057(n), A273767(n))`
-/

namespace A273335.P6946880472802739233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A230057 n) (A273767 n)

end

end A273335.P6946880472802739233

namespace A273335

/-- `and(A230057(n), A273767(n))` -/
def P6946880472802739233.Spec : Prop :=
  ∀ n, P6946880472802739233.a n = A273335 n

end A273335

/-! ## A273335.P4447860272469966001

`and(A256624(n), A273385(n))`
-/

namespace A273335.P4447860272469966001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A256624 n) (A273385 n)

end

end A273335.P4447860272469966001

namespace A273335

/-- `and(A256624(n), A273385(n))` -/
def P4447860272469966001.Spec : Prop :=
  ∀ n, P4447860272469966001.a n = A273335 n

end A273335

/-!
# A273336: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 657", based on the 5-celled von Neumann neighborhood.

The programs for A273336, the canonical program `A273336.P13409179200167229508` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273336 has offset 0).

The definition of A273336 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2884 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273336.P9441905414838014829

`ogf((1+x+8x^2+8x^3-17x^4+7x^5)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A273336.P9441905414838014829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 8, 8, -17, 7] [1, -4, 6, -4, 1] n

end

end A273336.P9441905414838014829

namespace A273336

/-- `ogf((1+x+8x^2+8x^3-17x^4+7x^5)/(1-4x+6x^2-4x^3+x^4))` -/
def P9441905414838014829.Spec : Prop :=
  ∀ n, P9441905414838014829.a n = A273336 n

/-- Found by the tactic `generating_function`. -/
theorem P9441905414838014829.correct : P9441905414838014829.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273336, Nat.add_sub_cancel, A273336.P9441905414838014829.a, A273336.P13409179200167229508.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273336

/-! ## A273336.P13409179200167229508

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=5, a(2)=22, a(3)=70, a(4)=150, a(5)=270`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273336

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P13409179200167229508.Spec : Prop :=
  ∀ n, P13409179200167229508.a n = A273336 n

theorem P13409179200167229508.correct : P13409179200167229508.Spec := by
  intro n
  simp only [A273336]

end A273336

/-! ## A273336.P14916451512163760206

`∑[A273334(n)]`
-/

namespace A273336.P14916451512163760206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P14916451512163760206

namespace A273336

/-- `∑[A273334(n)]` -/
def P14916451512163760206.Spec : Prop :=
  ∀ n, P14916451512163760206.a n = A273336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14916451512163760206.correct : P14916451512163760206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273336] [A273336.P14916451512163760206.f1, A273336.P14916451512163760206.a, A273336.P13409179200167229508.a] [A273334, A273334.P16083105356873057138.a]

end A273336

/-! ## A273336.P15598416809890328591

`A005563(2*n)+a(n-1)` with `a(0)=1, a(1)=5, a(2)=22, a(3)=70, a(4)=150, a(5)=270`
-/

namespace A273336.P15598416809890328591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 22, 70, 150, 270] fun n a =>
  A005563 (2 * n) + a (n - 1)

end

end A273336.P15598416809890328591

namespace A273336

/-- `A005563(2*n)+a(n-1)` -/
def P15598416809890328591.Spec : Prop :=
  ∀ n, P15598416809890328591.a n = A273336 n

end A273336

/-! ## A273336.P5905492345958688532

`A273334(n%A273334(n))+a(n-1)` with `a(0)=1`
-/

namespace A273336.P5905492345958688532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273334 (Int.tmod (n : ℤ) (A273334 n)).toNat + a (n - 1)

end

end A273336.P5905492345958688532

namespace A273336

/-- `A273334(n%A273334(n))+a(n-1)` -/
def P5905492345958688532.Spec : Prop :=
  ∀ n, P5905492345958688532.a n = A273336 n

end A273336

/-! ## A273336.P6404361165448695945

`A273790(n)-A171892(n+1)`
-/

namespace A273336.P6404361165448695945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273790 n - A171892 (n + 1)

end

end A273336.P6404361165448695945

namespace A273336

/-- `A273790(n)-A171892(n+1)` -/
def P6404361165448695945.Spec : Prop :=
  ∀ n, P6404361165448695945.a n = A273336 n

end A273336

/-! ## A273336.P10489036612618054880

`∑[A273766(n)-A130543(n)]`
-/

namespace A273336.P10489036612618054880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A130543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P10489036612618054880

namespace A273336

/-- `∑[A273766(n)-A130543(n)]` -/
def P10489036612618054880.Spec : Prop :=
  ∀ n, P10489036612618054880.a n = A273336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10489036612618054880.correct : P10489036612618054880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273336] [A273336.P10489036612618054880.f1, A273336.P10489036612618054880.a, A273336.P13409179200167229508.a] [A130543, A130543.P6521367802147579919.a, A273766, A273766.P8401041428016886495.a]

end A273336

/-! ## A273336.P14968842267822514177

`∑[A273766(n)-A057427(A002265(n))]`
-/

namespace A273336.P14968842267822514177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A057427 (A002265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P14968842267822514177

namespace A273336

/-- `∑[A273766(n)-A057427(A002265(n))]` -/
def P14968842267822514177.Spec : Prop :=
  ∀ n, P14968842267822514177.a n = A273336 n

end A273336

/-! ## A273336.P8422454813114036720

`∑[A273766(n)-A060576(A008621(n))]`
-/

namespace A273336.P8422454813114036720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A060576 (A008621 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P8422454813114036720

namespace A273336

/-- `∑[A273766(n)-A060576(A008621(n))]` -/
def P8422454813114036720.Spec : Prop :=
  ∀ n, P8422454813114036720.a n = A273336 n

end A273336

/-! ## A273336.P3999857571634192358

`∑[A273766(n)-A055396(A092533(n))]`
-/

namespace A273336.P3999857571634192358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A055396 (A092533 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P3999857571634192358

namespace A273336

/-- `∑[A273766(n)-A055396(A092533(n))]` -/
def P3999857571634192358.Spec : Prop :=
  ∀ n, P3999857571634192358.a n = A273336 n

end A273336

/-! ## A273336.P14776136925361731721

`∑[A273766(n)-A060576(A129756(n))]`
-/

namespace A273336.P14776136925361731721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A060576 (A129756 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P14776136925361731721

namespace A273336

/-- `∑[A273766(n)-A060576(A129756(n))]` -/
def P14776136925361731721.Spec : Prop :=
  ∀ n, P14776136925361731721.a n = A273336 n

end A273336

/-! ## A273336.P17612945578831390729

`∑[A273766(n)-A057427(A172264(n))]`
-/

namespace A273336.P17612945578831390729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273766 n - A057427 (A172264 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P17612945578831390729

namespace A273336

/-- `∑[A273766(n)-A057427(A172264(n))]` -/
def P17612945578831390729.Spec : Prop :=
  ∀ n, P17612945578831390729.a n = A273336 n

end A273336

/-! ## A273336.P17683048134607397884

`∑[A273384(n)-A267870(n+1)]`
-/

namespace A273336.P17683048134607397884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A267870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P17683048134607397884

namespace A273336

/-- `∑[A273384(n)-A267870(n+1)]` -/
def P17683048134607397884.Spec : Prop :=
  ∀ n, P17683048134607397884.a n = A273336 n

end A273336

/-! ## A273336.P10491472421604295760

`∑[A273384(n)-A267878(n+1)]`
-/

namespace A273336.P10491472421604295760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A267878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P10491472421604295760

namespace A273336

/-- `∑[A273384(n)-A267878(n+1)]` -/
def P10491472421604295760.Spec : Prop :=
  ∀ n, P10491472421604295760.a n = A273336 n

end A273336

/-! ## A273336.P10895277938611135750

`∑[A273384(n)]-A004525(A004275(n))`
-/

namespace A273336.P10895277938611135750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A004525 (A004275 n).toNat

end

end A273336.P10895277938611135750

namespace A273336

/-- `∑[A273384(n)]-A004525(A004275(n))` -/
def P10895277938611135750.Spec : Prop :=
  ∀ n, P10895277938611135750.a n = A273336 n

end A273336

/-! ## A273336.P14225219514058836070

`A273386(n)-A004525(A004275(n))`
-/

namespace A273336.P14225219514058836070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273386 n - A004525 (A004275 n).toNat

end

end A273336.P14225219514058836070

namespace A273336

/-- `A273386(n)-A004525(A004275(n))` -/
def P14225219514058836070.Spec : Prop :=
  ∀ n, P14225219514058836070.a n = A273336 n

end A273336

/-! ## A273336.P18115710509271735863

`∑[A273384(n)-A049240(A077169(n))]`
-/

namespace A273336.P18115710509271735863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A049240 (A077169 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P18115710509271735863

namespace A273336

/-- `∑[A273384(n)-A049240(A077169(n))]` -/
def P18115710509271735863.Spec : Prop :=
  ∀ n, P18115710509271735863.a n = A273336 n

end A273336

/-! ## A273336.P11259977214471485410

`∑[A273384(n)-A049240(A082562(n))]`
-/

namespace A273336.P11259977214471485410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n - A049240 (A082562 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273336.P11259977214471485410

namespace A273336

/-- `∑[A273384(n)-A049240(A082562(n))]` -/
def P11259977214471485410.Spec : Prop :=
  ∀ n, P11259977214471485410.a n = A273336 n

end A273336

/-!
# A273337: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 657", based on the 5-celled von Neumann neighborhood.

The programs for A273337, the canonical program `A273337.P17419789877131986677` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273337 has offset 0).

The definition of A273337 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2881 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273337.P17419789877131986677

`ogf((3+7x+8x^2-17x^3+7x^4)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273337

/-- `ogf((3+7x+8x^2-17x^3+7x^4)/(1-2x+x^2))` -/
def P17419789877131986677.Spec : Prop :=
  ∀ n, P17419789877131986677.a n = A273337 n

theorem P17419789877131986677.correct : P17419789877131986677.Spec := by
  intro n
  simp only [A273337]

end A273337

/-!
# A273339: Smallest composite c such that n^(c-1) != 1 (mod c^2), i.e., smallest composite c that is not a "Wieferich pseudoprime" to base n.

The programs for A273339, there is no canonical definition to state claims against.
-/

/-! ## A273339.P13694835981014420290

`A160995(lcm(2, A000188(1+n)))`
-/

namespace A273339.P13694835981014420290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160995 (Int.lcm 2 (A000188 (1 + n)))

end

end A273339.P13694835981014420290

/-! ## A273339.P14923556153723439089

`A007400(lcm(or(7, n+1), or(7, n)))`
-/

namespace A273339.P14923556153723439089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 (Nat.lcm (Nat.lor 7 (n + 1)) (Nat.lor 7 n))

end

end A273339.P14923556153723439089

/-! ## A273339.P7600654747264160565

`A155874(lcm(7, ∏{p}[n+1, #^val(n+1, #²)]²-1))`
-/

namespace A273339.P7600654747264160565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155874 (Int.lcm 7 ((((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 : ℕ) : ℤ) - 1))

end

end A273339.P7600654747264160565

/-! ## A273339.P4528027816108702715

`A000689(A000096(∏{p}[n+1, #^val(n+1, #²)]²))`
-/

namespace A273339.P4528027816108702715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000689 (A000096 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2)).toNat

end

end A273339.P4528027816108702715

/-! ## A273339.P1741208401246010747

`A130753(A259100(∏{p}[n+1, #^val(n+1, #²)])!)`
-/

namespace A273339.P1741208401246010747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130753 (Nat.factorial (A259100 (∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2))).toNat)

end

end A273339.P1741208401246010747

/-! ## A273339.P16104220402039825148

`A351126(A039771(∏{p}[n+1, #^val(n+1, #²)]²+1)+1)`
-/

namespace A273339.P16104220402039825148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351126 (A039771 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 + 1) + 1).toNat

end

end A273339.P16104220402039825148

/-! ## A273339.P13415525469384131725

`A000790(A155212(∏{p}[n+1, #^val(n+1, #²)]²+5)+2)`
-/

namespace A273339.P13415525469384131725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000790 (A155212 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 + 5) + 2).toNat

end

end A273339.P13415525469384131725

/-! ## A273339.P7019187097163016663

`A090086(A155212(∏{p}[n+1, #^val(n+1, #²)]²+5)+2)`
-/

namespace A273339.P7019187097163016663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090086 (A155212 ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2)) ^ 2 + 5) + 2).toNat

end

end A273339.P7019187097163016663

/-! ## A273339.P7236707815087868780

`A090088(A008835(n+1)^A178334(n))`
-/

namespace A273339.P7236707815087868780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090088 (SequenceMachineLib.roundAway ((A008835 (n + 1) : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A273339.P7236707815087868780

/-! ## A273339.P625358842673065416

`2*A227196(A051724(n+1)*A051724(n+1)+1)`
-/

namespace A273339.P625358842673065416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A227196 (A051724 (n + 1) * A051724 (n + 1) + 1).toNat

end

end A273339.P625358842673065416

/-! ## A273339.P429292555237764987

`A002808(val(n+1, A133985(∑[n])+16)+1)`
-/

namespace A273339.P429292555237764987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (SequenceMachineLib.valuation (n + 1) (A133985 (∑ j ∈ Finset.range (n + 1), f1 j) + 16).toNat + 1)

end

end A273339.P429292555237764987

/-!
# A273340: Smallest base b such that A273339(b) = A002808(n); i.e., smallest base b > 1 such that the n-th composite number is the smallest "non-Wieferich pseudoprime" to base b, or -1 if no such b exists.

The programs for A273340, there is no canonical definition to state claims against.
-/

/-! ## A273340.P14052491039950913429

`∏{e}[∏[∑[5*n]+1], #+1]²+1`
-/

namespace A273340.P14052491039950913429
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) ^ 2 + 1

end

end A273340.P14052491039950913429

/-!
# A273342: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having length of first column k (n>=2, k>=1).

The programs for A273342, there is no canonical definition to state claims against.
-/

/-! ## A273342.P13206196848463807962

`A121460(n+1)+A025469(A164162(n))`
-/

namespace A273342.P13206196848463807962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121460 (n + 1) + A025469 (A164162 n).toNat

end

end A273342.P13206196848463807962

/-! ## A273342.P14868648355547499638

`A185236(A208153(n))+A121460(n+1)`
-/

namespace A273342.P14868648355547499638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185236 (A208153 n).toNat + A121460 (n + 1)

end

end A273342.P14868648355547499638

/-! ## A273342.P14875125614620111406

`A185236(A348013(n+1))+A121460(n+1)`
-/

namespace A273342.P14875125614620111406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185236 (A348013 (n + 1)).toNat + A121460 (n + 1)

end

end A273342.P14875125614620111406

/-! ## A273342.P5981409946615360060

`A229164(A034253(n+2))+A121460(n+1)`
-/

namespace A273342.P5981409946615360060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229164 (A034253 (n + 2)).toNat + A121460 (n + 1)

end

end A273342.P5981409946615360060

/-!
# A273343: The sum of the first-column lengths of all bargraphs of semiperimeter n (n>=2).

The programs for A273343, the canonical program `A273343.P3604068095228672388` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273343 has offset 2).

The definition of A273343 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 194 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273343.P3604068095228672388

`A086581(2+n)-A105633(n)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A273343

/-- `A086581(2+n)-A105633(n)` -/
def P3604068095228672388.Spec : Prop :=
  ∀ n, P3604068095228672388.a n = A273343 (n + 2)

theorem P3604068095228672388.correct : P3604068095228672388.Spec := by
  intro n
  simp only [A273343, Nat.add_sub_cancel]

end A273343

/-! ## A273343.P4436262786310472245

`A082582(n+3)-A105633(n)`
-/

namespace A273343.P4436262786310472245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082582 (n + 3) - A105633 n

end

end A273343.P4436262786310472245

namespace A273343

/-- `A082582(n+3)-A105633(n)` -/
def P4436262786310472245.Spec : Prop :=
  ∀ n, P4436262786310472245.a n = A273343 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4436262786310472245.correct : P4436262786310472245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273343] [A273343.P4436262786310472245.a, A273343.P3604068095228672388.a] [A082582, A082582.P8081671092230524017.f1, A082582.P8081671092230524017.a, A086581, A086581.P18140107024100547370.a, A105633, A105633.P12636671373568454996.a, A047086, A047086.P9931684659440086398.a, A108626, A108626.P8036561101586251315.f1, A108626.P8036561101586251315.a, A115178, A115178.P12397006831980375298.a, A007477, A007477.P14592794955063562945.f1, A007477.P14592794955063562945.a, A047082, A047082.P17779518460160753781.f1, A047082.P17779518460160753781.a, A047083, A047083.P1190660574311628716.f1, A047083.P1190660574311628716.a, A047085, A047085.P1439326172283854598.a, A047080, A047080.P5006962811105015862.a]

end A273343

/-! ## A273343.P8755708083758066811

`A025242(n+4)-A105633(n)`
-/

namespace A273343.P8755708083758066811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025242 (n + 4) - A105633 n

end

end A273343.P8755708083758066811

namespace A273343

/-- `A025242(n+4)-A105633(n)` -/
def P8755708083758066811.Spec : Prop :=
  ∀ n, P8755708083758066811.a n = A273343 (n + 2)

end A273343

/-! ## A273343.P8659449902878309461

`∑[A188464(n)-A086581(n)]+1`
-/

namespace A273343.P8659449902878309461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188464 n - A086581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A273343.P8659449902878309461

namespace A273343

/-- `∑[A188464(n)-A086581(n)]+1` -/
def P8659449902878309461.Spec : Prop :=
  ∀ n, P8659449902878309461.a n = A273343 (n + 2)

end A273343

/-! ## A273343.P13333937601646566696

`A086581(n+2)-∑[A086581(n)]`
-/

namespace A273343.P13333937601646566696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086581 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273343.P13333937601646566696

namespace A273343

/-- `A086581(n+2)-∑[A086581(n)]` -/
def P13333937601646566696.Spec : Prop :=
  ∀ n, P13333937601646566696.a n = A273343 (n + 2)

end A273343

/-! ## A273343.P11072605268404258431

`A273351(n+2)+A273351(n+3)-A271943(n+3)`
-/

namespace A273343.P11072605268404258431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273351 (n + 2) + (A273351 (n + 3) - A271943 (n + 3))

end

end A273343.P11072605268404258431

namespace A273343

/-- `A273351(n+2)+A273351(n+3)-A271943(n+3)` -/
def P11072605268404258431.Spec : Prop :=
  ∀ n, P11072605268404258431.a n = A273343 (n + 2)

end A273343

/-!
# A273345: Number of levels in all bargraphs having semiperimeter n (n>=2). A level in a bargraph is a maximal sequence of two or more adjacent horizontal steps; it is preceded and followed by either an up step or a down step.

The programs for A273345, the canonical program `A273345.P10010263460501458388` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273345 has offset 2).

The definition of A273345 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273345.P10010263460501458388

`char[1]+Δ[A271943(A233583(n+1))]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A273345

/-- `char[1]+Δ[A271943(A233583(n+1))]` -/
def P10010263460501458388.Spec : Prop :=
  ∀ n, P10010263460501458388.a n = A273345 (n + 2)

theorem P10010263460501458388.correct : P10010263460501458388.Spec := by
  intro n
  simp only [A273345, Nat.add_sub_cancel]

end A273345

/-! ## A273345.P2637666195511156882

`Δ[A047086(n)%A294159(n)]`
-/

namespace A273345.P2637666195511156882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047086 n) (A294159 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273345.P2637666195511156882

namespace A273345

/-- `Δ[A047086(n)%A294159(n)]` -/
def P2637666195511156882.Spec : Prop :=
  ∀ n, P2637666195511156882.a n = A273345 (n + 2)

end A273345

/-! ## A273345.P13224837876660094609

`Δ[Δ[A294159(n)]%A047085(n)]`
-/

namespace A273345.P13224837876660094609
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294159 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A047085 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273345.P13224837876660094609

namespace A273345

/-- `Δ[Δ[A294159(n)]%A047085(n)]` -/
def P13224837876660094609.Spec : Prop :=
  ∀ n, P13224837876660094609.a n = A273345 (n + 2)

end A273345

/-! ## A273345.P2086969828507436361

`∑[A274492(n+2)]-A274492(n+2)`
-/

namespace A273345.P2086969828507436361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274492 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A274492 (n + 2)

end

end A273345.P2086969828507436361

namespace A273345

/-- `∑[A274492(n+2)]-A274492(n+2)` -/
def P2086969828507436361.Spec : Prop :=
  ∀ n, P2086969828507436361.a n = A273345 (n + 2)

end A273345

/-! ## A273345.P4446594393947777180

`Δ[A271943(A233583(n+1))%A047085(n)]`
-/

namespace A273345.P4446594393947777180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271943 (A233583 (n + 1)).toNat) (A047085 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273345.P4446594393947777180

namespace A273345

/-- `Δ[A271943(A233583(n+1))%A047085(n)]` -/
def P4446594393947777180.Spec : Prop :=
  ∀ n, P4446594393947777180.a n = A273345 (n + 2)

end A273345

/-! ## A273345.P1108651032024574259

`Δ[Δ[A047085(n)]%A047086(n)]`
-/

namespace A273345.P1108651032024574259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047085 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A047086 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273345.P1108651032024574259

namespace A273345

/-- `Δ[Δ[A047085(n)]%A047086(n)]` -/
def P1108651032024574259.Spec : Prop :=
  ∀ n, P1108651032024574259.a n = A273345 (n + 2)

end A273345

/-!
# A273346: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having area k (n>=2, k>=1).

The programs for A273346, there is no canonical definition to state claims against.
-/

/-! ## A273346.P9550869352870614475

`A328114(C(A094064(n), n+2))`
-/

namespace A273346.P9550869352870614475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 (Nat.choose (A094064 n).toNat (n + 2))

end

end A273346.P9550869352870614475

/-!
# A273347: The sum of the areas of the bargraphs of semiperimeter n (n>=2).

The programs for A273347, there is no canonical definition to state claims against.
-/

/-! ## A273347.P12472930818738148640

`A135974(A114277(n))-2^n`
-/

namespace A273347.P12472930818738148640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135974 (A114277 n).toNat - (2 ^ n : ℤ)

end

end A273347.P12472930818738148640

/-! ## A273347.P12149891347234043064

`Δ[A189635(A189604(n+1))]-1`
-/

namespace A273347.P12149891347234043064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189635 (A189604 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A273347.P12149891347234043064

/-!
# A273348: The sum of the semiperimeters of the bargraphs of area n (n>=1).

The programs for A273348, the canonical program `A273348.P15443295230557364203` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273348 has offset 1).

The definition of A273348 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273348.P16905163960022576055

`ogf((2-2x-2x^2+x^3)/(1-4x+3x^2+4x^3-4x^4))`
-/

namespace A273348.P16905163960022576055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, -2, 1] [1, -4, 3, 4, -4] n

end

end A273348.P16905163960022576055

namespace A273348

/-- `ogf((2-2x-2x^2+x^3)/(1-4x+3x^2+4x^3-4x^4))` -/
def P16905163960022576055.Spec : Prop :=
  ∀ n, P16905163960022576055.a n = A273348 (n + 1)

end A273348

/-! ## A273348.P1932411922631724246

`∑[A172481(n)+A045623(n)]`
-/

namespace A273348.P1932411922631724246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n + A045623 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273348.P1932411922631724246

namespace A273348

/-- `∑[A172481(n)+A045623(n)]` -/
def P1932411922631724246.Spec : Prop :=
  ∀ n, P1932411922631724246.a n = A273348 (n + 1)

end A273348

/-! ## A273348.P17476260422726811462

`∑[A136298(n)+A059570(n+1)]`
-/

namespace A273348.P17476260422726811462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136298 n + A059570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273348.P17476260422726811462

namespace A273348

/-- `∑[A136298(n)+A059570(n+1)]` -/
def P17476260422726811462.Spec : Prop :=
  ∀ n, P17476260422726811462.a n = A273348 (n + 1)

end A273348

/-! ## A273348.P15187424729022393288

`A139790(n)+A127981(n+1)`
-/

namespace A273348.P15187424729022393288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139790 n + A127981 (n + 1)

end

end A273348.P15187424729022393288

namespace A273348

/-- `A139790(n)+A127981(n+1)` -/
def P15187424729022393288.Spec : Prop :=
  ∀ n, P15187424729022393288.a n = A273348 (n + 1)

end A273348

/-! ## A273348.P15443295230557364203

`5*(n+1)*2^(n+1)/12+29*2^(n+1)/36-(-1)^(n+1)/18-1/2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273348

/-- `5*(n+1)*2^(n+1)/12+29*2^(n+1)/36-(-1)^(n+1)/18-1/2` -/
def P15443295230557364203.Spec : Prop :=
  ∀ n, P15443295230557364203.a n = (A273348 (n + 1) : ℚ)

end A273348

/-!
# A273349: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having k level steps (n>=2,k>=0). A level step in a bargraph is any pair of adjacent horizontal steps at the same height.

The programs for A273349, there is no canonical definition to state claims against.
-/

/-! ## A273349.P14477836766079663172

`A234951(A104710(n+1))`
-/

namespace A273349.P14477836766079663172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234951 (A104710 (n + 1)).toNat

end

end A273349.P14477836766079663172

/-! ## A273349.P16551686364286111019

`∏{e}[A014601(A047922(n)²), #]`
-/

namespace A273349.P16551686364286111019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A047922 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A273349.P16551686364286111019

/-!
# A273350: Triangle read by rows: T(n,k) is the number of bargraphs of semiperimeter n having k up steps (n >= 2, k >= 1).

The programs for A273350, there is no canonical definition to state claims against.
-/

/-! ## A273350.P1196793392132024585

`A271942(∑[char[∑[n]]]²+1-n)`
-/

namespace A273350.P1196793392132024585
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271942 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 1 - n)

end

end A273350.P1196793392132024585

/-!
# A273351: Number of up steps in all bargraphs of semiperimeter n (n>=2).

The programs for A273351, the canonical program `A273351.P12092126667132786544` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273351 has offset 2).

The definition of A273351 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273351.P12092126667132786544

`A047086(1+n)-A108626(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A273351

/-- `A047086(1+n)-A108626(n)` -/
def P12092126667132786544.Spec : Prop :=
  ∀ n, P12092126667132786544.a n = A273351 (n + 2)

theorem P12092126667132786544.correct : P12092126667132786544.Spec := by
  intro n
  simp only [A273351, Nat.add_sub_cancel]

end A273351

/-! ## A273351.P2443788065678711601

`A108626(1+n)-A105633(n)`
-/

namespace A273351.P2443788065678711601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108626 (1 + n) - A105633 n

end

end A273351.P2443788065678711601

namespace A273351

/-- `A108626(1+n)-A105633(n)` -/
def P2443788065678711601.Spec : Prop :=
  ∀ n, P2443788065678711601.a n = A273351 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P2443788065678711601.correct : P2443788065678711601.Spec := by
  intro n
  simp only [A273351, Nat.add_sub_cancel, A273351.P2443788065678711601.a, A273351.P12092126667132786544.a, A047086, A047086.P9931684659440086398.a, A105633, A105633.P12636671373568454996.a, A108626, A108626.P8036561101586251315.f1, A108626.P8036561101586251315.a, A047082, A047082.P17779518460160753781.f1, A047082.P17779518460160753781.a, A047083, A047083.P1190660574311628716.f1, A047083.P1190660574311628716.a, A047085, A047085.P1439326172283854598.a, A047080, A047080.P5006962811105015862.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A273351

/-! ## A273351.P9792538139566419140

`A047086(1+n)-∑[A047085(n)]`
-/

namespace A273351.P9792538139566419140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047086 (1 + n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273351.P9792538139566419140

namespace A273351

/-- `A047086(1+n)-∑[A047085(n)]` -/
def P9792538139566419140.Spec : Prop :=
  ∀ n, P9792538139566419140.a n = A273351 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9792538139566419140.correct : P9792538139566419140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273351] [A273351.P9792538139566419140.f1, A273351.P9792538139566419140.a, A273351.P12092126667132786544.a] [A047085, A047085.P1439326172283854598.a, A047086, A047086.P9931684659440086398.a, A108626, A108626.P8036561101586251315.f1, A108626.P8036561101586251315.a, A047082, A047082.P17779518460160753781.f1, A047082.P17779518460160753781.a, A047083, A047083.P1190660574311628716.f1, A047083.P1190660574311628716.a, A047080, A047080.P5006962811105015862.a]

end A273351

/-! ## A273351.P6641358424532547775

`A108626(n+1)-∑[A086581(n)]`
-/

namespace A273351.P6641358424532547775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108626 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273351.P6641358424532547775

namespace A273351

/-- `A108626(n+1)-∑[A086581(n)]` -/
def P6641358424532547775.Spec : Prop :=
  ∀ n, P6641358424532547775.a n = A273351 (n + 2)

end A273351

/-! ## A273351.P5863171782301606082

`A273905(2*n+3)-A108626(n)`
-/

namespace A273351.P5863171782301606082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273905 (2 * n + 3) - A108626 n

end

end A273351.P5863171782301606082

namespace A273351

/-- `A273905(2*n+3)-A108626(n)` -/
def P5863171782301606082.Spec : Prop :=
  ∀ n, P5863171782301606082.a n = A273351 (n + 2)

end A273351

/-! ## A273351.P1874208786236452634

`Δ[A191794(2*n+1)]-A191794(2*n)`
-/

namespace A273351.P1874208786236452634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191794 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A191794 (2 * n)

end

end A273351.P1874208786236452634

namespace A273351

/-- `Δ[A191794(2*n+1)]-A191794(2*n)` -/
def P1874208786236452634.Spec : Prop :=
  ∀ n, P1874208786236452634.a n = A273351 (n + 2)

end A273351

/-!
# A273352: a(n) = 2^(2n+2) F(n) where F(n) is Ramanujan's F(n) = Sum_{k>=1} k^(4n-1)/(e^(Pi*k)-1) - 16^n* Sum_{k>=1} k^(4n-1)/(e^(4*Pi*k)-1).

The programs for A273352, there is no canonical definition to state claims against.
-/

/-! ## A273352.P1935015599632729512

`A008301(Δ[n²]²)`
-/

namespace A273352.P1935015599632729512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008301 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2).toNat

end

end A273352.P1935015599632729512

/-! ## A273352.P12725440687468365212

`A002105(2*(n+1))`
-/

namespace A273352.P12725440687468365212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002105 (2 * (n + 1))

end

end A273352.P12725440687468365212

/-! ## A273352.P12119737048583359164

`record[A008301(n²)^(n%2)]`
-/

namespace A273352.P12119737048583359164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008301 (n ^ 2) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273352.P12119737048583359164

/-! ## A273352.P17184430567510257998

`A210108((n+1)*(2*n+1))`
-/

namespace A273352.P17184430567510257998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210108 ((n + 1) * (2 * n + 1))

end

end A273352.P17184430567510257998

/-! ## A273352.P5789074529655514193

`A087736((2*n+1)*(n+2))`
-/

namespace A273352.P5789074529655514193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087736 ((2 * n + 1) * (n + 2))

end

end A273352.P5789074529655514193

/-!
# A273353: Number of divisors of A067128(n).

The programs for A273353, there is no canonical definition to state claims against.
-/

/-! ## A273353.P2312725448379509673

`A000005(A067128(n+1))`
-/

namespace A273353.P2312725448379509673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A067128 (n + 1)).toNat

end

end A273353.P2312725448379509673

/-! ## A273353.P3010468570484438119

`∏{e}[A034287(n+1), #+1]`
-/

namespace A273353.P3010468570484438119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034287 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A273353.P3010468570484438119

/-! ## A273353.P411626994981306037

`∏{e}[A067128(1+n), #+1]`
-/

namespace A273353.P411626994981306037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A273353.P411626994981306037

/-! ## A273353.P8756855884121498830

`∑{d}[A067128(n+1), gcd(#, A000040(n+1))]`
-/

namespace A273353.P8756855884121498830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (d : ℤ) (A000040 (n + 1))

end

end A273353.P8756855884121498830

/-! ## A273353.P8325980013813014392

`∑{d}[A067128(n+1), A008574(A067128(n+1)%#)]`
-/

namespace A273353.P8325980013813014392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A008574 (Int.tmod (A067128 (n + 1)) (d : ℤ)).toNat

end

end A273353.P8325980013813014392

/-! ## A273353.P5742838593300648954

`∑{d}[A034287(n+1), A288197(A034287(n+1)%#)]`
-/

namespace A273353.P5742838593300648954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034287 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A288197 (Int.tmod (A034287 (n + 1)) (d : ℤ)).toNat

end

end A273353.P5742838593300648954

/-! ## A273353.P4860171701139162618

`A000005(A034287(n+1))`
-/

namespace A273353.P4860171701139162618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A034287 (n + 1)).toNat

end

end A273353.P4860171701139162618

/-! ## A273353.P18016429897299541188

`A320111(2*A067128(n+1))`
-/

namespace A273353.P18016429897299541188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * A067128 (n + 1)).toNat

end

end A273353.P18016429897299541188

/-! ## A273353.P8598552177049834321

`∑{d}[A067128(n+1), A057427(#)]`
-/

namespace A273353.P8598552177049834321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A273353.P8598552177049834321

/-!
# A273357: Numbers n such that the decimal number concat(2,n) is a square.

The programs for A273357, there is no canonical definition to state claims against.
-/

/-! ## A273357.P8619593182644855003

`A362689(n+1)+A327097(A000327(n+3))`
-/

namespace A273357.P8619593182644855003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362689 (n + 1) + A327097 (A000327 (n + 3)).toNat

end

end A273357.P8619593182644855003

/-!
# A273358: Numbers n such that the decimal number concat(3,n) is a square.

The programs for A273358, there is no canonical definition to state claims against.
-/

/-! ## A273358.P16825580252825714078

`A140114(∑[A162426(3*n+2)])+3`
-/

namespace A273358.P16825580252825714078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162426 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140114 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + 3

end

end A273358.P16825580252825714078

/-!
# A273363: Numbers m such that the decimal number concat(8,m) is a square.

The programs for A273363, there is no canonical definition to state claims against.
-/

/-! ## A273363.P5487522551627049262

`A217657(A045792(n+1))`
-/

namespace A273363.P5487522551627049262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217657 (A045792 (n + 1)).toNat

end

end A273363.P5487522551627049262

/-!
# A273365: Numbers k such that 10*k+4 is a perfect square.

The programs for A273365, the canonical program `A273365.P1572173019296041654` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273365 has offset 0).

The definition of A273365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273365.P14464057490088231075

`ogf((6x+8x^2+6x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A273365.P14464057490088231075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 8, 6] [1, -1, -2, 2, 1, -1] n

end

end A273365.P14464057490088231075

namespace A273365

/-- `ogf((6x+8x^2+6x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14464057490088231075.Spec : Prop :=
  ∀ n, P14464057490088231075.a n = A273365 n

/-- Found by the tactic `generating_function`. -/
theorem P14464057490088231075.correct : P14464057490088231075.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273365, Nat.add_sub_cancel, A273365.P14464057490088231075.a, A273365.P1572173019296041654.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273365

/-! ## A273365.P1572173019296041654

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=6, a(2)=14, a(3)=32, a(4)=48`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273365

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P1572173019296041654.Spec : Prop :=
  ∀ n, P1572173019296041654.a n = A273365 n

theorem P1572173019296041654.correct : P1572173019296041654.Spec := by
  intro n
  simp only [A273365]

end A273365

/-! ## A273365.P9858250893184374597

`∑[2*(lcm(2, n)+n)]`
-/

namespace A273365.P9858250893184374597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.lcm 2 n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273365.P9858250893184374597

namespace A273365

/-- `∑[2*(lcm(2, n)+n)]` -/
def P9858250893184374597.Spec : Prop :=
  ∀ n, (P9858250893184374597.a n : ℤ) = A273365 n

end A273365

/-! ## A273365.P16965627043196940662

`∑[(5-(-1)^n)*n]`
-/

namespace A273365.P16965627043196940662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - (-1) ^ n) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273365.P16965627043196940662

namespace A273365

/-- `∑[(5-(-1)^n)*n]` -/
def P16965627043196940662.Spec : Prop :=
  ∀ n, P16965627043196940662.a n = A273365 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16965627043196940662.correct : P16965627043196940662.Spec := by
  sequence_tactic Tactics.keepers_merged [A273365] [A273365.P16965627043196940662.f1, A273365.P16965627043196940662.a, A273365.P1572173019296041654.a] []

end A273365

/-! ## A273365.P8847333283778571154

`2*∑[n*(2+n%2)]`
-/

namespace A273365.P8847333283778571154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 + n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273365.P8847333283778571154

namespace A273365

/-- `2*∑[n*(2+n%2)]` -/
def P8847333283778571154.Spec : Prop :=
  ∀ n, (P8847333283778571154.a n : ℤ) = A273365 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8847333283778571154.correct : P8847333283778571154.Spec := by
  sequence_tactic Tactics.keepers_merged [A273365] [A273365.P8847333283778571154.f1, A273365.P8847333283778571154.a, A273365.P1572173019296041654.a] []

end A273365

/-! ## A273365.P16957409017693877507

`2*∑[gcd(2*n, ∑[2*n])+n]`
-/

namespace A273365.P16957409017693877507
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (∑ j ∈ Finset.range (n + 1), f2 j) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273365.P16957409017693877507

namespace A273365

/-- `2*∑[gcd(2*n, ∑[2*n])+n]` -/
def P16957409017693877507.Spec : Prop :=
  ∀ n, (P16957409017693877507.a n : ℤ) = A273365 n

end A273365

/-! ## A273365.P15071465587928287301

`2*n+a(n-1)+lcm(4, 2*n)` with `a(0)=0`
-/

namespace A273365.P15071465587928287301
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 * n + (a (n - 1) + Nat.lcm 4 (2 * n))

end

end A273365.P15071465587928287301

namespace A273365

/-- `2*n+a(n-1)+lcm(4, 2*n)` -/
def P15071465587928287301.Spec : Prop :=
  ∀ n, (P15071465587928287301.a n : ℤ) = A273365 n

end A273365

/-! ## A273365.P14140525547004003196

`2*A036666(n+1)`
-/

namespace A273365.P14140525547004003196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A036666 (n + 1)

end

end A273365.P14140525547004003196

namespace A273365

/-- `2*A036666(n+1)` -/
def P14140525547004003196.Spec : Prop :=
  ∀ n, P14140525547004003196.a n = A273365 n

end A273365

/-! ## A273365.P12970263347326150298

`A274681(n+1)+∑[n]`
-/

namespace A273365.P12970263347326150298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274681 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A273365.P12970263347326150298

namespace A273365

/-- `A274681(n+1)+∑[n]` -/
def P12970263347326150298.Spec : Prop :=
  ∀ n, P12970263347326150298.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12970263347326150298.correct : P12970263347326150298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P12970263347326150298.f1, A273365.P12970263347326150298.a, A273365.P1572173019296041654.a] [A274681, A274681.P2725577045291139682.a]

end A273365

/-! ## A273365.P6782625474331330625

`2*(A152749(n)+∑[n])`
-/

namespace A273365.P6782625474331330625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A152749 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A273365.P6782625474331330625

namespace A273365

/-- `2*(A152749(n)+∑[n])` -/
def P6782625474331330625.Spec : Prop :=
  ∀ n, P6782625474331330625.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6782625474331330625.correct : P6782625474331330625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P6782625474331330625.f1, A273365.P6782625474331330625.a, A273365.P1572173019296041654.a] [A152749, A152749.P4696317421695613639.a]

end A273365

/-! ## A273365.P5305548021514319237

`Δ[n²]²-A186424(n)`
-/

namespace A273365.P5305548021514319237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 - A186424 n

end

end A273365.P5305548021514319237

namespace A273365

/-- `Δ[n²]²-A186424(n)` -/
def P5305548021514319237.Spec : Prop :=
  ∀ n, P5305548021514319237.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5305548021514319237.correct : P5305548021514319237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P5305548021514319237.f1, A273365.P5305548021514319237.a, A273365.P1572173019296041654.a] [A186424, A186424.P2436616549515763155.a]

end A273365

/-! ## A273365.P10062107136801068005

`2*(A298950(n+1)-1)`
-/

namespace A273365.P10062107136801068005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A298950 (n + 1) - 1)

end

end A273365.P10062107136801068005

namespace A273365

/-- `2*(A298950(n+1)-1)` -/
def P10062107136801068005.Spec : Prop :=
  ∀ n, P10062107136801068005.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10062107136801068005.correct : P10062107136801068005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P10062107136801068005.a, A273365.P1572173019296041654.a] [A298950, A298950.P17304342276090503532.a]

end A273365

/-! ## A273365.P15823655914880452889

`A057029(n+1)+∑[n]-1`
-/

namespace A273365.P15823655914880452889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057029 (n + 1) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A273365.P15823655914880452889

namespace A273365

/-- `A057029(n+1)+∑[n]-1` -/
def P15823655914880452889.Spec : Prop :=
  ∀ n, P15823655914880452889.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15823655914880452889.correct : P15823655914880452889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P15823655914880452889.f1, A273365.P15823655914880452889.a, A273365.P1572173019296041654.a] [A057029, A057029.P9610619339875686180.a]

end A273365

/-! ## A273365.P2214708093689881568

`A062717(n+1)+∑[2*n]`
-/

namespace A273365.P2214708093689881568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062717 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A273365.P2214708093689881568

namespace A273365

/-- `A062717(n+1)+∑[2*n]` -/
def P2214708093689881568.Spec : Prop :=
  ∀ n, P2214708093689881568.a n = A273365 n

end A273365

/-! ## A273365.P3761137648490854688

`2*(A008794(n+1)+n²+n)`
-/

namespace A273365.P3761137648490854688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008794 (n + 1) + (n ^ 2 + n : ℤ))

end

end A273365.P3761137648490854688

namespace A273365

/-- `2*(A008794(n+1)+n²+n)` -/
def P3761137648490854688.Spec : Prop :=
  ∀ n, P3761137648490854688.a n = A273365 n

end A273365

/-! ## A273365.P8019294815387213598

`A028895(n)+A001057(n)`
-/

namespace A273365.P8019294815387213598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028895 n + A001057 n

end

end A273365.P8019294815387213598

namespace A273365

/-- `A028895(n)+A001057(n)` -/
def P8019294815387213598.Spec : Prop :=
  ∀ n, P8019294815387213598.a n = A273365 n

end A273365

/-! ## A273365.P442449488031920437

`A074378(n)+A045943(n)`
-/

namespace A273365.P442449488031920437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074378 n + A045943 n

end

end A273365.P442449488031920437

namespace A273365

/-- `A074378(n)+A045943(n)` -/
def P442449488031920437.Spec : Prop :=
  ∀ n, P442449488031920437.a n = A273365 n

end A273365

/-! ## A273365.P5141882882391694105

`A147875(n)+A014682(n)`
-/

namespace A273365.P5141882882391694105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147875 n + A014682 n

end

end A273365.P5141882882391694105

namespace A273365

/-- `A147875(n)+A014682(n)` -/
def P5141882882391694105.Spec : Prop :=
  ∀ n, P5141882882391694105.a n = A273365 n

end A273365

/-! ## A273365.P18359838616276479041

`A195015(n)+A066104(n)`
-/

namespace A273365.P18359838616276479041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195015 n + A066104 n

end

end A273365.P18359838616276479041

namespace A273365

/-- `A195015(n)+A066104(n)` -/
def P18359838616276479041.Spec : Prop :=
  ∀ n, P18359838616276479041.a n = A273365 n

end A273365

/-! ## A273365.P9045237410497866237

`A289870(n)+A212959(n)`
-/

namespace A273365.P9045237410497866237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289870 n + A212959 n

end

end A273365.P9045237410497866237

namespace A273365

/-- `A289870(n)+A212959(n)` -/
def P9045237410497866237.Spec : Prop :=
  ∀ n, P9045237410497866237.a n = A273365 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9045237410497866237.correct : P9045237410497866237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273365] [A273365.P9045237410497866237.a, A273365.P1572173019296041654.a] [A212959, A212959.P16860923990420999479.a, A289870, A289870.P8136116674077468676.a, A002378, A002378.P6342434596694243671.a, A193356, A193356.P18165301230396846274.a]

end A273365

/-!
# A273366: a(n) = 10*n^2 + 10*n + 2.

The programs for A273366, the canonical program `A273366.P15027353470211613559` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273366 has offset 0).

The definition of A273366 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*n²+10*n+2` (program `A273366.P15027353470211613559`, by `A273366.P15027353470211613559.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A273366.P17543972984484078709

`ogf((2+16x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A273366.P17543972984484078709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 16, 2] [1, -3, 3, -1] n

end

end A273366.P17543972984484078709

namespace A273366

/-- `ogf((2+16x+2x^2)/(1-3x+3x^2-x^3))` -/
def P17543972984484078709.Spec : Prop :=
  ∀ n, P17543972984484078709.a n = A273366 n

/-- Found by the tactic `generating_function`. -/
theorem P17543972984484078709.correct : P17543972984484078709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273366, Nat.add_sub_cancel, A273366.P17543972984484078709.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273366

/-! ## A273366.P15027353470211613559

`10*n²+10*n+2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273366

/-- `10*n²+10*n+2` -/
def P15027353470211613559.Spec : Prop :=
  ∀ n, (P15027353470211613559.a n : ℤ) = A273366 n

theorem P15027353470211613559.correct : P15027353470211613559.Spec := by
  intro n
  simp only [A273366]

end A273366

/-! ## A273366.P4259119330390466205

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=2, a(1)=22, a(2)=62`
-/

namespace A273366.P4259119330390466205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 22, 62] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A273366.P4259119330390466205

namespace A273366

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P4259119330390466205.Spec : Prop :=
  ∀ n, P4259119330390466205.a n = A273366 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4259119330390466205.correct : P4259119330390466205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A273366, Nat.add_sub_cancel, A273366.P4259119330390466205.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A273366, Nat.add_sub_cancel, A273366.P4259119330390466205.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A273366

/-! ## A273366.P13982494531938054963

`2*A062786(n+1)`
-/

namespace A273366.P13982494531938054963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A062786 (n + 1)

end

end A273366.P13982494531938054963

namespace A273366

/-- `2*A062786(n+1)` -/
def P13982494531938054963.Spec : Prop :=
  ∀ n, P13982494531938054963.a n = A273366 n

/-- Found by the tactic `unfold_references`. -/
theorem P13982494531938054963.correct : P13982494531938054963.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P13982494531938054963.a, A273366.P15027353470211613559.a, A062786, A062786.P7119948337593956357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P14419096783733624718

`or(2, ∑[20*n])`
-/

namespace A273366.P14419096783733624718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273366.P14419096783733624718

namespace A273366

/-- `or(2, ∑[20*n])` -/
def P14419096783733624718.Spec : Prop :=
  ∀ n, (P14419096783733624718.a n : ℤ) = A273366 n

end A273366

/-! ## A273366.P354584155195498429

`xor(2, ∑[20*n])`
-/

namespace A273366.P354584155195498429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273366.P354584155195498429

namespace A273366

/-- `xor(2, ∑[20*n])` -/
def P354584155195498429.Spec : Prop :=
  ∀ n, (P354584155195498429.a n : ℤ) = A273366 n

end A273366

/-! ## A273366.P7813536232986793384

`20*C(n+1, 2)+2`
-/

namespace A273366.P7813536232986793384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20 * Nat.choose (n + 1) 2 + 2

end

end A273366.P7813536232986793384

namespace A273366

/-- `20*C(n+1, 2)+2` -/
def P7813536232986793384.Spec : Prop :=
  ∀ n, (P7813536232986793384.a n : ℤ) = A273366 n

/-- Found by the tactic `unfold_references`. -/
theorem P7813536232986793384.correct : P7813536232986793384.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P7813536232986793384.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P7259495564984386509

`∑[a(n-1)+20]` with `a(0)=2, a(1)=20`
-/

namespace A273366.P7259495564984386509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 20] fun n f1 =>
  f1 (n - 1) + 20

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273366.P7259495564984386509

namespace A273366

/-- `∑[a(n-1)+20]` -/
def P7259495564984386509.Spec : Prop :=
  ∀ n, (P7259495564984386509.a n : ℤ) = A273366 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7259495564984386509.correct : P7259495564984386509.Spec := by
  sequence_tactic Tactics.keepers_merged [A273366] [A273366.P7259495564984386509.f1, A273366.P7259495564984386509.a, A273366.P15027353470211613559.a] []

end A273366

/-! ## A273366.P1325656858572691405

`a(n-1)+20*n` with `a(0)=2`
-/

namespace A273366.P1325656858572691405
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + 20 * n

end

end A273366.P1325656858572691405

namespace A273366

/-- `a(n-1)+20*n` -/
def P1325656858572691405.Spec : Prop :=
  ∀ n, (P1325656858572691405.a n : ℤ) = A273366 n

/-- Found by the tactic `induction_first_order`. -/
theorem P1325656858572691405.correct : P1325656858572691405.Spec := by
  intro n
  induction n with
  | zero => simp [A273366, A273366.P1325656858572691405.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A273366, Nat.add_sub_cancel, A273366.P1325656858572691405.a, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A273366

/-! ## A273366.P6448647177644276078

`2-∑[a(n-1)-20]` with `a(0)=0`
-/

namespace A273366.P6448647177644276078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273366.P6448647177644276078

namespace A273366

/-- `2-∑[a(n-1)-20]` -/
def P6448647177644276078.Spec : Prop :=
  ∀ n, P6448647177644276078.a n = A273366 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6448647177644276078.correct : P6448647177644276078.Spec := by
  sequence_tactic Tactics.keepers_merged [A273366] [A273366.P6448647177644276078.f1, A273366.P6448647177644276078.a, A273366.P15027353470211613559.a] []

end A273366

/-! ## A273366.P17283558493633775104

`2*(5*lcm(n, n+1)+1)`
-/

namespace A273366.P17283558493633775104
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (5 * Nat.lcm n (n + 1) + 1)

end

end A273366.P17283558493633775104

namespace A273366

/-- `2*(5*lcm(n, n+1)+1)` -/
def P17283558493633775104.Spec : Prop :=
  ∀ n, (P17283558493633775104.a n : ℤ) = A273366 n

end A273366

/-! ## A273366.P10469910741598340369

`2*(A124080(n)+1)`
-/

namespace A273366.P10469910741598340369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A124080 n + 1)

end

end A273366.P10469910741598340369

namespace A273366

/-- `2*(A124080(n)+1)` -/
def P10469910741598340369.Spec : Prop :=
  ∀ n, P10469910741598340369.a n = A273366 n

/-- Found by the tactic `unfold_references`. -/
theorem P10469910741598340369.correct : P10469910741598340369.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P10469910741598340369.a, A273366.P15027353470211613559.a, A124080, A124080.P13908832204994963490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P18438563533766275766

`A193448(n+1)/2`
-/

namespace A273366.P18438563533766275766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193448 (n + 1) : ℚ) / 2

end

end A273366.P18438563533766275766

namespace A273366

/-- `A193448(n+1)/2` -/
def P18438563533766275766.Spec : Prop :=
  ∀ n, P18438563533766275766.a n = (A273366 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18438563533766275766.correct : P18438563533766275766.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P18438563533766275766.a, A273366.P15027353470211613559.a, A193448, A193448.P11663024226554784206.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P8566365338672895396

`lcm(2, ∑[A008592(n)]+1)`
-/

namespace A273366.P8566365338672895396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A273366.P8566365338672895396

namespace A273366

/-- `lcm(2, ∑[A008592(n)]+1)` -/
def P8566365338672895396.Spec : Prop :=
  ∀ n, (P8566365338672895396.a n : ℤ) = A273366 n

end A273366

/-! ## A273366.P11199242451779647217

`2*(A033570(n)-n²)`
-/

namespace A273366.P11199242451779647217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A033570 n - (n ^ 2 : ℤ))

end

end A273366.P11199242451779647217

namespace A273366

/-- `2*(A033570(n)-n²)` -/
def P11199242451779647217.Spec : Prop :=
  ∀ n, P11199242451779647217.a n = A273366 n

/-- Found by the tactic `unfold_references`. -/
theorem P11199242451779647217.correct : P11199242451779647217.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P11199242451779647217.a, A273366.P15027353470211613559.a, A033570, A033570.P8308357737011808276.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P6439122458330967342

`2*(∑[A017281(n)]-n)`
-/

namespace A273366.P6439122458330967342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ))

end

end A273366.P6439122458330967342

namespace A273366

/-- `2*(∑[A017281(n)]-n)` -/
def P6439122458330967342.Spec : Prop :=
  ∀ n, P6439122458330967342.a n = A273366 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6439122458330967342.correct : P6439122458330967342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273366] [A273366.P6439122458330967342.f1, A273366.P6439122458330967342.a, A273366.P15027353470211613559.a] [A017281, A017281.P12372910670058171543.a]

end A273366

/-! ## A273366.P9925882228393496537

`(A195317(n+1)+3)/2`
-/

namespace A273366.P9925882228393496537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195317 (n + 1) + 3 : ℚ) / 2

end

end A273366.P9925882228393496537

namespace A273366

/-- `(A195317(n+1)+3)/2` -/
def P9925882228393496537.Spec : Prop :=
  ∀ n, P9925882228393496537.a n = (A273366 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9925882228393496537.correct : P9925882228393496537.Spec := by
  intro n
  simp only [A273366, Nat.add_sub_cancel, A273366.P9925882228393496537.a, A273366.P15027353470211613559.a, A195317, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A273366

/-! ## A273366.P8319598677869306853

`A109119(n)%A164015(n)`
-/

namespace A273366.P8319598677869306853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109119 n) (A164015 n)

end

end A273366.P8319598677869306853

namespace A273366

/-- `A109119(n)%A164015(n)` -/
def P8319598677869306853.Spec : Prop :=
  ∀ n, P8319598677869306853.a n = A273366 n

end A273366

/-! ## A273366.P11235968196680832954

`gcd(A109119(n), A193448(n+1))`
-/

namespace A273366.P11235968196680832954
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109119 n) (A193448 (n + 1))

end

end A273366.P11235968196680832954

namespace A273366

/-- `gcd(A109119(n), A193448(n+1))` -/
def P11235968196680832954.Spec : Prop :=
  ∀ n, (P11235968196680832954.a n : ℤ) = A273366 n

end A273366

/-! ## A273366.P15454956290297572758

`2*Δ[A004466(n)]`
-/

namespace A273366.P15454956290297572758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004466 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A273366.P15454956290297572758

namespace A273366

/-- `2*Δ[A004466(n)]` -/
def P15454956290297572758.Spec : Prop :=
  ∀ n, P15454956290297572758.a n = A273366 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15454956290297572758.correct : P15454956290297572758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273366] [A273366.P15454956290297572758.f1, A273366.P15454956290297572758.a, A273366.P15027353470211613559.a] [A004466, A004466.P11767468550851547535.a]

end A273366

/-!
# A273367: Numbers k such that 10*k+6 is a perfect square.

The programs for A273367, the canonical program `A273367.P5019708952506962620` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273367 has offset 0).

The definition of A273367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273367.P5085123551946641622

`ogf((1+2x+14x^2+2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A273367.P5085123551946641622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 14, 2, 1] [1, -1, -2, 2, 1, -1] n

end

end A273367.P5085123551946641622

namespace A273367

/-- `ogf((1+2x+14x^2+2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5085123551946641622.Spec : Prop :=
  ∀ n, P5085123551946641622.a n = A273367 n

/-- Found by the tactic `generating_function`. -/
theorem P5085123551946641622.correct : P5085123551946641622.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273367, Nat.add_sub_cancel, A273367.P5085123551946641622.a, A273367.P5019708952506962620.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273367

/-! ## A273367.P5019708952506962620

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=19, a(3)=25, a(4)=57`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273367

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P5019708952506962620.Spec : Prop :=
  ∀ n, P5019708952506962620.a n = A273367 n

theorem P5019708952506962620.correct : P5019708952506962620.Spec := by
  intro n
  simp only [A273367]

end A273367

/-! ## A273367.P11546560518770467706

`∑[2*n*gcd(2, n)²]+1`
-/

namespace A273367.P11546560518770467706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n * Nat.gcd 2 n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A273367.P11546560518770467706

namespace A273367

/-- `∑[2*n*gcd(2, n)²]+1` -/
def P11546560518770467706.Spec : Prop :=
  ∀ n, (P11546560518770467706.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P4791487822766442934

`∑[2*n*gcd(4, n%2)]+1`
-/

namespace A273367.P4791487822766442934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.gcd 4 (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A273367.P4791487822766442934

namespace A273367

/-- `∑[2*n*gcd(4, n%2)]+1` -/
def P4791487822766442934.Spec : Prop :=
  ∀ n, (P4791487822766442934.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P15981491383010366137

`∑[2*n*a(and(1, n+1))²]` with `a(0)=1`
-/

namespace A273367.P15981491383010366137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * n * f1 (Nat.land 1 (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273367.P15981491383010366137

namespace A273367

/-- `∑[2*n*a(and(1, n+1))²]` -/
def P15981491383010366137.Spec : Prop :=
  ∀ n, (P15981491383010366137.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P15795193706406244093

`∑[2*n*(char[2*n]+1)²]+1`
-/

namespace A273367.P15795193706406244093
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * ((if ∃ j, f2 j = n then 1 else 0) + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A273367.P15795193706406244093

namespace A273367

/-- `∑[2*n*(char[2*n]+1)²]+1` -/
def P15795193706406244093.Spec : Prop :=
  ∀ n, (P15795193706406244093.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P1154275644893770559

`∑[2*n*gcd(a(n-1)², n²)]` with `a(0)=1`
-/

namespace A273367.P1154275644893770559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * n * Nat.gcd (f1 (n - 1) ^ 2) (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273367.P1154275644893770559

namespace A273367

/-- `∑[2*n*gcd(a(n-1)², n²)]` -/
def P1154275644893770559.Spec : Prop :=
  ∀ n, (P1154275644893770559.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P14465275101540806130

`or(1, 2*A195162(n))`
-/

namespace A273367.P14465275101540806130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * A195162 n)

end

end A273367.P14465275101540806130

namespace A273367

/-- `or(1, 2*A195162(n))` -/
def P14465275101540806130.Spec : Prop :=
  ∀ n, P14465275101540806130.a n = A273367 n

end A273367

/-! ## A273367.P2944457035186999477

`∑[A195161(A028310(n))+A195161(n)]`
-/

namespace A273367.P2944457035186999477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195161 (A028310 n).toNat + A195161 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273367.P2944457035186999477

namespace A273367

/-- `∑[A195161(A028310(n))+A195161(n)]` -/
def P2944457035186999477.Spec : Prop :=
  ∀ n, P2944457035186999477.a n = A273367 n

end A273367

/-! ## A273367.P16639822177579554497

`A033437(A047221(n+1))`
-/

namespace A273367.P16639822177579554497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033437 (A047221 (n + 1)).toNat

end

end A273367.P16639822177579554497

namespace A273367

/-- `A033437(A047221(n+1))` -/
def P16639822177579554497.Spec : Prop :=
  ∀ n, P16639822177579554497.a n = A273367 n

end A273367

/-! ## A273367.P13792024064923693777

`∑[A004277(3*n*char[2*n]+n)]`
-/

namespace A273367.P13792024064923693777
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (3 * n * (if ∃ j, f2 j = n then 1 else 0) + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273367.P13792024064923693777

namespace A273367

/-- `∑[A004277(3*n*char[2*n]+n)]` -/
def P13792024064923693777.Spec : Prop :=
  ∀ n, P13792024064923693777.a n = A273367 n

end A273367

/-! ## A273367.P15601529403857023001

`A056865(A090773(n+1))`
-/

namespace A273367.P15601529403857023001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056865 (A090773 (n + 1)).toNat

end

end A273367.P15601529403857023001

namespace A273367

/-- `A056865(A090773(n+1))` -/
def P15601529403857023001.Spec : Prop :=
  ∀ n, P15601529403857023001.a n = A273367 n

end A273367

/-! ## A273367.P13805442794950680752

`∑[A028310(2*A195161(n))]`
-/

namespace A273367.P13805442794950680752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (2 * A195161 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273367.P13805442794950680752

namespace A273367

/-- `∑[A028310(2*A195161(n))]` -/
def P13805442794950680752.Spec : Prop :=
  ∀ n, P13805442794950680752.a n = A273367 n

end A273367

/-! ## A273367.P5415248844401011936

`∩[2*n+1, floor((n+3)²/10)]`
-/

namespace A273367.P5415248844401011936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 3) ^ 2 : ℚ) / 10⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273367.P5415248844401011936

namespace A273367

/-- `∩[2*n+1, floor((n+3)²/10)]` -/
def P5415248844401011936.Spec : Prop :=
  ∀ n, (P5415248844401011936.a n : ℤ) = A273367 n

end A273367

/-! ## A273367.P15842065580954439895

`A002081(n²)-a(n-1)` with `a(0)=1`
-/

namespace A273367.P15842065580954439895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002081 (n ^ 2) - a (n - 1)

end

end A273367.P15842065580954439895

namespace A273367

/-- `A002081(n²)-a(n-1)` -/
def P15842065580954439895.Spec : Prop :=
  ∀ n, P15842065580954439895.a n = A273367 n

end A273367

/-!
# A273368: Numbers k such that 10*k+9 is a perfect square.

The programs for A273368, the canonical program `A273368.P9948727436950837733` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273368 has offset 0).

The definition of A273368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273368.P10321035800161586859

`ogf((4x+12x^2+4x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A273368.P10321035800161586859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 12, 4] [1, -1, -2, 2, 1, -1] n

end

end A273368.P10321035800161586859

namespace A273368

/-- `ogf((4x+12x^2+4x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P10321035800161586859.Spec : Prop :=
  ∀ n, P10321035800161586859.a n = A273368 n

/-- Found by the tactic `generating_function`. -/
theorem P10321035800161586859.correct : P10321035800161586859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273368, Nat.add_sub_cancel, A273368.P10321035800161586859.a, A273368.P9948727436950837733.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273368

/-! ## A273368.P9948727436950837733

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=16, a(3)=28, a(4)=52`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A273368

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P9948727436950837733.Spec : Prop :=
  ∀ n, P9948727436950837733.a n = A273368 n

theorem P9948727436950837733.correct : P9948727436950837733.Spec := by
  intro n
  simp only [A273368]

end A273368

/-! ## A273368.P677880051809931659

`4*A085787(n)`
-/

namespace A273368.P677880051809931659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A085787 n

end

end A273368.P677880051809931659

namespace A273368

/-- `4*A085787(n)` -/
def P677880051809931659.Spec : Prop :=
  ∀ n, P677880051809931659.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P677880051809931659.correct : P677880051809931659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P677880051809931659.a, A273368.P9948727436950837733.a] [A085787, A085787.P15793213974452487297.a]

end A273368

/-! ## A273368.P14592966909881929086

`∑[C(4, gcd(2, n))*n]`
-/

namespace A273368.P14592966909881929086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (Nat.gcd 2 n) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273368.P14592966909881929086

namespace A273368

/-- `∑[C(4, gcd(2, n))*n]` -/
def P14592966909881929086.Spec : Prop :=
  ∀ n, (P14592966909881929086.a n : ℤ) = A273368 n

end A273368

/-! ## A273368.P2709715876933695305

`∑[(5+(-1)^n)*n]`
-/

namespace A273368.P2709715876933695305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 + (-1) ^ n) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273368.P2709715876933695305

namespace A273368

/-- `∑[(5+(-1)^n)*n]` -/
def P2709715876933695305.Spec : Prop :=
  ∀ n, P2709715876933695305.a n = A273368 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2709715876933695305.correct : P2709715876933695305.Spec := by
  sequence_tactic Tactics.keepers_merged [A273368] [A273368.P2709715876933695305.f1, A273368.P2709715876933695305.a, A273368.P9948727436950837733.a] []

end A273368

/-! ## A273368.P8027097344326129748

`2*∑[n*(and(1, n+1)+2)]`
-/

namespace A273368.P8027097344326129748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.land 1 (n + 1) + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273368.P8027097344326129748

namespace A273368

/-- `2*∑[n*(and(1, n+1)+2)]` -/
def P8027097344326129748.Spec : Prop :=
  ∀ n, (P8027097344326129748.a n : ℤ) = A273368 n

end A273368

/-! ## A273368.P429717600739992860

`4*∑[2*n-lcm(2, n)/2]`
-/

namespace A273368.P429717600739992860
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) - (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A273368.P429717600739992860

namespace A273368

/-- `4*∑[2*n-lcm(2, n)/2]` -/
def P429717600739992860.Spec : Prop :=
  ∀ n, P429717600739992860.a n = (A273368 n : ℚ)

end A273368

/-! ## A273368.P4557378793650021418

`A220082(n+1)-1`
-/

namespace A273368.P4557378793650021418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220082 (n + 1) - 1

end

end A273368.P4557378793650021418

namespace A273368

/-- `A220082(n+1)-1` -/
def P4557378793650021418.Spec : Prop :=
  ∀ n, P4557378793650021418.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4557378793650021418.correct : P4557378793650021418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P4557378793650021418.a, A273368.P9948727436950837733.a] [A220082, A220082.P4767613609164849461.a, A085787, A085787.P15793213974452487297.a]

end A273368

/-! ## A273368.P7349524538228850708

`2*(A247643(n)-1)`
-/

namespace A273368.P7349524538228850708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A247643 n - 1)

end

end A273368.P7349524538228850708

namespace A273368

/-- `2*(A247643(n)-1)` -/
def P7349524538228850708.Spec : Prop :=
  ∀ n, P7349524538228850708.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7349524538228850708.correct : P7349524538228850708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P7349524538228850708.a, A273368.P9948727436950837733.a] [A247643, A247643.P12201572840659621056.a]

end A273368

/-! ## A273368.P5004442910659130600

`2*(A239767(n)+n)`
-/

namespace A273368.P5004442910659130600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A239767 n + (n : ℤ))

end

end A273368.P5004442910659130600

namespace A273368

/-- `2*(A239767(n)+n)` -/
def P5004442910659130600.Spec : Prop :=
  ∀ n, P5004442910659130600.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5004442910659130600.correct : P5004442910659130600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P5004442910659130600.a, A273368.P9948727436950837733.a] [A239767, A239767.P8059181146750177776.a]

end A273368

/-! ## A273368.P17657631270719276083

`A299645(n+1)+∑[n]`
-/

namespace A273368.P17657631270719276083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299645 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A273368.P17657631270719276083

namespace A273368

/-- `A299645(n+1)+∑[n]` -/
def P17657631270719276083.Spec : Prop :=
  ∀ n, P17657631270719276083.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17657631270719276083.correct : P17657631270719276083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P17657631270719276083.f1, A273368.P17657631270719276083.a, A273368.P9948727436950837733.a] [A299645, A299645.P15618354668102227947.a]

end A273368

/-! ## A273368.P12975924991160593088

`∑[n]+A213399(n)-1`
-/

namespace A273368.P12975924991160593088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A213399 n - 1)

end

end A273368.P12975924991160593088

namespace A273368

/-- `∑[n]+A213399(n)-1` -/
def P12975924991160593088.Spec : Prop :=
  ∀ n, P12975924991160593088.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12975924991160593088.correct : P12975924991160593088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P12975924991160593088.f1, A273368.P12975924991160593088.a, A273368.P9948727436950837733.a] [A213399, A213399.P2825780221275054206.a]

end A273368

/-! ## A273368.P2975362008184495008

`Δ[n²]²-A319384(n)`
-/

namespace A273368.P2975362008184495008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 - A319384 n

end

end A273368.P2975362008184495008

namespace A273368

/-- `Δ[n²]²-A319384(n)` -/
def P2975362008184495008.Spec : Prop :=
  ∀ n, P2975362008184495008.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2975362008184495008.correct : P2975362008184495008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P2975362008184495008.f1, A273368.P2975362008184495008.a, A273368.P9948727436950837733.a] [A319384, A319384.P10157944300359546244.a]

end A273368

/-! ## A273368.P8215513862645386199

`4*(A111711(n+1)-1)`
-/

namespace A273368.P8215513862645386199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A111711 (n + 1) - 1)

end

end A273368.P8215513862645386199

namespace A273368

/-- `4*(A111711(n+1)-1)` -/
def P8215513862645386199.Spec : Prop :=
  ∀ n, P8215513862645386199.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8215513862645386199.correct : P8215513862645386199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P8215513862645386199.a, A273368.P9948727436950837733.a] [A111711, A111711.P3275032020224457499.a]

end A273368

/-! ## A273368.P8941546048916008982

`2*(A001082(n+1)+∑[n])`
-/

namespace A273368.P8941546048916008982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001082 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A273368.P8941546048916008982

namespace A273368

/-- `2*(A001082(n+1)+∑[n])` -/
def P8941546048916008982.Spec : Prop :=
  ∀ n, P8941546048916008982.a n = A273368 n

end A273368

/-! ## A273368.P3470865650311260114

`2*A032526(n)-a(n-1)` with `a(0)=0`
-/

namespace A273368.P3470865650311260114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * A032526 n - a (n - 1)

end

end A273368.P3470865650311260114

namespace A273368

/-- `2*A032526(n)-a(n-1)` -/
def P3470865650311260114.Spec : Prop :=
  ∀ n, P3470865650311260114.a n = A273368 n

end A273368

/-! ## A273368.P14952917101690100460

`A046092(floor(n/2))+∑[4*n]`
-/

namespace A273368.P14952917101690100460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 ⌊(n : ℚ) / 2⌋.toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A273368.P14952917101690100460

namespace A273368

/-- `A046092(floor(n/2))+∑[4*n]` -/
def P14952917101690100460.Spec : Prop :=
  ∀ n, P14952917101690100460.a n = A273368 n

end A273368

/-! ## A273368.P6786493557854803120

`∑[3*n+2*n]-A001057(n)`
-/

namespace A273368.P6786493557854803120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A001057 n

end

end A273368.P6786493557854803120

namespace A273368

/-- `∑[3*n+2*n]-A001057(n)` -/
def P6786493557854803120.Spec : Prop :=
  ∀ n, P6786493557854803120.a n = A273368 n

end A273368

/-! ## A273368.P602716077924094717

`A074377(n)+A045943(n)`
-/

namespace A273368.P602716077924094717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074377 n + A045943 n

end

end A273368.P602716077924094717

namespace A273368

/-- `A074377(n)+A045943(n)` -/
def P602716077924094717.Spec : Prop :=
  ∀ n, P602716077924094717.a n = A273368 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P602716077924094717.correct : P602716077924094717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273368] [A273368.P602716077924094717.a, A273368.P9948727436950837733.a] [A045943, A045943.P17051650107671239344.a, A074377, A074377.P7456188805974773570.a]

end A273368

/-! ## A273368.P15719525160591785664

`A130472(n)+A028895(n)`
-/

namespace A273368.P15719525160591785664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 n + A028895 n

end

end A273368.P15719525160591785664

namespace A273368

/-- `A130472(n)+A028895(n)` -/
def P15719525160591785664.Spec : Prop :=
  ∀ n, P15719525160591785664.a n = A273368 n

end A273368

/-!
# A273370: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 822", based on the 5-celled von Neumann neighborhood.

The programs for A273370, there is no canonical definition to state claims against.
-/

/-! ## A273370.P9412910545438431710

`Δ[A269918(n)]`
-/

namespace A273370.P9412910545438431710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273370.P9412910545438431710

/-! ## A273370.P8802534796854385879

`A269918(1+n)-A269918(n)`
-/

namespace A273370.P8802534796854385879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269918 (1 + n) - A269918 n

end

end A273370.P8802534796854385879

/-!
# A273371: Numbers k such that (17*10^k - 77)/3 is prime.

The programs for A273371, there is no canonical definition to state claims against.
-/

/-! ## A273371.P16214296214466699909

`A247371(A032210(n))+ceil(n²/2)`
-/

namespace A273371.P16214296214466699909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247371 (A032210 n).toNat + ⌈(n ^ 2 : ℚ) / 2⌉

end

end A273371.P16214296214466699909

/-! ## A273371.P1494611092893148620

`A005135(A301987(n+1))+ceil(n²/2)`
-/

namespace A273371.P1494611092893148620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005135 (A301987 (n + 1)).toNat + ⌈(n ^ 2 : ℚ) / 2⌉

end

end A273371.P1494611092893148620

/-! ## A273371.P8420550396665287403

`A003557(A020114(n))+A000982(n)`
-/

namespace A273371.P8420550396665287403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A020114 n).toNat + A000982 n

end

end A273371.P8420550396665287403

/-! ## A273371.P15950176345305195332

`A305936(A000032(n))+A000982(n)`
-/

namespace A273371.P15950176345305195332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305936 (A000032 n).toNat + A000982 n

end

end A273371.P15950176345305195332

/-! ## A273371.P3706207430568300454

`A195825(A354169(n))+A000982(n)`
-/

namespace A273371.P3706207430568300454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195825 (A354169 n).toNat + A000982 n

end

end A273371.P3706207430568300454

/-!
# A273372: Squares ending in digit 1.

The programs for A273372, the canonical program `A273372.P18405287860827872062` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273372 has offset 1).

The definition of A273372 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273372.P18405287860827872062

`ogf((1+80x+38x^2+80x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273372

/-- `ogf((1+80x+38x^2+80x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P18405287860827872062.Spec : Prop :=
  ∀ n, P18405287860827872062.a n = A273372 (n + 1)

theorem P18405287860827872062.correct : P18405287860827872062.Spec := by
  intro n
  simp only [A273372, Nat.add_sub_cancel]

end A273372

/-! ## A273372.P13880896169644368820

`(5*(n+1)-5/2+3/2*(-1)^(n+1))²`
-/

namespace A273372.P13880896169644368820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * (n + 1) : ℚ) - (5 : ℚ) / 2 + (3 : ℚ) / 2 * ((-1) ^ (n + 1) : ℚ)) ^ 2

end

end A273372.P13880896169644368820

namespace A273372

/-- `(5*(n+1)-5/2+3/2*(-1)^(n+1))²` -/
def P13880896169644368820.Spec : Prop :=
  ∀ n, P13880896169644368820.a n = (A273372 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13880896169644368820.correct : P13880896169644368820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273372, Nat.add_sub_cancel, A273372.P13880896169644368820.a, A273372.P18405287860827872062.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273372

/-! ## A273372.P10127254976926377357

`filter[n², #%10]`
-/

namespace A273372.P10127254976926377357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 10 = 1) n)

end

end A273372.P10127254976926377357

namespace A273372

/-- `filter[n², #%10]` -/
def P10127254976926377357.Spec : Prop :=
  ∀ n, (P10127254976926377357.a n : ℤ) = A273372 (n + 1)

end A273372

/-! ## A273372.P9050000917952053268

`∑[10-a(n-1)]²` with `a(0)=1, a(1)=8`
-/

namespace A273372.P9050000917952053268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273372.P9050000917952053268

namespace A273372

/-- `∑[10-a(n-1)]²` -/
def P9050000917952053268.Spec : Prop :=
  ∀ n, P9050000917952053268.a n = A273372 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9050000917952053268.correct : P9050000917952053268.Spec := by
  sequence_tactic Tactics.keepers_merged [A273372] [A273372.P9050000917952053268.f1, A273372.P9050000917952053268.a, A273372.P18405287860827872062.a] []

end A273372

/-! ## A273372.P6060045029058565111

`(record[and(n+1, -7)]+n)²`
-/

namespace A273372.P6060045029058565111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)) ^ 2

end

end A273372.P6060045029058565111

namespace A273372

/-- `(record[and(n+1, -7)]+n)²` -/
def P6060045029058565111.Spec : Prop :=
  ∀ n, P6060045029058565111.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P13572441150305280211

`((1+n%2)²+5*n)²`
-/

namespace A273372.P13572441150305280211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2) ^ 2 + 5 * n) ^ 2

end

end A273372.P13572441150305280211

namespace A273372

/-- `((1+n%2)²+5*n)²` -/
def P13572441150305280211.Spec : Prop :=
  ∀ n, (P13572441150305280211.a n : ℤ) = A273372 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13572441150305280211.correct : P13572441150305280211.Spec := by
  sequence_tactic Tactics.keepers_merged [A273372] [A273372.P13572441150305280211.a, A273372.P18405287860827872062.a] []

end A273372

/-! ## A273372.P11479797521546476822

`(sqrt(a(n-1))-10*n)²` with `a(0)=1`
-/

namespace A273372.P11479797521546476822
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (Real.sqrt (a (n - 1)) - (10 * n : ℝ)) ^ 2

end

end A273372.P11479797521546476822

namespace A273372

/-- `(sqrt(a(n-1))-10*n)²` -/
def P11479797521546476822.Spec : Prop :=
  ∀ n, P11479797521546476822.a n = (A273372 (n + 1) : ℝ)

end A273372

/-! ## A273372.P13195541168320857470

`(record[or(6, n-1)]+n+2)²`
-/

namespace A273372.P13195541168320857470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 6 ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 2 : ℤ)) ^ 2

end

end A273372.P13195541168320857470

namespace A273372

/-- `(record[or(6, n-1)]+n+2)²` -/
def P13195541168320857470.Spec : Prop :=
  ∀ n, P13195541168320857470.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P1110836547265369472

`∩[2*n+1, a(n-2)+5]²` with `a(0)=1, a(1)=4`
-/

namespace A273372.P1110836547265369472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  f2 (n - 2) + 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n ^ 2

end

end A273372.P1110836547265369472

namespace A273372

/-- `∩[2*n+1, a(n-2)+5]²` -/
def P1110836547265369472.Spec : Prop :=
  ∀ n, (P1110836547265369472.a n : ℤ) = A273372 (n + 1)

end A273372

/-! ## A273372.P14090423496402668176

`10*A132356(n)+1`
-/

namespace A273372.P14090423496402668176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A132356 n + 1

end

end A273372.P14090423496402668176

namespace A273372

/-- `10*A132356(n)+1` -/
def P14090423496402668176.Spec : Prop :=
  ∀ n, P14090423496402668176.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P1970878832339251506

`40*A057569(n+1)+1`
-/

namespace A273372.P1970878832339251506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  40 * A057569 (n + 1) + 1

end

end A273372.P1970878832339251506

namespace A273372

/-- `40*A057569(n+1)+1` -/
def P1970878832339251506.Spec : Prop :=
  ∀ n, P1970878832339251506.a n = A273372 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1970878832339251506.correct : P1970878832339251506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273372, Nat.add_sub_cancel, A273372.P1970878832339251506.a, A273372.P18405287860827872062.a, A057569, A057569.P1025385079202376543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 80, 38, 80, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273372

/-! ## A273372.P15218229901672755668

`∪[A017282(n), A017378(n)]`
-/

namespace A273372.P15218229901672755668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017282 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017378 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A273372.P15218229901672755668

namespace A273372

/-- `∪[A017282(n), A017378(n)]` -/
def P15218229901672755668.Spec : Prop :=
  ∀ n, (P15218229901672755668.a n : ℤ) = A273372 (n + 1)

end A273372

/-! ## A273372.P6447990232570641837

`A219396(n+1)+A061099(n+1)`
-/

namespace A273372.P6447990232570641837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219396 (n + 1) + A061099 (n + 1)

end

end A273372.P6447990232570641837

namespace A273372

/-- `A219396(n+1)+A061099(n+1)` -/
def P6447990232570641837.Spec : Prop :=
  ∀ n, P6447990232570641837.a n = A273372 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6447990232570641837.correct : P6447990232570641837.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273372, Nat.add_sub_cancel, A273372.P6447990232570641837.a, A273372.P18405287860827872062.a, A061099, A061099.P5373739397963350643.a, A219396, A219396.P692689812736971188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 80, 38, 80, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 17, 4, 17] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273372

/-! ## A273372.P6463651515940883939

`A219392(n+1)+A106390(n+1)`
-/

namespace A273372.P6463651515940883939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219392 (n + 1) + A106390 (n + 1)

end

end A273372.P6463651515940883939

namespace A273372

/-- `A219392(n+1)+A106390(n+1)` -/
def P6463651515940883939.Spec : Prop :=
  ∀ n, P6463651515940883939.a n = A273372 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6463651515940883939.correct : P6463651515940883939.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273372, Nat.add_sub_cancel, A273372.P6463651515940883939.a, A273372.P18405287860827872062.a, A106390, A106390.P8381781536596345732.a, A219392, A219392.P10020349146204699886.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 80, 38, 80, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 20, 4, 20] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 60, 34, 60, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A273372

/-! ## A273372.P7930665432192787329

`A090771(n+1)*A090771(n+1)`
-/

namespace A273372.P7930665432192787329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090771 (n + 1) * A090771 (n + 1)

end

end A273372.P7930665432192787329

namespace A273372

/-- `A090771(n+1)*A090771(n+1)` -/
def P7930665432192787329.Spec : Prop :=
  ∀ n, P7930665432192787329.a n = A273372 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7930665432192787329.correct : P7930665432192787329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273372] [A273372.P7930665432192787329.a, A273372.P18405287860827872062.a] [A090771, A090771.P16871393916389809469.a]

end A273372

/-! ## A273372.P5486831723075887352

`A028375(A042948(n+1))`
-/

namespace A273372.P5486831723075887352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028375 (A042948 (n + 1)).toNat

end

end A273372.P5486831723075887352

namespace A273372

/-- `A028375(A042948(n+1))` -/
def P5486831723075887352.Spec : Prop :=
  ∀ n, P5486831723075887352.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P13907833534742395646

`A266297(2*(n+1))*A266297(2*(n+1))`
-/

namespace A273372.P13907833534742395646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266297 (2 * (n + 1)) * A266297 (2 * (n + 1))

end

end A273372.P13907833534742395646

namespace A273372

/-- `A266297(2*(n+1))*A266297(2*(n+1))` -/
def P13907833534742395646.Spec : Prop :=
  ∀ n, P13907833534742395646.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P15572033262974794672

`A016754(A047208(n+1))`
-/

namespace A273372.P15572033262974794672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 (A047208 (n + 1)).toNat

end

end A273372.P15572033262974794672

namespace A273372

/-- `A016754(A047208(n+1))` -/
def P15572033262974794672.Spec : Prop :=
  ∀ n, P15572033262974794672.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P17411773226317318615

`A000290(A090771(n+1))`
-/

namespace A273372.P17411773226317318615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A090771 (n + 1)).toNat

end

end A273372.P17411773226317318615

namespace A273372

/-- `A000290(A090771(n+1))` -/
def P17411773226317318615.Spec : Prop :=
  ∀ n, P17411773226317318615.a n = A273372 (n + 1)

end A273372

/-! ## A273372.P7734260897729822412

`A000463(A322489(n+1))`
-/

namespace A273372.P7734260897729822412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A322489 (n + 1)).toNat

end

end A273372.P7734260897729822412

namespace A273372

/-- `A000463(A322489(n+1))` -/
def P7734260897729822412.Spec : Prop :=
  ∀ n, P7734260897729822412.a n = A273372 (n + 1)

end A273372

/-!
# A273373: Squares ending in digit 6.

The programs for A273373, the canonical program `A273373.P16330932660018588641` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273373 has offset 1).

The definition of A273373 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273373.P6178691304912139976

`ogf((16+20x+128x^2+20x^3+16x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A273373.P6178691304912139976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 20, 128, 20, 16] [1, -1, -2, 2, 1, -1] n

end

end A273373.P6178691304912139976

namespace A273373

/-- `ogf((16+20x+128x^2+20x^3+16x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P6178691304912139976.Spec : Prop :=
  ∀ n, P6178691304912139976.a n = A273373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6178691304912139976.correct : P6178691304912139976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P6178691304912139976.a, A273373.P16330932660018588641.a] [A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P18349481578738489478

`(10*(n+1)-3*(-1)^(n+1)-5)²/4`
-/

namespace A273373.P18349481578738489478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 * (n + 1) : ℤ) - 3 * (-1) ^ (n + 1) - 5) ^ 2 : ℚ) / 4

end

end A273373.P18349481578738489478

namespace A273373

/-- `(10*(n+1)-3*(-1)^(n+1)-5)²/4` -/
def P18349481578738489478.Spec : Prop :=
  ∀ n, P18349481578738489478.a n = (A273373 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18349481578738489478.correct : P18349481578738489478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P18349481578738489478.a, A273373.P16330932660018588641.a] [A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P16330932660018588641

`A090773(n+1)²`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A273373

/-- `A090773(n+1)²` -/
def P16330932660018588641.Spec : Prop :=
  ∀ n, P16330932660018588641.a n = A273373 (n + 1)

theorem P16330932660018588641.correct : P16330932660018588641.Spec := by
  intro n
  simp only [A273373, Nat.add_sub_cancel]

end A273373

/-! ## A273373.P1504225236055807540

`4*A047221(n+1)²`
-/

namespace A273373.P1504225236055807540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A047221 (n + 1) ^ 2

end

end A273373.P1504225236055807540

namespace A273373

/-- `4*A047221(n+1)²` -/
def P1504225236055807540.Spec : Prop :=
  ∀ n, P1504225236055807540.a n = A273373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1504225236055807540.correct : P1504225236055807540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P1504225236055807540.a, A273373.P16330932660018588641.a] [A047221, A047221.P6161046790502155535.a, A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P9164127911520250064

`filter[(2*n)², #%5]`
-/

namespace A273373.P9164127911520250064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j % 5 = 1) n)

end

end A273373.P9164127911520250064

namespace A273373

/-- `filter[(2*n)², #%5]` -/
def P9164127911520250064.Spec : Prop :=
  ∀ n, (P9164127911520250064.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P17932359240796103894

`(gcd(2, n)²+5*n)²`
-/

namespace A273373.P17932359240796103894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n ^ 2 + 5 * n) ^ 2

end

end A273373.P17932359240796103894

namespace A273373

/-- `(gcd(2, n)²+5*n)²` -/
def P17932359240796103894.Spec : Prop :=
  ∀ n, (P17932359240796103894.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P1362656958180031510

`(record[or(6, n)-2]+n)²`
-/

namespace A273373.P1362656958180031510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 6 n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)) ^ 2

end

end A273373.P1362656958180031510

namespace A273373

/-- `(record[or(6, n)-2]+n)²` -/
def P1362656958180031510.Spec : Prop :=
  ∀ n, P1362656958180031510.a n = A273373 (n + 1)

end A273373

/-! ## A273373.P956617412004487711

`(record[xor(6, n)]+n-2)²`
-/

namespace A273373.P956617412004487711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 6 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) + ((n : ℤ) - 2)) ^ 2

end

end A273373.P956617412004487711

namespace A273373

/-- `(record[xor(6, n)]+n-2)²` -/
def P956617412004487711.Spec : Prop :=
  ∀ n, P956617412004487711.a n = A273373 (n + 1)

end A273373

/-! ## A273373.P16195761343485854311

`∑[10-a(n-1)]²` with `a(0)=4, a(1)=2`
-/

namespace A273373.P16195761343485854311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273373.P16195761343485854311

namespace A273373

/-- `∑[10-a(n-1)]²` -/
def P16195761343485854311.Spec : Prop :=
  ∀ n, P16195761343485854311.a n = A273373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16195761343485854311.correct : P16195761343485854311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P16195761343485854311.f1, A273373.P16195761343485854311.a, A273373.P16330932660018588641.a] [A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P17137779997217498941

`(4-∑[2*gcd(4, n²)])²`
-/

namespace A273373.P17137779997217498941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.gcd 4 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ^ 2

end

end A273373.P17137779997217498941

namespace A273373

/-- `(4-∑[2*gcd(4, n²)])²` -/
def P17137779997217498941.Spec : Prop :=
  ∀ n, P17137779997217498941.a n = A273373 (n + 1)

end A273373

/-! ## A273373.P11343157457762779580

`∑[∑[ogf((4+2x+4x^2)/(1+x))]]²`
-/

namespace A273373.P11343157457762779580
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, 4] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273373.P11343157457762779580

namespace A273373

/-- `∑[∑[ogf((4+2x+4x^2)/(1+x))]]²` -/
def P11343157457762779580.Spec : Prop :=
  ∀ n, P11343157457762779580.a n = A273373 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11343157457762779580.correct : P11343157457762779580.Spec := by
  sequence_tactic Tactics.window7_closers_references [A273373] [A273373.P11343157457762779580.f2, A273373.P11343157457762779580.f1, A273373.P11343157457762779580.a, A273373.P16330932660018588641.a] [A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P14916606559036461680

`(3*or(1, n)+2*n+1)²`
-/

namespace A273373.P14916606559036461680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * Nat.lor 1 n + (2 * n + 1)) ^ 2

end

end A273373.P14916606559036461680

namespace A273373

/-- `(3*or(1, n)+2*n+1)²` -/
def P14916606559036461680.Spec : Prop :=
  ∀ n, (P14916606559036461680.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P13236212726557344348

`∩[a(n-2)+5, 2*n]²` with `a(0)=1, a(1)=4`
-/

namespace A273373.P13236212726557344348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 2) + 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n ^ 2

end

end A273373.P13236212726557344348

namespace A273373

/-- `∩[a(n-2)+5, 2*n]²` -/
def P13236212726557344348.Spec : Prop :=
  ∀ n, (P13236212726557344348.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P7735946504202636407

`(eq[n+3, or(n+1, n-1)]+n+1)²`
-/

namespace A273373.P7735946504202636407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + (n + 1)) ^ 2

end

end A273373.P7735946504202636407

namespace A273373

/-- `(eq[n+3, or(n+1, n-1)]+n+1)²` -/
def P7735946504202636407.Spec : Prop :=
  ∀ n, (P7735946504202636407.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P16829586774093436586

`(lt[and(n+1, n+3), n-1]+n-1)²`
-/

namespace A273373.P16829586774093436586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) + ((n : ℤ) - 1)) ^ 2

end

end A273373.P16829586774093436586

namespace A273373

/-- `(lt[and(n+1, n+3), n-1]+n-1)²` -/
def P16829586774093436586.Spec : Prop :=
  ∀ n, P16829586774093436586.a n = A273373 (n + 1)

end A273373

/-! ## A273373.P6055812002758108098

`(eq[n-1, and(n+1, n+3)]+n+3)²`
-/

namespace A273373.P6055812002758108098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n + (n + 3)) ^ 2

end

end A273373.P6055812002758108098

namespace A273373

/-- `(eq[n-1, and(n+1, n+3)]+n+3)²` -/
def P6055812002758108098.Spec : Prop :=
  ∀ n, (P6055812002758108098.a n : ℤ) = A273373 (n + 1)

end A273373

/-! ## A273373.P14795543717565835749

`∑[A040015(n)]²`
-/

namespace A273373.P14795543717565835749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040015 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273373.P14795543717565835749

namespace A273373

/-- `∑[A040015(n)]²` -/
def P14795543717565835749.Spec : Prop :=
  ∀ n, P14795543717565835749.a n = A273373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14795543717565835749.correct : P14795543717565835749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P14795543717565835749.f1, A273373.P14795543717565835749.a, A273373.P16330932660018588641.a] [A040015, A040015.P14109565062373656657.a, A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P2998673622451467046

`∑[2*A040005(n)]²`
-/

namespace A273373.P2998673622451467046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273373.P2998673622451467046

namespace A273373

/-- `∑[2*A040005(n)]²` -/
def P2998673622451467046.Spec : Prop :=
  ∀ n, P2998673622451467046.a n = A273373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2998673622451467046.correct : P2998673622451467046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273373] [A273373.P2998673622451467046.f1, A273373.P2998673622451467046.a, A273373.P16330932660018588641.a] [A040005, A040005.P11792526141849010732.a, A090773, A090773.P7859955218790376141.a]

end A273373

/-! ## A273373.P9042029830741274142

`∑[A040059(n)/2]²`
-/

namespace A273373.P9042029830741274142
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040059 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273373.P9042029830741274142

namespace A273373

/-- `∑[A040059(n)/2]²` -/
def P9042029830741274142.Spec : Prop :=
  ∀ n, P9042029830741274142.a n = (A273373 (n + 1) : ℚ)

end A273373

/-!
# A273374: Squares ending in digit 9.

The programs for A273374, the canonical program `A273374.P17226260759646083903` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273374 has offset 1).

The definition of A273374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273374.P17948415899121981573

`ogf((9+40x+102x^2+40x^3+9x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A273374.P17948415899121981573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 40, 102, 40, 9] [1, -1, -2, 2, 1, -1] n

end

end A273374.P17948415899121981573

namespace A273374

/-- `ogf((9+40x+102x^2+40x^3+9x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P17948415899121981573.Spec : Prop :=
  ∀ n, P17948415899121981573.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P12679671616451953981

`(5*(n+1)-3+(n+1)%2)²`
-/

namespace A273374.P12679671616451953981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 * (n + 1) : ℤ) - 3 + (((n + 1) % 2 : ℕ) : ℤ)) ^ 2

end

end A273374.P12679671616451953981

namespace A273374

/-- `(5*(n+1)-3+(n+1)%2)²` -/
def P12679671616451953981.Spec : Prop :=
  ∀ n, P12679671616451953981.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P2202386541941844762

`6+(50*n*(n+1)-5*(2*(n+1)-1)*(-1)^(n+1)+1)/2`
-/

namespace A273374.P2202386541941844762
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 + ((50 * n * (n + 1) : ℤ) - 5 * ((2 * (n + 1) : ℤ) - 1) * (-1) ^ (n + 1) + 1 : ℚ) / 2

end

end A273374.P2202386541941844762

namespace A273374

/-- `6+(50*n*(n+1)-5*(2*(n+1)-1)*(-1)^(n+1)+1)/2` -/
def P2202386541941844762.Spec : Prop :=
  ∀ n, P2202386541941844762.a n = (A273374 (n + 1) : ℚ)

end A273374

/-! ## A273374.P17226260759646083903

`A063226(n+1)²`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A273374

/-- `A063226(n+1)²` -/
def P17226260759646083903.Spec : Prop :=
  ∀ n, P17226260759646083903.a n = A273374 (n + 1)

theorem P17226260759646083903.correct : P17226260759646083903.Spec := by
  intro n
  simp only [A273374, Nat.add_sub_cancel]

end A273374

/-! ## A273374.P663172342452591268

`or(1, 2+5*n)²`
-/

namespace A273374.P663172342452591268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 + 5 * n) ^ 2

end

end A273374.P663172342452591268

namespace A273374

/-- `or(1, 2+5*n)²` -/
def P663172342452591268.Spec : Prop :=
  ∀ n, (P663172342452591268.a n : ℤ) = A273374 (n + 1)

end A273374

/-! ## A273374.P17816396478764199649

`(and(5*n, -2)+3)²`
-/

namespace A273374.P17816396478764199649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.land (5 * n : ℤ) (-2) + 3) ^ 2

end

end A273374.P17816396478764199649

namespace A273374

/-- `(and(5*n, -2)+3)²` -/
def P17816396478764199649.Spec : Prop :=
  ∀ n, P17816396478764199649.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P15021123205737475356

`fp[and(n, n-1)/5]²`
-/

namespace A273374.P15021123205737475356
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) ((n : ℤ) - 1) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 ^ 2

end

end A273374.P15021123205737475356

namespace A273374

/-- `fp[and(n, n-1)/5]²` -/
def P15021123205737475356.Spec : Prop :=
  ∀ n, (P15021123205737475356.a n : ℤ) = A273374 (n + 1)

end A273374

/-! ## A273374.P9482244317440834248

`∑[10-a(n-1)]²` with `a(0)=3, a(1)=4`
-/

namespace A273374.P9482244317440834248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273374.P9482244317440834248

namespace A273374

/-- `∑[10-a(n-1)]²` -/
def P9482244317440834248.Spec : Prop :=
  ∀ n, P9482244317440834248.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P16648912665165536679

`(filter[2*n, gcd(3, #)]+2*n+1)²`
-/

namespace A273374.P16648912665165536679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => Nat.gcd 3 (f1 j) = 1) n) + (2 * n + 1)) ^ 2

end

end A273374.P16648912665165536679

namespace A273374

/-- `(filter[2*n, gcd(3, #)]+2*n+1)²` -/
def P16648912665165536679.Spec : Prop :=
  ∀ n, (P16648912665165536679.a n : ℤ) = A273374 (n + 1)

end A273374

/-! ## A273374.P13473914469799960649

`Δ[n*Δ[n-1-a(n-1)]]²` with `a(0)=1`
-/

namespace A273374.P13473914469799960649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (n : ℤ) - 1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A273374.P13473914469799960649

namespace A273374

/-- `Δ[n*Δ[n-1-a(n-1)]]²` -/
def P13473914469799960649.Spec : Prop :=
  ∀ n, P13473914469799960649.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P14873823648096522726

`∩[2*n+1, a(n-2)+5]²` with `a(0)=2, a(1)=3`
-/

namespace A273374.P14873823648096522726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f2 =>
  f2 (n - 2) + 5

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n ^ 2

end

end A273374.P14873823648096522726

namespace A273374

/-- `∩[2*n+1, a(n-2)+5]²` -/
def P14873823648096522726.Spec : Prop :=
  ∀ n, (P14873823648096522726.a n : ℤ) = A273374 (n + 1)

end A273374

/-! ## A273374.P5491154341072138486

`(A146763(n)+3)²`
-/

namespace A273374.P5491154341072138486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A146763 n + 3) ^ 2

end

end A273374.P5491154341072138486

namespace A273374

/-- `(A146763(n)+3)²` -/
def P5491154341072138486.Spec : Prop :=
  ∀ n, P5491154341072138486.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P8050030697397222038

`A192328(n+1)/3`
-/

namespace A273374.P8050030697397222038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192328 (n + 1) : ℚ) / 3

end

end A273374.P8050030697397222038

namespace A273374

/-- `A192328(n+1)/3` -/
def P8050030697397222038.Spec : Prop :=
  ∀ n, P8050030697397222038.a n = (A273374 (n + 1) : ℚ)

end A273374

/-! ## A273374.P12060798335255156148

`(∑[A168428(n)]+2)²`
-/

namespace A273374.P12060798335255156148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 2) ^ 2

end

end A273374.P12060798335255156148

namespace A273374

/-- `(∑[A168428(n)]+2)²` -/
def P12060798335255156148.Spec : Prop :=
  ∀ n, P12060798335255156148.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P6477151422751494387

`(3-∑[A226294(n)])²`
-/

namespace A273374.P6477151422751494387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226294 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273374.P6477151422751494387

namespace A273374

/-- `(3-∑[A226294(n)])²` -/
def P6477151422751494387.Spec : Prop :=
  ∀ n, P6477151422751494387.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P4993415181322241326

`(A187715(n+1)+2)²`
-/

namespace A273374.P4993415181322241326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A187715 (n + 1) + 2) ^ 2

end

end A273374.P4993415181322241326

namespace A273374

/-- `(A187715(n+1)+2)²` -/
def P4993415181322241326.Spec : Prop :=
  ∀ n, P4993415181322241326.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P938939188706309585

`(3-A131501(n+1))²`
-/

namespace A273374.P938939188706309585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A131501 (n + 1)) ^ 2

end

end A273374.P938939188706309585

namespace A273374

/-- `(3-A131501(n+1))²` -/
def P938939188706309585.Spec : Prop :=
  ∀ n, P938939188706309585.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P5990162985761232244

`(A047398(n+1)+n)²`
-/

namespace A273374.P5990162985761232244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047398 (n + 1) + (n : ℤ)) ^ 2

end

end A273374.P5990162985761232244

namespace A273374

/-- `(A047398(n+1)+n)²` -/
def P5990162985761232244.Spec : Prop :=
  ∀ n, P5990162985761232244.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P14844070516194465851

`(A047617(n+1)+n+1)²`
-/

namespace A273374.P14844070516194465851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047617 (n + 1) + (n + 1 : ℤ)) ^ 2

end

end A273374.P14844070516194465851

namespace A273374

/-- `(A047617(n+1)+n+1)²` -/
def P14844070516194465851.Spec : Prop :=
  ∀ n, P14844070516194465851.a n = A273374 (n + 1)

end A273374

/-! ## A273374.P4670947712938991142

`∪[A017306(n), A017354(n)]`
-/

namespace A273374.P4670947712938991142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017306 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017354 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A273374.P4670947712938991142

namespace A273374

/-- `∪[A017306(n), A017354(n)]` -/
def P4670947712938991142.Spec : Prop :=
  ∀ n, (P4670947712938991142.a n : ℤ) = A273374 (n + 1)

end A273374

/-!
# A273375: Squares ending in digit 4.

The programs for A273375, the canonical program `A273375.P8060980364120137643` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273375 has offset 1).

The definition of A273375 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A273375.P8060980364120137643

`ogf((4+60x+72x^2+60x^3+4x^4)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273375

/-- `ogf((4+60x+72x^2+60x^3+4x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8060980364120137643.Spec : Prop :=
  ∀ n, P8060980364120137643.a n = A273375 (n + 1)

theorem P8060980364120137643.correct : P8060980364120137643.Spec := by
  intro n
  simp only [A273375, Nat.add_sub_cancel]

end A273375

/-! ## A273375.P10260248646084530888

`(10*(n+1)+(-1)^(n+1)-5)²/4`
-/

namespace A273375.P10260248646084530888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 * (n + 1) : ℤ) + (-1) ^ (n + 1) - 5) ^ 2 : ℚ) / 4

end

end A273375.P10260248646084530888

namespace A273375

/-- `(10*(n+1)+(-1)^(n+1)-5)²/4` -/
def P10260248646084530888.Spec : Prop :=
  ∀ n, P10260248646084530888.a n = (A273375 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10260248646084530888.correct : P10260248646084530888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273375, Nat.add_sub_cancel, A273375.P10260248646084530888.a, A273375.P8060980364120137643.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A273375

/-! ## A273375.P7668540314271734866

`4*A047209(n+1)²`
-/

namespace A273375.P7668540314271734866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A047209 (n + 1) ^ 2

end

end A273375.P7668540314271734866

namespace A273375

/-- `4*A047209(n+1)²` -/
def P7668540314271734866.Spec : Prop :=
  ∀ n, P7668540314271734866.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7668540314271734866.correct : P7668540314271734866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P7668540314271734866.a, A273375.P8060980364120137643.a] [A047209, A047209.P980479515713272986.a]

end A273375

/-! ## A273375.P6533339025595231526

`and(5*n+3, -2)²`
-/

namespace A273375.P6533339025595231526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (5 * n + 3 : ℤ) (-2) ^ 2

end

end A273375.P6533339025595231526

namespace A273375

/-- `and(5*n+3, -2)²` -/
def P6533339025595231526.Spec : Prop :=
  ∀ n, P6533339025595231526.a n = A273375 (n + 1)

end A273375

/-! ## A273375.P12465808193582651623

`(3-or(1, -(5*n)))²`
-/

namespace A273375.P12465808193582651623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - Int.lor 1 (-(5 * n : ℤ))) ^ 2

end

end A273375.P12465808193582651623

namespace A273375

/-- `(3-or(1, -(5*n)))²` -/
def P12465808193582651623.Spec : Prop :=
  ∀ n, P12465808193582651623.a n = A273375 (n + 1)

end A273375

/-! ## A273375.P9644724067094233152

`(or(1, 5*n+1)+1)²`
-/

namespace A273375.P9644724067094233152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (5 * n + 1) + 1) ^ 2

end

end A273375.P9644724067094233152

namespace A273375

/-- `(or(1, 5*n+1)+1)²` -/
def P9644724067094233152.Spec : Prop :=
  ∀ n, (P9644724067094233152.a n : ℤ) = A273375 (n + 1)

end A273375

/-! ## A273375.P10774321842429622940

`∑[10-a(n-1)]²` with `a(0)=2, a(1)=6`
-/

namespace A273375.P10774321842429622940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 6] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273375.P10774321842429622940

namespace A273375

/-- `∑[10-a(n-1)]²` -/
def P10774321842429622940.Spec : Prop :=
  ∀ n, P10774321842429622940.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10774321842429622940.correct : P10774321842429622940.Spec := by
  sequence_tactic Tactics.keepers_merged [A273375] [A273375.P10774321842429622940.f1, A273375.P10774321842429622940.a, A273375.P8060980364120137643.a] []

end A273375

/-! ## A273375.P2164768822317818732

`(sqrt(a(n-1))-10*n)²` with `a(0)=4`
-/

namespace A273375.P2164768822317818732
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [4] fun n a =>
  (Real.sqrt (a (n - 1)) - (10 * n : ℝ)) ^ 2

end

end A273375.P2164768822317818732

namespace A273375

/-- `(sqrt(a(n-1))-10*n)²` -/
def P2164768822317818732.Spec : Prop :=
  ∀ n, P2164768822317818732.a n = (A273375 (n + 1) : ℝ)

end A273375

/-! ## A273375.P2998326038137002968

`(2*(∑[gcd(2, n+1)]+n))²`
-/

namespace A273375.P2998326038137002968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (∑ j ∈ Finset.range (n + 1), f1 j + n)) ^ 2

end

end A273375.P2998326038137002968

namespace A273375

/-- `(2*(∑[gcd(2, n+1)]+n))²` -/
def P2998326038137002968.Spec : Prop :=
  ∀ n, (P2998326038137002968.a n : ℤ) = A273375 (n + 1)

end A273375

/-! ## A273375.P4850449250493876396

`(2*fp[round((2*n+1)/5)])²`
-/

namespace A273375.P4850449250493876396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) / 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0) ^ 2

end

end A273375.P4850449250493876396

namespace A273375

/-- `(2*fp[round((2*n+1)/5)])²` -/
def P4850449250493876396.Spec : Prop :=
  ∀ n, (P4850449250493876396.a n : ℤ) = A273375 (n + 1)

end A273375

/-! ## A273375.P11947321218450215302

`∩[a(n-2)+5, 2*n]²` with `a(0)=2, a(1)=3`
-/

namespace A273375.P11947321218450215302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  f1 (n - 2) + 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n ^ 2

end

end A273375.P11947321218450215302

namespace A273375

/-- `∩[a(n-2)+5, 2*n]²` -/
def P11947321218450215302.Spec : Prop :=
  ∀ n, (P11947321218450215302.a n : ℤ) = A273375 (n + 1)

end A273375

/-! ## A273375.P6682223801225004340

`Δ[n*Δ[n+2-a(n-1)]]²` with `a(0)=0`
-/

namespace A273375.P6682223801225004340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  (n + 2 : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A273375.P6682223801225004340

namespace A273375

/-- `Δ[n*Δ[n+2-a(n-1)]]²` -/
def P6682223801225004340.Spec : Prop :=
  ∀ n, P6682223801225004340.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6682223801225004340.correct : P6682223801225004340.Spec := by
  sequence_tactic Tactics.keepers_merged [A273375] [A273375.P6682223801225004340.f2, A273375.P6682223801225004340.f1, A273375.P6682223801225004340.a, A273375.P8060980364120137643.a] []

end A273375

/-! ## A273375.P12482501929997697018

`A090772(n+1)²`
-/

namespace A273375.P12482501929997697018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090772 (n + 1) ^ 2

end

end A273375.P12482501929997697018

namespace A273375

/-- `A090772(n+1)²` -/
def P12482501929997697018.Spec : Prop :=
  ∀ n, P12482501929997697018.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12482501929997697018.correct : P12482501929997697018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P12482501929997697018.a, A273375.P8060980364120137643.a] [A090772, A090772.P10942626292826432355.a]

end A273375

/-! ## A273375.P13901109491646323828

`(A146951(n)+2)²`
-/

namespace A273375.P13901109491646323828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A146951 n + 2) ^ 2

end

end A273375.P13901109491646323828

namespace A273375

/-- `(A146951(n)+2)²` -/
def P13901109491646323828.Spec : Prop :=
  ∀ n, P13901109491646323828.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13901109491646323828.correct : P13901109491646323828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P13901109491646323828.a, A273375.P8060980364120137643.a] [A146951, A146951.P14736667745214330705.a]

end A273375

/-! ## A273375.P2491594011538810279

`(2-∑[A010711(n)])²`
-/

namespace A273375.P2491594011538810279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010711 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A273375.P2491594011538810279

namespace A273375

/-- `(2-∑[A010711(n)])²` -/
def P2491594011538810279.Spec : Prop :=
  ∀ n, P2491594011538810279.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2491594011538810279.correct : P2491594011538810279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P2491594011538810279.f1, A273375.P2491594011538810279.a, A273375.P8060980364120137643.a] [A010711, A010711.P6654013283683570371.a]

end A273375

/-! ## A273375.P11166812811974696941

`Δ[2*A032527(n)]²`
-/

namespace A273375.P11166812811974696941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032527 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A273375.P11166812811974696941

namespace A273375

/-- `Δ[2*A032527(n)]²` -/
def P11166812811974696941.Spec : Prop :=
  ∀ n, P11166812811974696941.a n = A273375 (n + 1)

end A273375

/-! ## A273375.P2080950204528910471

`(A131229(n+1)+1)²`
-/

namespace A273375.P2080950204528910471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131229 (n + 1) + 1) ^ 2

end

end A273375.P2080950204528910471

namespace A273375

/-- `(A131229(n+1)+1)²` -/
def P2080950204528910471.Spec : Prop :=
  ∀ n, P2080950204528910471.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2080950204528910471.correct : P2080950204528910471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P2080950204528910471.a, A273375.P8060980364120137643.a] [A131229, A131229.P1635679959376601092.a]

end A273375

/-! ## A273375.P2172231111288187581

`(1-A268044(n+1))²`
-/

namespace A273375.P2172231111288187581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A268044 (n + 1)) ^ 2

end

end A273375.P2172231111288187581

namespace A273375

/-- `(1-A268044(n+1))²` -/
def P2172231111288187581.Spec : Prop :=
  ∀ n, P2172231111288187581.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2172231111288187581.correct : P2172231111288187581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P2172231111288187581.a, A273375.P8060980364120137643.a] [A268044, A268044.P220033184078637914.a]

end A273375

/-! ## A273375.P9971868739450197875

`(2*A047209(n+1))²`
-/

namespace A273375.P9971868739450197875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A047209 (n + 1)) ^ 2

end

end A273375.P9971868739450197875

namespace A273375

/-- `(2*A047209(n+1))²` -/
def P9971868739450197875.Spec : Prop :=
  ∀ n, P9971868739450197875.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9971868739450197875.correct : P9971868739450197875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P9971868739450197875.a, A273375.P8060980364120137643.a] [A047209, A047209.P980479515713272986.a]

end A273375

/-! ## A273375.P2521133741063079365

`(A047524(n+1)+n)²`
-/

namespace A273375.P2521133741063079365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047524 (n + 1) + (n : ℤ)) ^ 2

end

end A273375.P2521133741063079365

namespace A273375

/-- `(A047524(n+1)+n)²` -/
def P2521133741063079365.Spec : Prop :=
  ∀ n, P2521133741063079365.a n = A273375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2521133741063079365.correct : P2521133741063079365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273375] [A273375.P2521133741063079365.a, A273375.P8060980364120137643.a] [A047524, A047524.P16609869201370786483.a]

end A273375

/-!
# A273379: Ramanujan's largely composite numbers n (A067128) which are not divisible by all the primes < p, where p is the greatest prime divisor of n.

The programs for A273379, there is no canonical definition to state claims against.
-/

/-! ## A273379.P8680688559258013252

`∩[A067128(n+1), A080259(n+1)]`
-/

namespace A273379.P8680688559258013252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273379.P8680688559258013252

/-! ## A273379.P4954406771414684234

`∩[A067128(n+1), A324584(n+1)]`
-/

namespace A273379.P4954406771414684234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273379.P4954406771414684234

/-! ## A273379.P1630344208054604306

`∩[A244353(n+1), A324584(n+1)]`
-/

namespace A273379.P1630344208054604306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244353 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273379.P1630344208054604306

/-! ## A273379.P3458943250689128950

`∩[A291899(n+1), A324584(n+1)]`
-/

namespace A273379.P3458943250689128950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324584 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273379.P3458943250689128950

/-! ## A273379.P3039086706778938591

`∩[A067128(n+1), A325284(n+1)]`
-/

namespace A273379.P3039086706778938591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325284 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A273379.P3039086706778938591

/-!
# A273384: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 659", based on the 5-celled von Neumann neighborhood.

The programs for A273384, the canonical program `A273384.P13229125259195205705` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273384 has offset 0).

The definition of A273384 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2763 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273384.P5749230833332001702

`ogf((1+2x+5x^2+12x^3-20x^4+8x^5)/(1-3x+3x^2-x^3))`
-/

namespace A273384.P5749230833332001702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 5, 12, -20, 8] [1, -3, 3, -1] n

end

end A273384.P5749230833332001702

namespace A273384

/-- `ogf((1+2x+5x^2+12x^3-20x^4+8x^5)/(1-3x+3x^2-x^3))` -/
def P5749230833332001702.Spec : Prop :=
  ∀ n, P5749230833332001702.a n = A273384 n

/-- Found by the tactic `generating_function`. -/
theorem P5749230833332001702.correct : P5749230833332001702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273384, Nat.add_sub_cancel, A273384.P5749230833332001702.a, A273384.P13229125259195205705.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273384

/-! ## A273384.P13229125259195205705

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=5, a(2)=17, a(3)=49, a(4)=81, a(5)=121`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273384

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13229125259195205705.Spec : Prop :=
  ∀ n, P13229125259195205705.a n = A273384 n

theorem P13229125259195205705.correct : P13229125259195205705.Spec := by
  intro n
  simp only [A273384]

end A273384

/-! ## A273384.P9816643049526585226

`record[n-a(n-4)]*n+1` with `a(0)=2, a(1)=4, a(2)=8, a(3)=16, a(4)=2`
-/

namespace A273384.P9816643049526585226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 8, 16, 2] fun n f1 =>
  (n : ℤ) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * (n : ℤ) + 1

end

end A273384.P9816643049526585226

namespace A273384

/-- `record[n-a(n-4)]*n+1` -/
def P9816643049526585226.Spec : Prop :=
  ∀ n, P9816643049526585226.a n = A273384 n

end A273384

/-! ## A273384.P17940726039956472053

`or(1, A273334(n))`
-/

namespace A273384.P17940726039956472053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273334 n)

end

end A273384.P17940726039956472053

namespace A273384

/-- `or(1, A273334(n))` -/
def P17940726039956472053.Spec : Prop :=
  ∀ n, P17940726039956472053.a n = A273384 n

end A273384

/-! ## A273384.P16576167663178431299

`or(1, A273766(n))`
-/

namespace A273384.P16576167663178431299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273766 n)

end

end A273384.P16576167663178431299

namespace A273384

/-- `or(1, A273766(n))` -/
def P16576167663178431299.Spec : Prop :=
  ∀ n, P16576167663178431299.a n = A273384 n

end A273384

/-! ## A273384.P4246746152688527382

`or(1, Δ[A082562(n)]²)`
-/

namespace A273384.P4246746152688527382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082562 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((f1 (n + 1) - f1 n) ^ 2)

end

end A273384.P4246746152688527382

namespace A273384

/-- `or(1, Δ[A082562(n)]²)` -/
def P4246746152688527382.Spec : Prop :=
  ∀ n, P4246746152688527382.a n = A273384 n

end A273384

/-! ## A273384.P4646286164043496462

`or(1, (A326178(n)+n)²)`
-/

namespace A273384.P4646286164043496462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((A326178 n + (n : ℤ)) ^ 2)

end

end A273384.P4646286164043496462

namespace A273384

/-- `or(1, (A326178(n)+n)²)` -/
def P4646286164043496462.Spec : Prop :=
  ∀ n, P4646286164043496462.a n = A273384 n

end A273384

/-! ## A273384.P753182656791518136

`A273387(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273384.P753182656791518136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273387 (n - 1) + a (n - 1)

end

end A273384.P753182656791518136

namespace A273384

/-- `A273387(n-1)+a(n-1)` -/
def P753182656791518136.Spec : Prop :=
  ∀ n, P753182656791518136.a n = A273384 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P753182656791518136.correct : P753182656791518136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273384] [A273384.P753182656791518136.a, A273384.P13229125259195205705.a] [A273387, A273387.P18167707099049341931.a]

end A273384

/-! ## A273384.P13457205743962108010

`(2%A002024(n+1)+n+n)*2*n+1`
-/

namespace A273384.P13457205743962108010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod 2 (A002024 (n + 1)) + (n : ℤ) + (n : ℤ)) * (2 * n : ℤ) + 1

end

end A273384.P13457205743962108010

namespace A273384

/-- `(2%A002024(n+1)+n+n)*2*n+1` -/
def P13457205743962108010.Spec : Prop :=
  ∀ n, P13457205743962108010.a n = A273384 n

end A273384

/-! ## A273384.P13781180656845221697

`(2*n+1)²-C(4*n, A000041(2*n+1))`
-/

namespace A273384.P13781180656845221697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - (Nat.choose (4 * n) (A000041 (2 * n + 1)).toNat : ℤ)

end

end A273384.P13781180656845221697

namespace A273384

/-- `(2*n+1)²-C(4*n, A000041(2*n+1))` -/
def P13781180656845221697.Spec : Prop :=
  ∀ n, P13781180656845221697.a n = A273384 n

end A273384

/-! ## A273384.P638537955846341507

`A273334(n)+A267870(n+1)`
-/

namespace A273384.P638537955846341507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n + A267870 (n + 1)

end

end A273384.P638537955846341507

namespace A273384

/-- `A273334(n)+A267870(n+1)` -/
def P638537955846341507.Spec : Prop :=
  ∀ n, P638537955846341507.a n = A273384 n

end A273384

/-! ## A273384.P7651936865333120293

`A273334(n)+A267878(n+1)`
-/

namespace A273384.P7651936865333120293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n + A267878 (n + 1)

end

end A273384.P7651936865333120293

namespace A273384

/-- `A273334(n)+A267878(n+1)` -/
def P7651936865333120293.Spec : Prop :=
  ∀ n, P7651936865333120293.a n = A273384 n

end A273384

/-! ## A273384.P9123576583685538426

`A273334(n)+A108340(C(2, n))`
-/

namespace A273384.P9123576583685538426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n + A108340 (Nat.choose 2 n)

end

end A273384.P9123576583685538426

namespace A273384

/-- `A273334(n)+A108340(C(2, n))` -/
def P9123576583685538426.Spec : Prop :=
  ∀ n, P9123576583685538426.a n = A273384 n

end A273384

/-! ## A273384.P3456443995905383626

`A004277(A004277(n))*A326178(n)+1`
-/

namespace A273384.P3456443995905383626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A004277 n).toNat * A326178 n + 1

end

end A273384.P3456443995905383626

namespace A273384

/-- `A004277(A004277(n))*A326178(n)+1` -/
def P3456443995905383626.Spec : Prop :=
  ∀ n, P3456443995905383626.a n = A273384 n

end A273384

/-! ## A273384.P18176662734089766716

`Δ[A273386(n)]-A273387(n)`
-/

namespace A273384.P18176662734089766716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273386 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273387 n

end

end A273384.P18176662734089766716

namespace A273384

/-- `Δ[A273386(n)]-A273387(n)` -/
def P18176662734089766716.Spec : Prop :=
  ∀ n, P18176662734089766716.a n = A273384 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18176662734089766716.correct : P18176662734089766716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273384] [A273384.P18176662734089766716.f1, A273384.P18176662734089766716.a, A273384.P13229125259195205705.a] [A273386, A273386.P16511862658586062519.a, A273387, A273387.P18167707099049341931.a]

end A273384

/-! ## A273384.P13320689281105029420

`A273386(n+1)-(A273387(n)+A273386(n))`
-/

namespace A273384.P13320689281105029420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273386 (n + 1) - (A273387 n + A273386 n)

end

end A273384.P13320689281105029420

namespace A273384

/-- `A273386(n+1)-(A273387(n)+A273386(n))` -/
def P13320689281105029420.Spec : Prop :=
  ∀ n, P13320689281105029420.a n = A273384 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13320689281105029420.correct : P13320689281105029420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273384] [A273384.P13320689281105029420.a, A273384.P13229125259195205705.a] [A273386, A273386.P16511862658586062519.a, A273387, A273387.P18167707099049341931.a]

end A273384

/-! ## A273384.P17907434175016646204

`or(1, (2*n+1)²-C(2*n+n+2, A000032(n+2)))`
-/

namespace A273384.P17907434175016646204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (((2 * n + 1) ^ 2 : ℤ) - (Nat.choose (2 * n + (n + 2)) (A000032 (n + 2)).toNat : ℤ))

end

end A273384.P17907434175016646204

namespace A273384

/-- `or(1, (2*n+1)²-C(2*n+n+2, A000032(n+2)))` -/
def P17907434175016646204.Spec : Prop :=
  ∀ n, P17907434175016646204.a n = A273384 n

end A273384

/-! ## A273384.P12865217830041500830

`(2*n+1)²-and(n-3, 2^(n+1))`
-/

namespace A273384.P12865217830041500830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - Int.land ((n : ℤ) - 3) (2 ^ (n + 1) : ℤ)

end

end A273384.P12865217830041500830

namespace A273384

/-- `(2*n+1)²-and(n-3, 2^(n+1))` -/
def P12865217830041500830.Spec : Prop :=
  ∀ n, P12865217830041500830.a n = A273384 n

end A273384

/-! ## A273384.P4770167453291057686

`(2*n+1)²-C(4*n, A000032(2*n))`
-/

namespace A273384.P4770167453291057686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - (Nat.choose (4 * n) (A000032 (2 * n)).toNat : ℤ)

end

end A273384.P4770167453291057686

namespace A273384

/-- `(2*n+1)²-C(4*n, A000032(2*n))` -/
def P4770167453291057686.Spec : Prop :=
  ∀ n, P4770167453291057686.a n = A273384 n

end A273384

/-! ## A273384.P10820436341860746600

`A080335(Δ[A004275(A161680(n))])`
-/

namespace A273384.P10820436341860746600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A161680 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080335 (f1 (n + 1) - f1 n).toNat

end

end A273384.P10820436341860746600

namespace A273384

/-- `A080335(Δ[A004275(A161680(n))])` -/
def P10820436341860746600.Spec : Prop :=
  ∀ n, P10820436341860746600.a n = A273384 n

end A273384

/-!
# A273385: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 659", based on the 5-celled von Neumann neighborhood.

The programs for A273385, the canonical program `A273385.P16863260844576905013` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273385 has offset 0).

The definition of A273385 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273385.P10035024169495847314

`ogf((1-2x+28x^2-56x^3+32x^4)/(1-7x+14x^2-8x^3))`
-/

namespace A273385.P10035024169495847314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 28, -56, 32] [1, -7, 14, -8] n

end

end A273385.P10035024169495847314

namespace A273385

/-- `ogf((1-2x+28x^2-56x^3+32x^4)/(1-7x+14x^2-8x^3))` -/
def P10035024169495847314.Spec : Prop :=
  ∀ n, P10035024169495847314.a n = A273385 n

end A273385

/-! ## A273385.P981225417948812928

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=5, a(2)=49, a(3)=225, a(4)=961`
-/

namespace A273385.P981225417948812928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 49, 225, 961] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A273385.P981225417948812928

namespace A273385

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P981225417948812928.Spec : Prop :=
  ∀ n, P981225417948812928.a n = A273385 n

end A273385

/-! ## A273385.P15841415453280542381

`∑[2^n]²-4*char[1]`
-/

namespace A273385.P15841415453280542381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ((4 * (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A273385.P15841415453280542381

namespace A273385

/-- `∑[2^n]²-4*char[1]` -/
def P15841415453280542381.Spec : Prop :=
  ∀ n, P15841415453280542381.a n = A273385 n

end A273385

/-! ## A273385.P6043661587889205386

`or(1, (char[1]-∑[2^n])²)`
-/

namespace A273385.P6043661587889205386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)) ^ 2)

end

end A273385.P6043661587889205386

namespace A273385

/-- `or(1, (char[1]-∑[2^n])²)` -/
def P6043661587889205386.Spec : Prop :=
  ∀ n, P6043661587889205386.a n = A273385 n

end A273385

/-! ## A273385.P12453058543706865278

`∑[2^n]^(2%a(n-1))` with `a(0)=1, a(1)=5`
-/

namespace A273385.P12453058543706865278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (2 % a (n - 1))

end

end A273385.P12453058543706865278

namespace A273385

/-- `∑[2^n]^(2%a(n-1))` -/
def P12453058543706865278.Spec : Prop :=
  ∀ n, (P12453058543706865278.a n : ℤ) = A273385 n

end A273385

/-! ## A273385.P16863260844576905013

`(2^(n+1)-a(n-1)%2)²` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273385

/-- `(2^(n+1)-a(n-1)%2)²` -/
def P16863260844576905013.Spec : Prop :=
  ∀ n, P16863260844576905013.a n = A273385 n

theorem P16863260844576905013.correct : P16863260844576905013.Spec := by
  intro n
  simp only [A273385]

end A273385

/-! ## A273385.P15258122395201570517

`(2^(n+1)-gcd(2, a(n-1)))²` with `a(0)=1, a(1)=5`
-/

namespace A273385.P15258122395201570517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  ((2 ^ (n + 1) : ℤ) - (Int.gcd 2 (a (n - 1)) : ℤ)) ^ 2

end

end A273385.P15258122395201570517

namespace A273385

/-- `(2^(n+1)-gcd(2, a(n-1)))²` -/
def P15258122395201570517.Spec : Prop :=
  ∀ n, P15258122395201570517.a n = A273385 n

end A273385

/-! ## A273385.P10511291722535335657

`xor(A057427(n), A273335(n))`
-/

namespace A273385.P10511291722535335657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057427 n) (A273335 n)

end

end A273385.P10511291722535335657

namespace A273385

/-- `xor(A057427(n), A273335(n))` -/
def P10511291722535335657.Spec : Prop :=
  ∀ n, P10511291722535335657.a n = A273385 n

end A273385

/-! ## A273385.P10871192389056809245

`xor(A171386(n+1), A273767(n))`
-/

namespace A273385.P10871192389056809245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A171386 (n + 1)) (A273767 n)

end

end A273385.P10871192389056809245

namespace A273385

/-- `xor(A171386(n+1), A273767(n))` -/
def P10871192389056809245.Spec : Prop :=
  ∀ n, P10871192389056809245.a n = A273385 n

end A273385

/-! ## A273385.P14327729730365505393

`xor(A279879(2*n)², A185012(n+1))`
-/

namespace A273385.P14327729730365505393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A279879 (2 * n) ^ 2) (A185012 (n + 1))

end

end A273385.P14327729730365505393

namespace A273385

/-- `xor(A279879(2*n)², A185012(n+1))` -/
def P14327729730365505393.Spec : Prop :=
  ∀ n, P14327729730365505393.a n = A273385 n

end A273385

/-! ## A273385.P7979252515879690586

`xor(A178334(A178334(n)²), A273335(n))`
-/

namespace A273385.P7979252515879690586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A178334 (A178334 n ^ 2).toNat) (A273335 n)

end

end A273385.P7979252515879690586

namespace A273385

/-- `xor(A178334(A178334(n)²), A273335(n))` -/
def P7979252515879690586.Spec : Prop :=
  ∀ n, P7979252515879690586.a n = A273385 n

end A273385

/-!
# A273386: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 659", based on the 5-celled von Neumann neighborhood.

The programs for A273386, the canonical program `A273386.P16511862658586062519` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273386 has offset 0).

The definition of A273386 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2711 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273386.P14525608491993148817

`ogf((1+2x+5x^2+12x^3-20x^4+8x^5)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A273386.P14525608491993148817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 5, 12, -20, 8] [1, -4, 6, -4, 1] n

end

end A273386.P14525608491993148817

namespace A273386

/-- `ogf((1+2x+5x^2+12x^3-20x^4+8x^5)/(1-4x+6x^2-4x^3+x^4))` -/
def P14525608491993148817.Spec : Prop :=
  ∀ n, P14525608491993148817.a n = A273386 n

/-- Found by the tactic `generating_function`. -/
theorem P14525608491993148817.correct : P14525608491993148817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A273386, Nat.add_sub_cancel, A273386.P14525608491993148817.a, A273386.P16511862658586062519.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A273386

/-! ## A273386.P16511862658586062519

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=23, a(3)=72, a(4)=153, a(5)=274`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273386

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16511862658586062519.Spec : Prop :=
  ∀ n, P16511862658586062519.a n = A273386 n

theorem P16511862658586062519.correct : P16511862658586062519.Spec := by
  intro n
  simp only [A273386]

end A273386

/-! ## A273386.P4204722542083109077

`∑[A273384(n)]`
-/

namespace A273386.P4204722542083109077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P4204722542083109077

namespace A273386

/-- `∑[A273384(n)]` -/
def P4204722542083109077.Spec : Prop :=
  ∀ n, P4204722542083109077.a n = A273386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4204722542083109077.correct : P4204722542083109077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273386] [A273386.P4204722542083109077.f1, A273386.P4204722542083109077.a, A273386.P16511862658586062519.a] [A273384, A273384.P13229125259195205705.a]

end A273386

/-! ## A273386.P15078222011750979948

`∑[or(1, A273334(n))]`
-/

namespace A273386.P15078222011750979948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273334 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P15078222011750979948

namespace A273386

/-- `∑[or(1, A273334(n))]` -/
def P15078222011750979948.Spec : Prop :=
  ∀ n, P15078222011750979948.a n = A273386 n

end A273386

/-! ## A273386.P3481529969839303388

`∑[or(1, A273766(n))]`
-/

namespace A273386.P3481529969839303388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A273766 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P3481529969839303388

namespace A273386

/-- `∑[or(1, A273766(n))]` -/
def P3481529969839303388.Spec : Prop :=
  ∀ n, P3481529969839303388.a n = A273386 n

end A273386

/-! ## A273386.P10023776455038818202

`∑[or(1, Δ[A082562(n)]²)]`
-/

namespace A273386.P10023776455038818202
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082562 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((f2 (n + 1) - f2 n) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P10023776455038818202

namespace A273386

/-- `∑[or(1, Δ[A082562(n)]²)]` -/
def P10023776455038818202.Spec : Prop :=
  ∀ n, P10023776455038818202.a n = A273386 n

end A273386

/-! ## A273386.P7522969428418250931

`∑[(2*n+1)²-C(4*n, A000041(2*n+1))]`
-/

namespace A273386.P7522969428418250931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - (Nat.choose (4 * n) (A000041 (2 * n + 1)).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P7522969428418250931

namespace A273386

/-- `∑[(2*n+1)²-C(4*n, A000041(2*n+1))]` -/
def P7522969428418250931.Spec : Prop :=
  ∀ n, P7522969428418250931.a n = A273386 n

end A273386

/-! ## A273386.P4683671735394567118

`∑[A273334(n)+A267870(n+1)]`
-/

namespace A273386.P4683671735394567118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n + A267870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P4683671735394567118

namespace A273386

/-- `∑[A273334(n)+A267870(n+1)]` -/
def P4683671735394567118.Spec : Prop :=
  ∀ n, P4683671735394567118.a n = A273386 n

end A273386

/-! ## A273386.P3895948170549770401

`∑[A273334(n)+A267878(n+1)]`
-/

namespace A273386.P3895948170549770401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273334 n + A267878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P3895948170549770401

namespace A273386

/-- `∑[A273334(n)+A267878(n+1)]` -/
def P3895948170549770401.Spec : Prop :=
  ∀ n, P3895948170549770401.a n = A273386 n

end A273386

/-! ## A273386.P10386570185562361382

`A000447(n+1)-4*3%A000125(n)`
-/

namespace A273386.P10386570185562361382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (n + 1) - 4 * Int.tmod 3 (A000125 n)

end

end A273386.P10386570185562361382

namespace A273386

/-- `A000447(n+1)-4*3%A000125(n)` -/
def P10386570185562361382.Spec : Prop :=
  ∀ n, P10386570185562361382.a n = A273386 n

end A273386

/-! ## A273386.P10246219241233930247

`A273336(n)+A110654(A004275(n))`
-/

namespace A273386.P10246219241233930247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273336 n + A110654 (A004275 n).toNat

end

end A273386.P10246219241233930247

namespace A273386

/-- `A273336(n)+A110654(A004275(n))` -/
def P10246219241233930247.Spec : Prop :=
  ∀ n, P10246219241233930247.a n = A273386 n

end A273386

/-! ## A273386.P11900051866334977195

`A000447(n+1)-12%A000125(A000203(n+1))`
-/

namespace A273386.P11900051866334977195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (n + 1) - Int.tmod 12 (A000125 (A000203 (n + 1)).toNat)

end

end A273386.P11900051866334977195

namespace A273386

/-- `A000447(n+1)-12%A000125(A000203(n+1))` -/
def P11900051866334977195.Spec : Prop :=
  ∀ n, P11900051866334977195.a n = A273386 n

end A273386

/-! ## A273386.P15457597786533485744

`A273768(n)+A046698(n)`
-/

namespace A273386.P15457597786533485744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273768 n + A046698 n

end

end A273386.P15457597786533485744

namespace A273386

/-- `A273768(n)+A046698(n)` -/
def P15457597786533485744.Spec : Prop :=
  ∀ n, P15457597786533485744.a n = A273386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15457597786533485744.correct : P15457597786533485744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A273386] [A273386.P15457597786533485744.a, A273386.P16511862658586062519.a] [A046698, A046698.P7385547556069971027.a, A273768, A273768.P13988949307027164235.a]

end A273386

/-! ## A273386.P140145833322945346

`∑[(2*n+1)²-and(n-3, 2^(n+1))]`
-/

namespace A273386.P140145833322945346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - Int.land ((n : ℤ) - 3) (2 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P140145833322945346

namespace A273386

/-- `∑[(2*n+1)²-and(n-3, 2^(n+1))]` -/
def P140145833322945346.Spec : Prop :=
  ∀ n, P140145833322945346.a n = A273386 n

end A273386

/-! ## A273386.P3276789963145844926

`∑[(2*n+1)²-C(4*n, A000032(2*n))]`
-/

namespace A273386.P3276789963145844926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) ^ 2 : ℤ) - (Nat.choose (4 * n) (A000032 (2 * n)).toNat : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273386.P3276789963145844926

namespace A273386

/-- `∑[(2*n+1)²-C(4*n, A000032(2*n))]` -/
def P3276789963145844926.Spec : Prop :=
  ∀ n, P3276789963145844926.a n = A273386 n

end A273386

/-!
# A273387: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 659", based on the 5-celled von Neumann neighborhood.

The programs for A273387, the canonical program `A273387.P18167707099049341931` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273387 has offset 0).

The definition of A273387 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2882 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A273387.P18167707099049341931

`ogf((4+4x+12x^2-20x^3+8x^4)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A273387

/-- `ogf((4+4x+12x^2-20x^3+8x^4)/(1-2x+x^2))` -/
def P18167707099049341931.Spec : Prop :=
  ∀ n, P18167707099049341931.a n = A273387 n

theorem P18167707099049341931.correct : P18167707099049341931.Spec := by
  intro n
  simp only [A273387]

end A273387

/-!
# A273388: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 662", based on the 5-celled von Neumann neighborhood.

The programs for A273388, there is no canonical definition to state claims against.
-/

/-! ## A273388.P925677889152537068

`A273391(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273388.P925677889152537068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273391 (n - 1) + a (n - 1)

end

end A273388.P925677889152537068

/-! ## A273388.P8549497183098769507

`Δ[A273390(n)]-A273391(n)`
-/

namespace A273388.P8549497183098769507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273391 n

end

end A273388.P8549497183098769507

/-! ## A273388.P2639183130155983882

`A273390(n+1)-(A273391(n)+A273390(n))`
-/

namespace A273388.P2639183130155983882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273390 (n + 1) - (A273391 n + A273390 n)

end

end A273388.P2639183130155983882

/-! ## A273388.P2279710644486438853

`n+1+A001489(n)+∑[A273391(n)]-A273391(n)`
-/

namespace A273388.P2279710644486438853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A001489 n + (∑ j ∈ Finset.range (n + 1), f1 j - A273391 n))

end

end A273388.P2279710644486438853

/-! ## A273388.P1094982813888051642

`A141310(∑[A273391(n)]-A273391(n))`
-/

namespace A273388.P1094982813888051642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (∑ j ∈ Finset.range (n + 1), f1 j - A273391 n).toNat

end

end A273388.P1094982813888051642

/-!
# A273389: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 662", based on the 5-celled von Neumann neighborhood.

The programs for A273389, there is no canonical definition to state claims against.
-/

/-! ## A273389.P1044090965078338001

`A273388(2^n-1)`
-/

namespace A273389.P1044090965078338001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (2 ^ n - 1)

end

end A273389.P1044090965078338001

/-! ## A273389.P14785842254830890417

`record[A273388(A173787(n))]`
-/

namespace A273389.P14785842254830890417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (A173787 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273389.P14785842254830890417

/-! ## A273389.P12960010392767657849

`record[A273388(Δ[A228693(n)])]`
-/

namespace A273389.P12960010392767657849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273389.P12960010392767657849

/-! ## A273389.P10041643349047770967

`record[A273388(A324865(n+1))]`
-/

namespace A273389.P10041643349047770967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (A324865 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273389.P10041643349047770967

/-!
# A273390: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 662", based on the 5-celled von Neumann neighborhood.

The programs for A273390, there is no canonical definition to state claims against.
-/

/-! ## A273390.P5962514650117394119

`∑[∑[A273391(n)]+1-A273391(n)]`
-/

namespace A273390.P5962514650117394119
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273391 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (1 - A273391 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273390.P5962514650117394119

/-! ## A273390.P10064282003954806774

`∑[A273388(n)]`
-/

namespace A273390.P10064282003954806774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273390.P10064282003954806774

/-! ## A273390.P4602626656131550226

`A273388(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A273390.P4602626656131550226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273388 n + a (A023443 n).toNat

end

end A273390.P4602626656131550226

/-! ## A273390.P13389400091515439262

`A273388(A000027(n))+a(n-1)` with `a(0)=1`
-/

namespace A273390.P13389400091515439262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273388 (A000027 n).toNat + a (n - 1)

end

end A273390.P13389400091515439262

/-! ## A273390.P7302978563462921990

`a(n-1)+A273388(n)+A000007(n)` with `a(0)=1`
-/

namespace A273390.P7302978563462921990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A273388 n + A000007 n)

end

end A273390.P7302978563462921990

/-! ## A273390.P10406400297206071575

`a(n-1)+or(A183919(n+1), A273388(n))` with `a(0)=1`
-/

namespace A273390.P10406400297206071575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lor (A183919 (n + 1)) (A273388 n)

end

end A273390.P10406400297206071575

/-!
# A273391: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 662", based on the 5-celled von Neumann neighborhood.

The programs for A273391, there is no canonical definition to state claims against.
-/

/-! ## A273391.P11775978027986457187

`Δ[A273388(n)]`
-/

namespace A273391.P11775978027986457187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273391.P11775978027986457187

/-! ## A273391.P16902186986139573593

`A273388(1+n)-A273388(n)`
-/

namespace A273391.P16902186986139573593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (1 + n) - A273388 n

end

end A273391.P16902186986139573593

/-! ## A273391.P18143423216866725125

`A273388(n+1)+A001489(A273388(n))`
-/

namespace A273391.P18143423216866725125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273388 (n + 1) + A001489 (A273388 n).toNat

end

end A273391.P18143423216866725125

/-!
# A273392: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 670", based on the 5-celled von Neumann neighborhood.

The programs for A273392, there is no canonical definition to state claims against.
-/

/-! ## A273392.P1504449890804918732

`A273395(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A273392.P1504449890804918732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273395 (n - 1) + a (n - 1)

end

end A273392.P1504449890804918732

/-! ## A273392.P5830943052133187380

`Δ[A273394(n)]-A273395(n)`
-/

namespace A273392.P5830943052133187380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273394 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A273395 n

end

end A273392.P5830943052133187380

/-! ## A273392.P521777868823791701

`A273394(n+1)-(A273395(n)+A273394(n))`
-/

namespace A273392.P521777868823791701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273394 (n + 1) - (A273395 n + A273394 n)

end

end A273392.P521777868823791701

/-! ## A273392.P14620419897240104582

`A141310(∑[A273395(n)]-A273395(n))`
-/

namespace A273392.P14620419897240104582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273395 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (∑ j ∈ Finset.range (n + 1), f1 j - A273395 n).toNat

end

end A273392.P14620419897240104582

/-!
# A273393: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 670", based on the 5-celled von Neumann neighborhood.

The programs for A273393, there is no canonical definition to state claims against.
-/

/-! ## A273393.P1698792349275520515

`A273392(2^n-1)`
-/

namespace A273393.P1698792349275520515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 (2 ^ n - 1)

end

end A273393.P1698792349275520515

/-! ## A273393.P18178134717899089003

`record[A273392(Δ[A228693(n)])]`
-/

namespace A273393.P18178134717899089003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273393.P18178134717899089003

/-! ## A273393.P3361765528098214824

`record[A273392(A324865(n+1))]`
-/

namespace A273393.P3361765528098214824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 (A324865 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273393.P3361765528098214824

/-! ## A273393.P13234116082183471358

`record[A273392(A324876(n+1))]`
-/

namespace A273393.P13234116082183471358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 (A324876 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A273393.P13234116082183471358

/-!
# A273394: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 670", based on the 5-celled von Neumann neighborhood.

The programs for A273394, there is no canonical definition to state claims against.
-/

/-! ## A273394.P10408173659941451866

`∑[A273395(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A273394.P10408173659941451866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A273395 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273394.P10408173659941451866

/-! ## A273394.P5474832377775678033

`∑[∑[A273395(n)]+1-A273395(n)]`
-/

namespace A273394.P5474832377775678033
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273395 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (1 - A273395 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273394.P5474832377775678033

/-! ## A273394.P6366856238258944338

`∑[A273392(n)]`
-/

namespace A273394.P6366856238258944338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A273394.P6366856238258944338

/-! ## A273394.P10338257640729317741

`A273392(n)+a(n-A057427(n))` with `a(0)=1`
-/

namespace A273394.P10338257640729317741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A273392 n + a ((n : ℤ) - A057427 n).toNat

end

end A273394.P10338257640729317741

/-!
# A273395: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 670", based on the 5-celled von Neumann neighborhood.

The programs for A273395, there is no canonical definition to state claims against.
-/

/-! ## A273395.P5789633037751237320

`Δ[A273392(n)]`
-/

namespace A273395.P5789633037751237320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A273395.P5789633037751237320

/-! ## A273395.P6769572116625685369

`A273392(1+n)-A273392(n)`
-/

namespace A273395.P6769572116625685369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273392 (1 + n) - A273392 n

end

end A273395.P6769572116625685369

/-! ## A273395.P10730072688468609837

`A000005(∑[record[A336818(2*(n+2))]])`
-/

namespace A273395.P10730072688468609837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336818 (2 * (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A273395.P10730072688468609837

/-!
# A273396: Indecomposable collections of multisets with a total of n objects having entries {1,2,...,k} for some k<=n or INVERTi transform of A255906.

The programs for A273396, there is no canonical definition to state claims against.
-/

/-! ## A273396.P5675340030170818002

`3*A325362(a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A273396.P5675340030170818002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * A325362 (a (n - 1)).toNat

end

end A273396.P5675340030170818002

/-! ## A273396.P16953961069138044360

`3*A325399(a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A273396.P16953961069138044360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * A325399 (a (n - 1)).toNat

end

end A273396.P16953961069138044360

/-!
# A273397: a(n) = Fibonacci(Catalan(n)).

The programs for A273397, the canonical program `A273397.P6776923368005567381` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273397 has offset 0).

The definition of A273397 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(A000108(n))` (program `A273397.P6776923368005567381`, by `A273397.P6776923368005567381.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A273397.P6776923368005567381

`A000045(A000108(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A273397

/-- `A000045(A000108(n))` -/
def P6776923368005567381.Spec : Prop :=
  ∀ n, P6776923368005567381.a n = A273397 n

theorem P6776923368005567381.correct : P6776923368005567381.Spec := by
  intro n
  simp only [A273397]

end A273397

/-! ## A273397.P7661506700987869151

`A000045(C(2*n, n)/(n+1))`
-/

namespace A273397.P7661506700987869151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ))).toNat

end

end A273397.P7661506700987869151

namespace A273397

/-- `A000045(C(2*n, n)/(n+1))` -/
def P7661506700987869151.Spec : Prop :=
  ∀ n, P7661506700987869151.a n = A273397 n

end A273397

/-!
# A273398: a(n) = Catalan(Fibonacci(n)).

The programs for A273398, the canonical program `A273398.P14451358136939616418` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273398 has offset 0).

The definition of A273398 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000108(A000045(n))` (program `A273398.P14451358136939616418`, by `A273398.P14451358136939616418.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A273398.P14451358136939616418

`A000108(A000045(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A273398

/-- `A000108(A000045(n))` -/
def P14451358136939616418.Spec : Prop :=
  ∀ n, P14451358136939616418.a n = A273398 n

theorem P14451358136939616418.correct : P14451358136939616418.Spec := by
  intro n
  simp only [A273398]

end A273398

/-! ## A273398.P18069635107256691356

`A089408(A001588(n))`
-/

namespace A273398.P18069635107256691356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (A001588 n).toNat

end

end A273398.P18069635107256691356

namespace A273398

/-- `A089408(A001588(n))` -/
def P18069635107256691356.Spec : Prop :=
  ∀ n, P18069635107256691356.a n = A273398 n

end A273398

/-! ## A273398.P175720496291819991

`A057977(A055389(n))`
-/

namespace A273398.P175720496291819991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057977 (A055389 n).toNat

end

end A273398.P175720496291819991

namespace A273398

/-- `A057977(A055389(n))` -/
def P175720496291819991.Spec : Prop :=
  ∀ n, P175720496291819991.a n = A273398 n

end A273398

/-! ## A273398.P8345581613148245453

`A120588(A001611(n))`
-/

namespace A273398.P8345581613148245453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (A001611 n).toNat

end

end A273398.P8345581613148245453

namespace A273398

/-- `A120588(A001611(n))` -/
def P8345581613148245453.Spec : Prop :=
  ∀ n, P8345581613148245453.a n = A273398 n

end A273398

/-!
# A273399: a(n) = Catalan(Catalan(n)).

The programs for A273399, the canonical program `A273399.P2234011479383046362` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A273399 has offset 0).

The definition of A273399 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000108(A000108(n))` (program `A273399.P2234011479383046362`, by `A273399.P2234011479383046362.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A273399.P2234011479383046362

`A000108(A000108(n))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A273399

/-- `A000108(A000108(n))` -/
def P2234011479383046362.Spec : Prop :=
  ∀ n, P2234011479383046362.a n = A273399 n

theorem P2234011479383046362.correct : P2234011479383046362.Spec := by
  intro n
  simp only [A273399]

end A273399

/-! ## A273399.P8312541397260284198

`A000108(C(2*n, n)/(n+1))`
-/

namespace A273399.P8312541397260284198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (SequenceMachineLib.roundAway ((Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ))).toNat

end

end A273399.P8312541397260284198

namespace A273399

/-- `A000108(C(2*n, n)/(n+1))` -/
def P8312541397260284198.Spec : Prop :=
  ∀ n, P8312541397260284198.a n = A273399 n

end A273399

