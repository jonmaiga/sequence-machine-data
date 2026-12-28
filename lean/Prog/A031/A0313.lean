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
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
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
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_grind_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A031300: Position of n-th 1 in A031298.

The programs for A031300, there is no canonical definition to state claims against.
-/

/-! ## A031300.P7823323607677113172

`eq[1, A031298(n)]`
-/

namespace A031300.P7823323607677113172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031300.P7823323607677113172

/-! ## A031300.P3003014196912484772

`lt[(1-A031298(n+1))², 1]+1`
-/

namespace A031300.P3003014196912484772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031300.P3003014196912484772

/-! ## A031300.P3898230585407436045

`record[gcd(n+1, A031298(C(n+1, n))+n)]`
-/

namespace A031300.P3898230585407436045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A031298 (Nat.choose (n + 1) n) + (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031300.P3898230585407436045

/-! ## A031300.P14213215895399131439

`lt[(1-A031298(A000038(n)+n))², 1]`
-/

namespace A031300.P14213215895399131439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A031298 (A000038 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031300.P14213215895399131439

/-! ## A031300.P3618864617515006524

`record[gcd(n+1-A031298(n), A000290(n))]`
-/

namespace A031300.P3618864617515006524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1 : ℤ) - A031298 n) (A000290 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031300.P3618864617515006524

/-!
# A031301: Position of n-th 2 in A031298.

The programs for A031301, there is no canonical definition to state claims against.
-/

/-! ## A031301.P17840469564706353820

`eq[2, A031298(n)]`
-/

namespace A031301.P17840469564706353820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031301.P17840469564706353820

/-! ## A031301.P639142386616552712

`lt[(2-A031298(n-char[1]))², 1]`
-/

namespace A031301.P639142386616552712
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A031298 (n - (if ∃ j, f2 j = n then 1 else 0))) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A031301.P639142386616552712

/-! ## A031301.P11125857782216082976

`lt[(2-A031298(n+1))², 1]+1`
-/

namespace A031301.P11125857782216082976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031301.P11125857782216082976

/-! ## A031301.P7353444512684722906

`record[gcd(n+2, A031298(n+2)+n)]`
-/

namespace A031301.P7353444512684722906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A031298 (n + 2) + (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031301.P7353444512684722906

/-! ## A031301.P18079365720380784894

`A004526(2*lt[(2-A031298(n))², 1])`
-/

namespace A031301.P18079365720380784894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A031298 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A031301.P18079365720380784894

/-!
# A031302: Position of n-th 3 in A031298.

The programs for A031302, there is no canonical definition to state claims against.
-/

/-! ## A031302.P13804677071325043159

`eq[3, A031298(n)]`
-/

namespace A031302.P13804677071325043159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031302.P13804677071325043159

/-! ## A031302.P15125570727728565605

`lt[(3-A031298(n+1))², 1]+1`
-/

namespace A031302.P15125570727728565605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031302.P15125570727728565605

/-! ## A031302.P15249627129079012912

`record[gcd(n+3, A031298(n+3)+n)]`
-/

namespace A031302.P15249627129079012912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 3 : ℤ) (A031298 (n + 3) + (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031302.P15249627129079012912

/-! ## A031302.P17935240050332494312

`lt[(3-A031298(n^floor(atan(n))))², 1]`
-/

namespace A031302.P17935240050332494312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A031298 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031302.P17935240050332494312

/-! ## A031302.P3866851166783374250

`lt[(3-A031298(A000007(n)+n))², 1]`
-/

namespace A031302.P3866851166783374250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A031298 (A000007 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031302.P3866851166783374250

/-! ## A031302.P13178056491545331970

`lt[(3-A031298(A000038(n)+n))², 1]`
-/

namespace A031302.P13178056491545331970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - A031298 (A000038 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031302.P13178056491545331970

/-!
# A031303: Position of n-th 4 in A031298.

The programs for A031303, there is no canonical definition to state claims against.
-/

/-! ## A031303.P6801895338971481261

`eq[4, A031298(n)]`
-/

namespace A031303.P6801895338971481261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031303.P6801895338971481261

/-! ## A031303.P3269699021879923398

`lt[(4-A031298(n+1))², 1]+1`
-/

namespace A031303.P3269699021879923398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031303.P3269699021879923398

/-! ## A031303.P15722596400977983777

`record[gcd(n+4, A031298(n+4)+n)]`
-/

namespace A031303.P15722596400977983777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 4 : ℤ) (A031298 (n + 4) + (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031303.P15722596400977983777

/-! ## A031303.P15672560405233185563

`lt[(4-A031298(n^floor(atan(n))))², 1]`
-/

namespace A031303.P15672560405233185563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A031298 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031303.P15672560405233185563

/-! ## A031303.P475096447945710840

`lt[(4-A031298(A000007(n)+n))², 1]`
-/

namespace A031303.P475096447945710840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A031298 (A000007 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031303.P475096447945710840

/-! ## A031303.P8570153264000802755

`lt[(4-A031298(A000038(n)+n))², 1]`
-/

namespace A031303.P8570153264000802755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A031298 (A000038 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031303.P8570153264000802755

/-!
# A031304: Position of n-th 5 in A031298.

The programs for A031304, there is no canonical definition to state claims against.
-/

/-! ## A031304.P4137718276238935786

`eq[5, A031298(n)]`
-/

namespace A031304.P4137718276238935786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031304.P4137718276238935786

/-! ## A031304.P13790388616936085147

`lt[(5-A031298(n+1))², 1]+1`
-/

namespace A031304.P13790388616936085147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031304.P13790388616936085147

/-! ## A031304.P4872537226550445987

`lt[(5-A031298(A028310(n)))², 1]`
-/

namespace A031304.P4872537226550445987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - A031298 (A028310 n).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031304.P4872537226550445987

/-! ## A031304.P13528205518325160613

`lt[(5-A031298(A004526(2*n)))², 1]`
-/

namespace A031304.P13528205518325160613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - A031298 (A004526 (2 * n)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031304.P13528205518325160613

/-! ## A031304.P2433758181247392722

`lt[(5-A031298(A233583(n+1)))², 1]`
-/

namespace A031304.P2433758181247392722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - A031298 (A233583 (n + 1)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031304.P2433758181247392722

/-!
# A031305: Position of n-th 6 in A031298.

The programs for A031305, there is no canonical definition to state claims against.
-/

/-! ## A031305.P3659217733029168145

`eq[6, A031298(n)]`
-/

namespace A031305.P3659217733029168145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031305.P3659217733029168145

/-! ## A031305.P16930429321961393019

`lt[(6-A031298(n+1))², 1]+1`
-/

namespace A031305.P16930429321961393019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031305.P16930429321961393019

/-! ## A031305.P6318845612401414422

`lt[(6-A031298(or(n, C(2, n))))², 1]`
-/

namespace A031305.P6318845612401414422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 - A031298 (Nat.lor n (Nat.choose 2 n))) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031305.P6318845612401414422

/-! ## A031305.P10144973161742184596

`lt[(6-A031298(A000038(n)+n))², 1]`
-/

namespace A031305.P10144973161742184596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 - A031298 (A000038 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031305.P10144973161742184596

/-! ## A031305.P15413741787974237996

`lt[(6-A031298(abs(A103517(n)%2-n)))², 1]`
-/

namespace A031305.P15413741787974237996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 - A031298 |Int.tmod (A103517 n) 2 - (n : ℤ)|.toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031305.P15413741787974237996

/-!
# A031306: Position of n-th 7 in A031298.

The programs for A031306, there is no canonical definition to state claims against.
-/

/-! ## A031306.P10671096372921292721

`eq[7, A031298(n)]`
-/

namespace A031306.P10671096372921292721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031306.P10671096372921292721

/-! ## A031306.P14239329433057858095

`lt[(7-A031298(n+1))², 1]+1`
-/

namespace A031306.P14239329433057858095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031306.P14239329433057858095

/-! ## A031306.P1627200829301951774

`lt[(7-A031298(A028310(n)))², 1]`
-/

namespace A031306.P1627200829301951774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 - A031298 (A028310 n).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031306.P1627200829301951774

/-! ## A031306.P13560155490021018155

`lt[(7-A031298(A000007(n)+n))², 1]`
-/

namespace A031306.P13560155490021018155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 - A031298 (A000007 n + (n : ℤ)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031306.P13560155490021018155

/-! ## A031306.P3848598839919564336

`lt[(7-A031298(or(n, A000007(n))))², 1]`
-/

namespace A031306.P3848598839919564336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 - A031298 (Int.lor (n : ℤ) (A000007 n)).toNat) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031306.P3848598839919564336

/-!
# A031307: Position of n-th 8 in A031298.

The programs for A031307, there is no canonical definition to state claims against.
-/

/-! ## A031307.P14700869100396193583

`eq[8, A031298(n)]`
-/

namespace A031307.P14700869100396193583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031307.P14700869100396193583

/-! ## A031307.P1940709632211355272

`lt[(8-A031298(n+1))², 1]+1`
-/

namespace A031307.P1940709632211355272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 - A031298 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A031307.P1940709632211355272

/-! ## A031307.P8521001293439059550

`lt[(8-A031298(2*n-n))², 1]`
-/

namespace A031307.P8521001293439059550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 - A031298 (2 * n - n)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031307.P8521001293439059550

/-! ## A031307.P9831672473518765556

`lt[(A031298(n)-A329513(n))², 1]`
-/

namespace A031307.P9831672473518765556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A031298 n - A329513 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A031307.P9831672473518765556

/-! ## A031307.P18142906294863467481

`xor(A031295(n+1), A057427(A001891(n)))`
-/

namespace A031307.P18142906294863467481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A031295 (n + 1)) (A057427 (A001891 n).toNat)

end

end A031307.P18142906294863467481

/-!
# A031308: Position of n-th 9 in A031298.

The programs for A031308, there is no canonical definition to state claims against.
-/

/-! ## A031308.P8611217034090776187

`lt[8, A031298(n)]`
-/

namespace A031308.P8611217034090776187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031308.P8611217034090776187

/-! ## A031308.P12885269360255359152

`A000027(eq[9, A031298(n)])`
-/

namespace A031308.P12885269360255359152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031308.P12885269360255359152

/-! ## A031308.P10670343030513370782

`eq[9, A031298(A028310(n))]`
-/

namespace A031308.P10670343030513370782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031308.P10670343030513370782

/-! ## A031308.P7320480047476822094

`A087156(eq[9, A031298(n)])`
-/

namespace A031308.P7320480047476822094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031308.P7320480047476822094

/-! ## A031308.P3972971482642625961

`eq[A031298(n), A100401(n)]`
-/

namespace A031308.P3972971482642625961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100401 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P3972971482642625961

/-! ## A031308.P9460933218706596334

`eq[A031298(n), A100403(n)]`
-/

namespace A031308.P9460933218706596334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100403 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P9460933218706596334

/-! ## A031308.P5416578337316674059

`eq[A031298(n), A168094(n)]`
-/

namespace A031308.P5416578337316674059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P5416578337316674059

/-! ## A031308.P331020341982205515

`eq[A031298(n), A066586(n+1)]`
-/

namespace A031308.P331020341982205515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066586 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P331020341982205515

/-! ## A031308.P313999426373245688

`eq[A031298(n), A094327(n+1)]`
-/

namespace A031308.P313999426373245688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094327 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P313999426373245688

/-! ## A031308.P4584858733794358877

`eq[A031298(n), A291092(n+1)]`
-/

namespace A031308.P4584858733794358877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291092 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P4584858733794358877

/-! ## A031308.P12275639766541553189

`eq[(A057427(n)+2)², A031298(n)]`
-/

namespace A031308.P12275639766541553189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031308.P12275639766541553189

/-! ## A031308.P21381389536413755

`eq[1, A031298(n)/A040073(A056896(n+1))]`
-/

namespace A031308.P21381389536413755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031298 n : ℚ) / (A040073 (A056896 (n + 1)).toNat : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A031308.P21381389536413755

/-!
# A031310: Write n in base 10, complement each digit and juxtapose.

The programs for A031310, there is no canonical definition to state claims against.
-/

/-! ## A031310.P941470205008357392

`9-A033307(n)`
-/

namespace A031310.P941470205008357392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A033307 n

end

end A031310.P941470205008357392

/-! ## A031310.P3927119631986167454

`9-Δ[A054632(n)]`
-/

namespace A031310.P3927119631986167454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - (f1 (n + 1) - f1 n)

end

end A031310.P3927119631986167454

/-! ## A031310.P15296701892324537328

`9-A007376(1+n)`
-/

namespace A031310.P15296701892324537328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A007376 (1 + n)

end

end A031310.P15296701892324537328

/-! ## A031310.P8589817140818797516

`9-A261333(n)%10`
-/

namespace A031310.P8589817140818797516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - Int.tmod (A261333 n) 10

end

end A031310.P8589817140818797516

/-! ## A031310.P6352507822633232536

`n+10-A098727(n+1)`
-/

namespace A031310.P6352507822633232536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 10 : ℤ) - A098727 (n + 1)

end

end A031310.P6352507822633232536

/-! ## A031310.P16767983587026046181

`a(n-1)-Δ[A007376(n)]` with `a(0)=8`
-/

namespace A031310.P16767983587026046181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 n

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  a (n - 1) - (f1 (n + 1) - f1 n)

end

end A031310.P16767983587026046181

/-! ## A031310.P1141928368640699988

`9-A108712(2*n+1)`
-/

namespace A031310.P1141928368640699988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A108712 (2 * n + 1)

end

end A031310.P1141928368640699988

/-! ## A031310.P18264722162791873383

`A098728(n)+8-n`
-/

namespace A031310.P18264722162791873383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098728 n + (8 - (n : ℤ))

end

end A031310.P18264722162791873383

/-! ## A031310.P9242508212805095543

`A098732(n+2)+7-n`
-/

namespace A031310.P9242508212805095543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098732 (n + 2) + (7 - (n : ℤ))

end

end A031310.P9242508212805095543

/-!
# A031311: a(n)=least k such that base 10 representation of n begins at s(k), where s=A031310.

The programs for A031311, there is no canonical definition to state claims against.
-/

/-! ## A031311.P15373935876701810639

`A229186(A061601(n+1))%A064262(A003215(n))`
-/

namespace A031311.P15373935876701810639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A229186 (A061601 (n + 1)).toNat) (A064262 (A003215 n).toNat)

end

end A031311.P15373935876701810639

/-! ## A031311.P5515003745312451994

`A359546(A077806(n+1))+A229186(A061601(n+1))`
-/

namespace A031311.P5515003745312451994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359546 (A077806 (n + 1)).toNat + A229186 (A061601 (n + 1)).toNat

end

end A031311.P5515003745312451994

/-! ## A031311.P8070911463923662928

`A229186(A061601(n+1)%A185128(n+1))`
-/

namespace A031311.P8070911463923662928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229186 (Int.tmod (A061601 (n + 1)) (A185128 (n + 1))).toNat

end

end A031311.P8070911463923662928

/-! ## A031311.P15130245289439423574

`A229186(A061601(n+1))+A112526(A034708(3*(n+1)))`
-/

namespace A031311.P15130245289439423574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229186 (A061601 (n + 1)).toNat + A112526 (A034708 (3 * (n + 1))).toNat

end

end A031311.P15130245289439423574

/-!
# A031312: Successive digits of odd numbers.

The programs for A031312, there is no canonical definition to state claims against.
-/

/-! ## A031312.P3874022425962421358

`A000007(n)+Δ[A067115(A028310(n))]`
-/

namespace A031312.P3874022425962421358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067115 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A031312.P3874022425962421358

/-! ## A031312.P821410472023117510

`A067115(n+1)+A000007(n)-A067115(A028310(n))`
-/

namespace A031312.P821410472023117510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067115 (n + 1) + (A000007 n - A067115 (A028310 n).toNat)

end

end A031312.P821410472023117510

/-! ## A031312.P12008943005582860138

`A067115(n+1)+A057428(n)*A067115(A028310(n))`
-/

namespace A031312.P12008943005582860138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067115 (n + 1) + A057428 n * A067115 (A028310 n).toNat

end

end A031312.P12008943005582860138

/-! ## A031312.P13356262207169204867

`Δ[A067115(A028310(n))-A057428(n)]`
-/

namespace A031312.P13356262207169204867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067115 (A028310 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A031312.P13356262207169204867

/-! ## A031312.P327807443890449279

`Δ[A067115(A028310(n))%A003215(n)]`
-/

namespace A031312.P327807443890449279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067115 (A028310 n).toNat) (A003215 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A031312.P327807443890449279

/-! ## A031312.P8232078480517590188

`Δ[A067115(A065033(2*n))-A057428(n)]`
-/

namespace A031312.P8232078480517590188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067115 (A065033 (2 * n)).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A031312.P8232078480517590188

/-! ## A031312.P876233462874913685

`or(A036211(n), A143064(A057979(n)²))`
-/

namespace A031312.P876233462874913685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A036211 n) (A143064 (A057979 n ^ 2).toNat)

end

end A031312.P876233462874913685

/-! ## A031312.P14646775815464502872

`A036987(A195207(n)²)+A036211(n)`
-/

namespace A031312.P14646775815464502872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A195207 n ^ 2).toNat + A036211 n

end

end A031312.P14646775815464502872

/-!
# A031313: Position of n-th 0 in A031312.

The programs for A031313, there is no canonical definition to state claims against.
-/

/-! ## A031313.P14992682651161616485

`eq[0, A031312(n+1)]+1`
-/

namespace A031313.P14992682651161616485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031313.P14992682651161616485

/-! ## A031313.P9714814312106669769

`eq[0, A031312(A028310(n))]`
-/

namespace A031313.P9714814312106669769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031313.P9714814312106669769

/-! ## A031313.P7231463534689001101

`A020725(eq[0, A031312(n+1)])`
-/

namespace A031313.P7231463534689001101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031313.P7231463534689001101

/-! ## A031313.P17630519770777868512

`eq[0, A031312(A065033(2*n))]`
-/

namespace A031313.P17630519770777868512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031313.P17630519770777868512

/-!
# A031314: Position of n-th 1 in A031312.

The programs for A031314, there is no canonical definition to state claims against.
-/

/-! ## A031314.P6981874527212128628

`eq[1, A031312(n+1)]+1`
-/

namespace A031314.P6981874527212128628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031314.P6981874527212128628

/-! ## A031314.P12024535994095726311

`eq[1, A031312(A000038(n)+n)]`
-/

namespace A031314.P12024535994095726311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031314.P12024535994095726311

/-! ## A031314.P5901483827955256530

`eq[A031312(A028310(n)), A057427(n)]`
-/

namespace A031314.P5901483827955256530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031314.P5901483827955256530

/-! ## A031314.P2285309380967185154

`eq[-A031312(A028310(n)), A057428(n)]`
-/

namespace A031314.P2285309380967185154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A031312 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031314.P2285309380967185154

/-! ## A031314.P11262332336120401758

`eq[A031312(A065033(2*n)), A057427(n)]`
-/

namespace A031314.P11262332336120401758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031314.P11262332336120401758

/-!
# A031315: Position of n-th 2 in A031312.

The programs for A031315, there is no canonical definition to state claims against.
-/

/-! ## A031315.P13792725727057209915

`eq[2, A031312(n+1)]+1`
-/

namespace A031315.P13792725727057209915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031315.P13792725727057209915

/-! ## A031315.P9167932499076521892

`eq[2, A031312(A028310(n))]`
-/

namespace A031315.P9167932499076521892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P9167932499076521892

/-! ## A031315.P6287013231475976634

`A020725(eq[2, A031312(n+1)])`
-/

namespace A031315.P6287013231475976634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031315.P6287013231475976634

/-! ## A031315.P10825019371108640379

`eq[2, A031312(A000007(n)+n)]`
-/

namespace A031315.P10825019371108640379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P10825019371108640379

/-! ## A031315.P12522521837448785090

`eq[2, A031312(A000038(n)+n)]`
-/

namespace A031315.P12522521837448785090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P12522521837448785090

/-! ## A031315.P16464322377543142137

`eq[2, A031312(gcd(n, A008486(n)))]`
-/

namespace A031315.P16464322377543142137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (Int.gcd (n : ℤ) (A008486 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P16464322377543142137

/-! ## A031315.P1805468780774472782

`eq[2, A031312(A065033(2*n))]`
-/

namespace A031315.P1805468780774472782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P1805468780774472782

/-! ## A031315.P13185795305304738569

`eq[2, A031312(A233583(n+1))]`
-/

namespace A031315.P13185795305304738569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031315.P13185795305304738569

/-!
# A031316: Position of n-th 3 in A031312.

The programs for A031316, there is no canonical definition to state claims against.
-/

/-! ## A031316.P14766573243986047102

`eq[3, A031312(n+1)]+1`
-/

namespace A031316.P14766573243986047102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031316.P14766573243986047102

/-! ## A031316.P3589809853745607191

`eq[3, A031312(A028310(n))]`
-/

namespace A031316.P3589809853745607191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031316.P3589809853745607191

/-! ## A031316.P13814103947480024866

`A020725(eq[3, A031312(n+1)])`
-/

namespace A031316.P13814103947480024866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031316.P13814103947480024866

/-! ## A031316.P6909063281607245464

`eq[3, A031312(A000007(n)+n)]`
-/

namespace A031316.P6909063281607245464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031316.P6909063281607245464

/-! ## A031316.P13635776089203175865

`eq[3, A031312(gcd(n, A008486(n)))]`
-/

namespace A031316.P13635776089203175865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (Int.gcd (n : ℤ) (A008486 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031316.P13635776089203175865

/-! ## A031316.P1584979547005340348

`eq[3, A031312(A065033(2*n))]`
-/

namespace A031316.P1584979547005340348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031316.P1584979547005340348

/-!
# A031317: Position of n-th 4 in A031312.

The programs for A031317, there is no canonical definition to state claims against.
-/

/-! ## A031317.P6892015940695836582

`eq[4, A031312(n+1)]+1`
-/

namespace A031317.P6892015940695836582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031317.P6892015940695836582

/-! ## A031317.P3594058030788628349

`eq[4, A031312(A028310(n))]`
-/

namespace A031317.P3594058030788628349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031317.P3594058030788628349

/-! ## A031317.P9447327358565668532

`A020725(eq[4, A031312(n+1)])`
-/

namespace A031317.P9447327358565668532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031317.P9447327358565668532

/-! ## A031317.P1702140962734207330

`eq[4, A031312(A060000(n+1))]`
-/

namespace A031317.P1702140962734207330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031317.P1702140962734207330

/-! ## A031317.P16093553508849076265

`eq[4, A031312(A065033(2*n))]`
-/

namespace A031317.P16093553508849076265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031317.P16093553508849076265

/-! ## A031317.P6748829476108496494

`eq[4, A031312(A233583(n+1))]`
-/

namespace A031317.P6748829476108496494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031317.P6748829476108496494

/-!
# A031318: Position of n-th 5 in A031312.

The programs for A031318, there is no canonical definition to state claims against.
-/

/-! ## A031318.P13069050057472162390

`eq[5, A031312(n+2)]+2`
-/

namespace A031318.P13069050057472162390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A031318.P13069050057472162390

/-! ## A031318.P12480534505073674962

`eq[5, A031312(A028310(n))]`
-/

namespace A031318.P12480534505073674962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031318.P12480534505073674962

/-! ## A031318.P1394235819011508557

`A020725(eq[5, A031312(n+1)])`
-/

namespace A031318.P1394235819011508557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031318.P1394235819011508557

/-! ## A031318.P15833921349608145355

`A153152(eq[5, A031312(n+1)])`
-/

namespace A031318.P15833921349608145355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031318.P15833921349608145355

/-! ## A031318.P8636996965305550008

`eq[5, A031312(A000007(n)+n)]`
-/

namespace A031318.P8636996965305550008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031318.P8636996965305550008

/-! ## A031318.P14068350339061371466

`eq[5, A031312(A065033(A004273(n)))]`
-/

namespace A031318.P14068350339061371466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (A004273 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031318.P14068350339061371466

/-! ## A031318.P11228794932082908512

`eq[5, A031312(A233583(n+1))]`
-/

namespace A031318.P11228794932082908512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031318.P11228794932082908512

/-!
# A031319: Position of n-th 6 in A031312.

The programs for A031319, there is no canonical definition to state claims against.
-/

/-! ## A031319.P1683540976408008920

`eq[6, A031312(n+1)]+1`
-/

namespace A031319.P1683540976408008920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031319.P1683540976408008920

/-! ## A031319.P16071551314071758810

`eq[6, A031312(A028310(n))]`
-/

namespace A031319.P16071551314071758810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031319.P16071551314071758810

/-! ## A031319.P11143383406037660735

`A020725(eq[6, A031312(n+1)])`
-/

namespace A031319.P11143383406037660735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031319.P11143383406037660735

/-! ## A031319.P6492349485060120559

`eq[6, A031312(A060000(n+1))]`
-/

namespace A031319.P6492349485060120559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031319.P6492349485060120559

/-! ## A031319.P11156987077253567086

`eq[6, A031312(A065033(2*n))]`
-/

namespace A031319.P11156987077253567086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031319.P11156987077253567086

/-! ## A031319.P17510562481307131827

`eq[6, A031312(A233583(n+1))]`
-/

namespace A031319.P17510562481307131827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031319.P17510562481307131827

/-!
# A031320: Position of n-th 7 in A031312.

The programs for A031320, there is no canonical definition to state claims against.
-/

/-! ## A031320.P11510492436761418897

`eq[7, A031312(n+1)]+1`
-/

namespace A031320.P11510492436761418897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031320.P11510492436761418897

/-! ## A031320.P6463038877785013337

`eq[7, A031312(A028310(n))]`
-/

namespace A031320.P6463038877785013337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031320.P6463038877785013337

/-! ## A031320.P10358176727212674300

`eq[7, A031312(gcd(n, A008486(n)))]`
-/

namespace A031320.P10358176727212674300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (Int.gcd (n : ℤ) (A008486 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031320.P10358176727212674300

/-! ## A031320.P13476727498711724042

`eq[7, A031312(A000007(n)+n)]`
-/

namespace A031320.P13476727498711724042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031320.P13476727498711724042

/-! ## A031320.P7969661522212553739

`eq[7, A031312(A060000(n+1))]`
-/

namespace A031320.P7969661522212553739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031320.P7969661522212553739

/-! ## A031320.P18218144853788035143

`eq[7, A031312(A233583(n+1))]`
-/

namespace A031320.P18218144853788035143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031320.P18218144853788035143

/-!
# A031321: Position of n-th 8 in A031312.

The programs for A031321, there is no canonical definition to state claims against.
-/

/-! ## A031321.P13324237194982519157

`eq[8, A031312(n+1)]+1`
-/

namespace A031321.P13324237194982519157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031321.P13324237194982519157

/-! ## A031321.P8978137737875321999

`eq[8, A031312(A028310(n))]`
-/

namespace A031321.P8978137737875321999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031321.P8978137737875321999

/-! ## A031321.P1446248356145819843

`A020725(eq[8, A031312(n+1)])`
-/

namespace A031321.P1446248356145819843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031321.P1446248356145819843

/-! ## A031321.P7292109000424443113

`eq[8, A031312(A065033(2*n))]`
-/

namespace A031321.P7292109000424443113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031321.P7292109000424443113

/-! ## A031321.P12131285018125652838

`eq[8, A031312(A233583(n+1))]`
-/

namespace A031321.P12131285018125652838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031321.P12131285018125652838

/-!
# A031322: Position of n-th 9 in A031312.

The programs for A031322, there is no canonical definition to state claims against.
-/

/-! ## A031322.P6260228191957759748

`eq[9, A031312(n+1)]+1`
-/

namespace A031322.P6260228191957759748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A031322.P6260228191957759748

/-! ## A031322.P16989152756472871384

`eq[9, A031312(A028310(n))]`
-/

namespace A031322.P16989152756472871384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031322.P16989152756472871384

/-! ## A031322.P8357983097066816334

`A020725(lt[8, A031312(n+1)])`
-/

namespace A031322.P8357983097066816334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A031322.P8357983097066816334

/-! ## A031322.P11823858501586286976

`A153152(eq[9, A031312(n+1)])`
-/

namespace A031322.P11823858501586286976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031322.P11823858501586286976

/-! ## A031322.P1115457791843731860

`eq[9, A031312(A000007(n)+n)]`
-/

namespace A031322.P1115457791843731860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031322.P1115457791843731860

/-! ## A031322.P14711346903668040589

`eq[9, A031312(gcd(n, A008486(n)))]`
-/

namespace A031322.P14711346903668040589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (Int.gcd (n : ℤ) (A008486 n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031322.P14711346903668040589

/-! ## A031322.P10634133752918196805

`eq[9, A031312(A233583(n+1))]`
-/

namespace A031322.P10634133752918196805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031312 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031322.P10634133752918196805

/-!
# A031323: Least k such that base 10 representation of n begins at s(k), where s=A031312.

The programs for A031323, there is no canonical definition to state claims against.
-/

/-! ## A031323.P2050854330239624392

`A088226(A017366(n)-A141310(n))`
-/

namespace A031323.P2050854330239624392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088226 (A017366 n - A141310 n).toNat

end

end A031323.P2050854330239624392

/-!
# A031324: Decimal digits of successive Fibonacci numbers.

The programs for A031324, there is no canonical definition to state claims against.
-/

/-! ## A031324.P2936525060805340920

`dr(A118053(∑[A072811(2*n+1)]))`
-/

namespace A031324.P2936525060805340920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072811 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A118053 (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A031324.P2936525060805340920

/-!
# A031325: Position of n-th 0 in A031324.

The programs for A031325, there is no canonical definition to state claims against.
-/

/-! ## A031325.P11725214508988358555

`eq[0, A031324(n+1)]`
-/

namespace A031325.P11725214508988358555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031325.P11725214508988358555

/-! ## A031325.P17698413685333511336

`eq[A000007(n), A031324(n)]-1`
-/

namespace A031325.P17698413685333511336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A031325.P17698413685333511336

/-! ## A031325.P10441909673723522447

`eq[A000038(n), A031324(n)]-1`
-/

namespace A031325.P10441909673723522447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A031325.P10441909673723522447

/-! ## A031325.P7255856581472012760

`eq[A031324(n), A161435(n)]-1`
-/

namespace A031325.P7255856581472012760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A031325.P7255856581472012760

/-! ## A031325.P2927889292053697659

`A023443(eq[A000007(n), A031324(n)])`
-/

namespace A031325.P2927889292053697659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A031325.P2927889292053697659

/-! ## A031325.P15958362486413505456

`A233583(eq[A000007(n), A031324(n)])`
-/

namespace A031325.P15958362486413505456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A031325.P15958362486413505456

/-!
# A031326: Position of n-th 1 in A031324.

The programs for A031326, there is no canonical definition to state claims against.
-/

/-! ## A031326.P18416670606412359889

`eq[A031324(n+1), C(n, C(n, n²))]`
-/

namespace A031326.P18416670606412359889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.choose n (n ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A031326.P18416670606412359889

/-! ## A031326.P11310239183443548588

`eq[1, A031324(A199969(n+2))]`
-/

namespace A031326.P11310239183443548588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (A199969 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031326.P11310239183443548588

/-! ## A031326.P11978166131055787750

`eq[A031324(n+1), A054977(n)]`
-/

namespace A031326.P11978166131055787750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P11978166131055787750

/-! ## A031326.P10907052845017949868

`eq[1, A031324(A057427(n)+n)]`
-/

namespace A031326.P10907052845017949868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (A057427 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031326.P10907052845017949868

/-! ## A031326.P6880489362715957199

`eq[A031324(n+1), A158388(n)]`
-/

namespace A031326.P6880489362715957199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P6880489362715957199

/-! ## A031326.P3250421973647967934

`eq[abs(A062157(n)), A031324(n+1)]`
-/

namespace A031326.P3250421973647967934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A062157 n|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P3250421973647967934

/-! ## A031326.P12987879495163799819

`eq[log2(A040000(n)), A031324(n+1)]`
-/

namespace A031326.P12987879495163799819
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A040000 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A031326.P12987879495163799819

/-! ## A031326.P13321033375330311206

`eq[1, A031324(n+1)+A000007(n)]`
-/

namespace A031326.P13321033375330311206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1) + A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031326.P13321033375330311206

/-! ## A031326.P16577290960578150414

`eq[1, A031324(n+1)+A000038(n)]`
-/

namespace A031326.P16577290960578150414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1) + A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031326.P16577290960578150414

/-! ## A031326.P7785046801192720893

`eq[A019427(2*n), A031324(n+1)]`
-/

namespace A031326.P7785046801192720893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019427 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P7785046801192720893

/-! ## A031326.P1569064413526995518

`eq[A031324(n+1), A075851(C(2, n+2))]`
-/

namespace A031326.P1569064413526995518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075851 (Nat.choose 2 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P1569064413526995518

/-! ## A031326.P6829739203357320384

`eq[A031324(n+1), A075852(C(2, n+2))]`
-/

namespace A031326.P6829739203357320384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075852 (Nat.choose 2 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P6829739203357320384

/-! ## A031326.P12822197861629673627

`eq[A031324(n+1), A168185(A019427(n))]`
-/

namespace A031326.P12822197861629673627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168185 (A019427 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P12822197861629673627

/-! ## A031326.P9926848601713017051

`eq[A001222(A008578(n+1)), A031324(n+1)]`
-/

namespace A031326.P9926848601713017051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008578 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P9926848601713017051

/-! ## A031326.P17745468486315287980

`eq[A031324(n+1)+A028310(2*n), 2*n+1]`
-/

namespace A031326.P17745468486315287980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1) + A028310 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A031326.P17745468486315287980

/-! ## A031326.P14840499181561342798

`eq[A014963(4*n+2)², A031324(n+1)]`
-/

namespace A031326.P14840499181561342798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (4 * n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P14840499181561342798

/-! ## A031326.P2942025565453484017

`eq[A031324(n+1)+n, A233583(n+2)]`
-/

namespace A031326.P2942025565453484017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1) + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031326.P2942025565453484017

/-!
# A031327: Position of n-th 2 in A031324.

The programs for A031327, there is no canonical definition to state claims against.
-/

/-! ## A031327.P2554365311469207668

`eq[2, A031324(n+1)]`
-/

namespace A031327.P2554365311469207668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031327.P2554365311469207668

/-! ## A031327.P4778551638338561802

`eq[2, A031324(n)]-1`
-/

namespace A031327.P4778551638338561802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031327.P4778551638338561802

/-! ## A031327.P10399102216290816437

`A023443(eq[2, A031324(n)])`
-/

namespace A031327.P10399102216290816437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031327.P10399102216290816437

/-! ## A031327.P17233845514858154127

`A199969(eq[2, A031324(n)])`
-/

namespace A031327.P17233845514858154127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031327.P17233845514858154127

/-! ## A031327.P10585019727434762083

`A004275(eq[2, A031324(n)])/2`
-/

namespace A031327.P10585019727434762083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004275 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2

end

end A031327.P10585019727434762083

/-! ## A031327.P7467149453930112807

`A233583(eq[2, A031324(n)])`
-/

namespace A031327.P7467149453930112807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031327.P7467149453930112807

/-!
# A031328: Position of n-th 3 in A031324.

The programs for A031328, there is no canonical definition to state claims against.
-/

/-! ## A031328.P7005036088115346695

`eq[3, A031324(n+1)]`
-/

namespace A031328.P7005036088115346695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031328.P7005036088115346695

/-! ## A031328.P11166350163154597354

`eq[3, A031324(n)]-1`
-/

namespace A031328.P11166350163154597354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031328.P11166350163154597354

/-! ## A031328.P12092036698254652228

`A023443(eq[3, A031324(n)])`
-/

namespace A031328.P12092036698254652228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031328.P12092036698254652228

/-! ## A031328.P13247626693618626982

`A199969(eq[3, A031324(n)])`
-/

namespace A031328.P13247626693618626982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031328.P13247626693618626982

/-! ## A031328.P547905648921761131

`A233583(eq[3, A031324(n)])`
-/

namespace A031328.P547905648921761131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031328.P547905648921761131

/-!
# A031329: Position of n-th 4 in A031324.

The programs for A031329, there is no canonical definition to state claims against.
-/

/-! ## A031329.P5400560684234158183

`eq[4, A031324(n+1)]`
-/

namespace A031329.P5400560684234158183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031329.P5400560684234158183

/-! ## A031329.P13580262127931464535

`eq[4, A031324(n)]-1`
-/

namespace A031329.P13580262127931464535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031329.P13580262127931464535

/-! ## A031329.P10376263165970997600

`A199969(eq[4, A031324(n)])`
-/

namespace A031329.P10376263165970997600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031329.P10376263165970997600

/-! ## A031329.P11115272545102447106

`eq[2, A031324(A153152(n))/2]`
-/

namespace A031329.P11115272545102447106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031324 (A153152 n).toNat : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A031329.P11115272545102447106

/-! ## A031329.P9936326144450387192

`A023443(eq[4, A031324(n)])`
-/

namespace A031329.P9936326144450387192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031329.P9936326144450387192

/-! ## A031329.P8252908097697721639

`A233583(eq[4, A031324(n)])`
-/

namespace A031329.P8252908097697721639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031329.P8252908097697721639

/-!
# A031330: Position of n-th 5 in A031324.

The programs for A031330, there is no canonical definition to state claims against.
-/

/-! ## A031330.P4138412352159592272

`eq[5, A031324(n+1)]`
-/

namespace A031330.P4138412352159592272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031330.P4138412352159592272

/-! ## A031330.P589739640174120730

`eq[5, A031324(n)]-1`
-/

namespace A031330.P589739640174120730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031330.P589739640174120730

/-! ## A031330.P14913457612023640013

`A023443(eq[5, A031324(n)])`
-/

namespace A031330.P14913457612023640013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031330.P14913457612023640013

/-! ## A031330.P7541766585473834133

`A199969(eq[5, A031324(n)])`
-/

namespace A031330.P7541766585473834133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031330.P7541766585473834133

/-! ## A031330.P502466818855230293

`A004275(eq[5, A031324(n)])/2`
-/

namespace A031330.P502466818855230293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004275 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2

end

end A031330.P502466818855230293

/-!
# A031331: Position of n-th 6 in A031324.

The programs for A031331, there is no canonical definition to state claims against.
-/

/-! ## A031331.P2522172282676383879

`eq[6, A031324(n+1)]`
-/

namespace A031331.P2522172282676383879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031331.P2522172282676383879

/-! ## A031331.P3504913872132113017

`eq[6, A031324(n)]-1`
-/

namespace A031331.P3504913872132113017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031331.P3504913872132113017

/-! ## A031331.P9455498467073115649

`A023443(eq[6, A031324(n)])`
-/

namespace A031331.P9455498467073115649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031331.P9455498467073115649

/-! ## A031331.P2833074719869758189

`A138153(eq[6, A031324(n)])`
-/

namespace A031331.P2833074719869758189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138153 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031331.P2833074719869758189

/-! ## A031331.P11929148111272815706

`A004275(eq[6, A031324(n)])/2`
-/

namespace A031331.P11929148111272815706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004275 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2

end

end A031331.P11929148111272815706

/-! ## A031331.P5575390663149832362

`A233583(eq[6, A031324(n)])`
-/

namespace A031331.P5575390663149832362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031331.P5575390663149832362

/-!
# A031332: Position of n-th 7 in A031324.

The programs for A031332, there is no canonical definition to state claims against.
-/

/-! ## A031332.P15798048911055851380

`eq[7, A031324(n+1)]`
-/

namespace A031332.P15798048911055851380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031332.P15798048911055851380

/-! ## A031332.P8829203618759817511

`eq[7, A031324(n)]-1`
-/

namespace A031332.P8829203618759817511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031332.P8829203618759817511

/-! ## A031332.P13695926209014328387

`A023443(eq[7, A031324(n)])`
-/

namespace A031332.P13695926209014328387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031332.P13695926209014328387

/-! ## A031332.P7085610368045759280

`A199969(eq[7, A031324(n)])`
-/

namespace A031332.P7085610368045759280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031332.P7085610368045759280

/-! ## A031332.P13581438054334314356

`A233583(eq[7, A031324(n)])`
-/

namespace A031332.P13581438054334314356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031332.P13581438054334314356

/-!
# A031333: Position of n-th 8 in A031324.

The programs for A031333, there is no canonical definition to state claims against.
-/

/-! ## A031333.P1200916263718885905

`eq[8, A031324(n+1)]`
-/

namespace A031333.P1200916263718885905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031333.P1200916263718885905

/-! ## A031333.P16200056305215534849

`eq[8, A031324(n)]-1`
-/

namespace A031333.P16200056305215534849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031333.P16200056305215534849

/-! ## A031333.P779160741914501465

`A023443(eq[8, A031324(n)])`
-/

namespace A031333.P779160741914501465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031333.P779160741914501465

/-! ## A031333.P17335027605946725766

`A199969(eq[8, A031324(n)])`
-/

namespace A031333.P17335027605946725766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031333.P17335027605946725766

/-! ## A031333.P1250385478789221574

`A233583(eq[8, A031324(n)])`
-/

namespace A031333.P1250385478789221574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031333.P1250385478789221574

/-!
# A031334: Position of n-th 9 in A031324.

The programs for A031334, there is no canonical definition to state claims against.
-/

/-! ## A031334.P9291093905896931236

`eq[9, A031324(n+1)]`
-/

namespace A031334.P9291093905896931236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031334.P9291093905896931236

/-! ## A031334.P4463538751489382755

`eq[9, A031324(n)]-1`
-/

namespace A031334.P4463538751489382755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A031334.P4463538751489382755

/-! ## A031334.P10623513418987725149

`A023443(eq[9, A031324(n)])`
-/

namespace A031334.P10623513418987725149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031334.P10623513418987725149

/-! ## A031334.P13830188476012883934

`A199969(eq[9, A031324(n)])`
-/

namespace A031334.P13830188476012883934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031334.P13830188476012883934

/-! ## A031334.P13047241339968166216

`A233583(eq[9, A031324(n)])`
-/

namespace A031334.P13047241339968166216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031324 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031334.P13047241339968166216

/-!
# A031336: a(n) = prime(3*n).

The programs for A031336, the canonical program `A031336.P4665773882426171462` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031336 has offset 1).

The definition of A031336 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(3*(n+1))` (program `A031336.P4665773882426171462`, by `A031336.P4665773882426171462.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031336.P4665773882426171462

`A000040(3*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031336

/-- `A000040(3*(n+1))` -/
def P4665773882426171462.Spec : Prop :=
  ∀ n, P4665773882426171462.a n = A031336 (n + 1)

theorem P4665773882426171462.correct : P4665773882426171462.Spec := by
  intro n
  simp only [A031336, Nat.add_sub_cancel]

end A031336

/-! ## A031336.P7910892448955216147

`A275988(n+1)+A000040(n+1)`
-/

namespace A031336.P7910892448955216147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275988 (n + 1) + A000040 (n + 1)

end

end A031336.P7910892448955216147

namespace A031336

/-- `A275988(n+1)+A000040(n+1)` -/
def P7910892448955216147.Spec : Prop :=
  ∀ n, P7910892448955216147.a n = A031336 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7910892448955216147.correct : P7910892448955216147.Spec := by
  sequence_tactic Tactics.unfold_references [A031336] [A031336.P7910892448955216147.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A275988, A275988.P10341730878342561824.a] {features := []}

end A031336

/-! ## A031336.P8178478829883170736

`A255174(n+1)+A031215(n+1)`
-/

namespace A031336.P8178478829883170736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255174 (n + 1) + A031215 (n + 1)

end

end A031336.P8178478829883170736

namespace A031336

/-- `A255174(n+1)+A031215(n+1)` -/
def P8178478829883170736.Spec : Prop :=
  ∀ n, P8178478829883170736.a n = A031336 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8178478829883170736.correct : P8178478829883170736.Spec := by
  sequence_tactic Tactics.unfold_references [A031336] [A031336.P8178478829883170736.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A255174, A255174.P18399948904925372527.a] {features := []}

end A031336

/-! ## A031336.P5378340188384793556

`∪[A031339(n+1), A031387(n+1)]`
-/

namespace A031336.P5378340188384793556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031336.P5378340188384793556

namespace A031336

/-- `∪[A031339(n+1), A031387(n+1)]` -/
def P5378340188384793556.Spec : Prop :=
  ∀ n, (P5378340188384793556.a n : ℤ) = A031336 (n + 1)

end A031336

/-! ## A031336.P12876482264773699948

`A275988(n+1)+∑[A054541(n+1)]`
-/

namespace A031336.P12876482264773699948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275988 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A031336.P12876482264773699948

namespace A031336

/-- `A275988(n+1)+∑[A054541(n+1)]` -/
def P12876482264773699948.Spec : Prop :=
  ∀ n, P12876482264773699948.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P9783347489936180035

`A007504(3*(n+1))-A007504(3*n+2)`
-/

namespace A031336.P9783347489936180035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (3 * (n + 1)) - A007504 (3 * n + 2)

end

end A031336.P9783347489936180035

namespace A031336

/-- `A007504(3*(n+1))-A007504(3*n+2)` -/
def P9783347489936180035.Spec : Prop :=
  ∀ n, P9783347489936180035.a n = A031336 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9783347489936180035.correct : P9783347489936180035.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A031336] [A031336.P9783347489936180035.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007504, A007504.P14310834286015847203.a, A014284, A014284.P18183547548072881472.a]

end A031336

/-! ## A031336.P7019259968124905372

`A055670(3*(n+1))-1`
-/

namespace A031336.P7019259968124905372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (3 * (n + 1)) - 1

end

end A031336.P7019259968124905372

namespace A031336

/-- `A055670(3*(n+1))-1` -/
def P7019259968124905372.Spec : Prop :=
  ∀ n, P7019259968124905372.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P9356925525958720186

`A001748(3*(n+1))/3`
-/

namespace A031336.P9356925525958720186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (3 * (n + 1)) : ℚ) / 3

end

end A031336.P9356925525958720186

namespace A031336

/-- `A001748(3*(n+1))/3` -/
def P9356925525958720186.Spec : Prop :=
  ∀ n, P9356925525958720186.a n = (A031336 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9356925525958720186.correct : P9356925525958720186.Spec := by
  sequence_tactic Tactics.unfold_references [A031336] [A031336.P9356925525958720186.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031336

/-! ## A031336.P6717717729445428071

`A001749(3*(n+1))/4`
-/

namespace A031336.P6717717729445428071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (3 * (n + 1)) : ℚ) / 4

end

end A031336.P6717717729445428071

namespace A031336

/-- `A001749(3*(n+1))/4` -/
def P6717717729445428071.Spec : Prop :=
  ∀ n, P6717717729445428071.a n = (A031336 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6717717729445428071.correct : P6717717729445428071.Spec := by
  sequence_tactic Tactics.unfold_references [A031336] [A031336.P6717717729445428071.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a] {features := []}

end A031336

/-! ## A031336.P13467797994473103912

`A156037(3*(n+1))+1`
-/

namespace A031336.P13467797994473103912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (3 * (n + 1)) + 1

end

end A031336.P13467797994473103912

namespace A031336

/-- `A156037(3*(n+1))+1` -/
def P13467797994473103912.Spec : Prop :=
  ∀ n, P13467797994473103912.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P1001291121793141677

`A215848(1+3*n)`
-/

namespace A031336.P1001291121793141677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 3 * n)

end

end A031336.P1001291121793141677

namespace A031336

/-- `A215848(1+3*n)` -/
def P1001291121793141677.Spec : Prop :=
  ∀ n, P1001291121793141677.a n = A031336 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1001291121793141677.correct : P1001291121793141677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031336] [A031336.P1001291121793141677.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031336

/-! ## A031336.P5118862663455733156

`A108719(A008486(n))`
-/

namespace A031336.P5118862663455733156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008486 n).toNat

end

end A031336.P5118862663455733156

namespace A031336

/-- `A108719(A008486(n))` -/
def P5118862663455733156.Spec : Prop :=
  ∀ n, P5118862663455733156.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P17193813137971948750

`Δ[A073736(3*n)]`
-/

namespace A031336.P17193813137971948750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073736 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A031336.P17193813137971948750

namespace A031336

/-- `Δ[A073736(3*n)]` -/
def P17193813137971948750.Spec : Prop :=
  ∀ n, P17193813137971948750.a n = A031336 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17193813137971948750.correct : P17193813137971948750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031336] [A031336.P17193813137971948750.f1, A031336.P17193813137971948750.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A073736, A073736.P9525934929482745287.a]

end A031336

/-! ## A031336.P13281066715346725764

`A006005(3*(1+n))`
-/

namespace A031336.P13281066715346725764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (3 * (1 + n))

end

end A031336.P13281066715346725764

namespace A031336

/-- `A006005(3*(1+n))` -/
def P13281066715346725764.Spec : Prop :=
  ∀ n, P13281066715346725764.a n = A031336 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13281066715346725764.correct : P13281066715346725764.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031336] [A031336.P13281066715346725764.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031336

/-! ## A031336.P687131225457800745

`A171577(3*(n+1))`
-/

namespace A031336.P687131225457800745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (3 * (n + 1))

end

end A031336.P687131225457800745

namespace A031336

/-- `A171577(3*(n+1))` -/
def P687131225457800745.Spec : Prop :=
  ∀ n, P687131225457800745.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P2850704337250250914

`A045344(3*n+2)`
-/

namespace A031336.P2850704337250250914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (3 * n + 2)

end

end A031336.P2850704337250250914

namespace A031336

/-- `A045344(3*n+2)` -/
def P2850704337250250914.Spec : Prop :=
  ∀ n, P2850704337250250914.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P4684109491367963007

`A065091(3*n+2)`
-/

namespace A031336.P4684109491367963007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 * n + 2)

end

end A031336.P4684109491367963007

namespace A031336

/-- `A065091(3*n+2)` -/
def P4684109491367963007.Spec : Prop :=
  ∀ n, P4684109491367963007.a n = A031336 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4684109491367963007.correct : P4684109491367963007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031336] [A031336.P4684109491367963007.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031336

/-! ## A031336.P4082642697669114890

`A140475(3*n+2)`
-/

namespace A031336.P4082642697669114890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (3 * n + 2)

end

end A031336.P4082642697669114890

namespace A031336

/-- `A140475(3*n+2)` -/
def P4082642697669114890.Spec : Prop :=
  ∀ n, P4082642697669114890.a n = A031336 (n + 1)

end A031336

/-! ## A031336.P1137434576266070746

`sqrt(A001248(3*(n+1)))`
-/

namespace A031336.P1137434576266070746
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (3 * (n + 1)) : ℝ)

end

end A031336.P1137434576266070746

namespace A031336

/-- `sqrt(A001248(3*(n+1)))` -/
def P1137434576266070746.Spec : Prop :=
  ∀ n, P1137434576266070746.a n = (A031336 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1137434576266070746.correct : P1137434576266070746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031336] [A031336.P1137434576266070746.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A031336

/-! ## A031336.P3557703815391563865

`A006093(3*(n+1))+1`
-/

namespace A031336.P3557703815391563865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (3 * (n + 1)) + 1

end

end A031336.P3557703815391563865

namespace A031336

/-- `A006093(3*(n+1))+1` -/
def P3557703815391563865.Spec : Prop :=
  ∀ n, P3557703815391563865.a n = A031336 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3557703815391563865.correct : P3557703815391563865.Spec := by
  sequence_tactic Tactics.unfold_references [A031336] [A031336.P3557703815391563865.a, A031336.P4665773882426171462.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A031336

/-!
# A031337: a(n) = prime(4*n).

The programs for A031337, the canonical program `A031337.P9914527934000565798` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031337 has offset 1).

The definition of A031337 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(4*(n+1))` (program `A031337.P9914527934000565798`, by `A031337.P9914527934000565798.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031337.P9914527934000565798

`A000040(4*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031337

/-- `A000040(4*(n+1))` -/
def P9914527934000565798.Spec : Prop :=
  ∀ n, P9914527934000565798.a n = A031337 (n + 1)

theorem P9914527934000565798.correct : P9914527934000565798.Spec := by
  intro n
  simp only [A031337, Nat.add_sub_cancel]

end A031337

/-! ## A031337.P16730522706018881580

`∪[A031341(n+1), A031395(n+1)]`
-/

namespace A031337.P16730522706018881580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031337.P16730522706018881580

namespace A031337

/-- `∪[A031341(n+1), A031395(n+1)]` -/
def P16730522706018881580.Spec : Prop :=
  ∀ n, (P16730522706018881580.a n : ℤ) = A031337 (n + 1)

end A031337

/-! ## A031337.P71462322612236772

`A060191(Δ[n²])`
-/

namespace A031337.P71462322612236772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031337.P71462322612236772

namespace A031337

/-- `A060191(Δ[n²])` -/
def P71462322612236772.Spec : Prop :=
  ∀ n, P71462322612236772.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P4646631212851533719

`A031215(2*(1+n))`
-/

namespace A031337.P4646631212851533719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (2 * (1 + n))

end

end A031337.P4646631212851533719

namespace A031337

/-- `A031215(2*(1+n))` -/
def P4646631212851533719.Spec : Prop :=
  ∀ n, P4646631212851533719.a n = A031337 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4646631212851533719.correct : P4646631212851533719.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031337] [A031337.P4646631212851533719.a, A031337.P9914527934000565798.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031337

/-! ## A031337.P16494034922202914700

`record[A031215(A133265(n))]`
-/

namespace A031337.P16494034922202914700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031337.P16494034922202914700

namespace A031337

/-- `record[A031215(A133265(n))]` -/
def P16494034922202914700.Spec : Prop :=
  ∀ n, P16494034922202914700.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P903346337574050693

`∩[A031215(n+1), A060191(n)]`
-/

namespace A031337.P903346337574050693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031337.P903346337574050693

namespace A031337

/-- `∩[A031215(n+1), A060191(n)]` -/
def P903346337574050693.Spec : Prop :=
  ∀ n, (P903346337574050693.a n : ℤ) = A031337 (n + 1)

end A031337

/-! ## A031337.P12175772038173466115

`∩[A060191(n), A066207(n+1)]`
-/

namespace A031337.P12175772038173466115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031337.P12175772038173466115

namespace A031337

/-- `∩[A060191(n), A066207(n+1)]` -/
def P12175772038173466115.Spec : Prop :=
  ∀ n, (P12175772038173466115.a n : ℤ) = A031337 (n + 1)

end A031337

/-! ## A031337.P4237283744997642751

`A045344(record[xor(3, n)])`
-/

namespace A031337.P4237283744997642751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031337.P4237283744997642751

namespace A031337

/-- `A045344(record[xor(3, n)])` -/
def P4237283744997642751.Spec : Prop :=
  ∀ n, P4237283744997642751.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P9959687727302554503

`A065091(record[xor(3, n)])`
-/

namespace A031337.P9959687727302554503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031337.P9959687727302554503

namespace A031337

/-- `A065091(record[xor(3, n)])` -/
def P9959687727302554503.Spec : Prop :=
  ∀ n, P9959687727302554503.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P16248201612467917111

`A006005(4*(1+n))`
-/

namespace A031337.P16248201612467917111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (4 * (1 + n))

end

end A031337.P16248201612467917111

namespace A031337

/-- `A006005(4*(1+n))` -/
def P16248201612467917111.Spec : Prop :=
  ∀ n, P16248201612467917111.a n = A031337 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16248201612467917111.correct : P16248201612467917111.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031337] [A031337.P16248201612467917111.a, A031337.P9914527934000565798.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031337

/-! ## A031337.P16283169732778667954

`A014193(4*(n+1))`
-/

namespace A031337.P16283169732778667954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014193 (4 * (n + 1))

end

end A031337.P16283169732778667954

namespace A031337

/-- `A014193(4*(n+1))` -/
def P16283169732778667954.Spec : Prop :=
  ∀ n, P16283169732778667954.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P15180657549727445833

`A062720(4*(n+1))`
-/

namespace A031337.P15180657549727445833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (4 * (n + 1))

end

end A031337.P15180657549727445833

namespace A031337

/-- `A062720(4*(n+1))` -/
def P15180657549727445833.Spec : Prop :=
  ∀ n, P15180657549727445833.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P10473821861558229874

`A068519(4*(n+1))`
-/

namespace A031337.P10473821861558229874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (4 * (n + 1))

end

end A031337.P10473821861558229874

namespace A031337

/-- `A068519(4*(n+1))` -/
def P10473821861558229874.Spec : Prop :=
  ∀ n, P10473821861558229874.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P11374722282845299094

`A161847(4*(n+1))`
-/

namespace A031337.P11374722282845299094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (4 * (n + 1))

end

end A031337.P11374722282845299094

namespace A031337

/-- `A161847(4*(n+1))` -/
def P11374722282845299094.Spec : Prop :=
  ∀ n, P11374722282845299094.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P18348876097680328757

`A167480(4*(n+1))`
-/

namespace A031337.P18348876097680328757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167480 (4 * (n + 1))

end

end A031337.P18348876097680328757

namespace A031337

/-- `A167480(4*(n+1))` -/
def P18348876097680328757.Spec : Prop :=
  ∀ n, P18348876097680328757.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P14849424389274914269

`A171577(4*(n+1))`
-/

namespace A031337.P14849424389274914269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (4 * (n + 1))

end

end A031337.P14849424389274914269

namespace A031337

/-- `A171577(4*(n+1))` -/
def P14849424389274914269.Spec : Prop :=
  ∀ n, P14849424389274914269.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P15807378425305526927

`A259175(4*(n+1))`
-/

namespace A031337.P15807378425305526927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259175 (4 * (n + 1))

end

end A031337.P15807378425305526927

namespace A031337

/-- `A259175(4*(n+1))` -/
def P15807378425305526927.Spec : Prop :=
  ∀ n, P15807378425305526927.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P2853001751364781066

`A273960(4*(n+1))`
-/

namespace A031337.P2853001751364781066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (4 * (n + 1))

end

end A031337.P2853001751364781066

namespace A031337

/-- `A273960(4*(n+1))` -/
def P2853001751364781066.Spec : Prop :=
  ∀ n, P2853001751364781066.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P7015787605947800501

`A346180(4*(n+1))`
-/

namespace A031337.P7015787605947800501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346180 (4 * (n + 1))

end

end A031337.P7015787605947800501

namespace A031337

/-- `A346180(4*(n+1))` -/
def P7015787605947800501.Spec : Prop :=
  ∀ n, P7015787605947800501.a n = A031337 (n + 1)

end A031337

/-! ## A031337.P520327901778322038

`A350171(4*(n+1))`
-/

namespace A031337.P520327901778322038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (4 * (n + 1))

end

end A031337.P520327901778322038

namespace A031337

/-- `A350171(4*(n+1))` -/
def P520327901778322038.Spec : Prop :=
  ∀ n, P520327901778322038.a n = A031337 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P520327901778322038.correct : P520327901778322038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031337] [A031337.P520327901778322038.a, A031337.P9914527934000565798.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A350171, A350171.P13869261041356617048.a]

end A031337

/-!
# A031338: a(n) = prime(5*n).

The programs for A031338, the canonical program `A031338.P10894287961732410553` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031338 has offset 1).

The definition of A031338 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(5*(n+1))` (program `A031338.P10894287961732410553`, by `A031338.P10894287961732410553.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031338.P10894287961732410553

`A000040(5*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031338

/-- `A000040(5*(n+1))` -/
def P10894287961732410553.Spec : Prop :=
  ∀ n, P10894287961732410553.a n = A031338 (n + 1)

theorem P10894287961732410553.correct : P10894287961732410553.Spec := by
  intro n
  simp only [A031338, Nat.add_sub_cancel]

end A031338

/-! ## A031338.P16082668467273438020

`∪[A031343(n+1), A031910(n+1)]`
-/

namespace A031338.P16082668467273438020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031343 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031910 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031338.P16082668467273438020

namespace A031338

/-- `∪[A031343(n+1), A031910(n+1)]` -/
def P16082668467273438020.Spec : Prop :=
  ∀ n, (P16082668467273438020.a n : ℤ) = A031338 (n + 1)

end A031338

/-! ## A031338.P8032189256776752386

`A006005(5*(1+n))`
-/

namespace A031338.P8032189256776752386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (5 * (1 + n))

end

end A031338.P8032189256776752386

namespace A031338

/-- `A006005(5*(1+n))` -/
def P8032189256776752386.Spec : Prop :=
  ∀ n, P8032189256776752386.a n = A031338 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8032189256776752386.correct : P8032189256776752386.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031338] [A031338.P8032189256776752386.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031338

/-! ## A031338.P13689858749740578555

`A161847(5*(n+1))`
-/

namespace A031338.P13689858749740578555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (5 * (n + 1))

end

end A031338.P13689858749740578555

namespace A031338

/-- `A161847(5*(n+1))` -/
def P13689858749740578555.Spec : Prop :=
  ∀ n, P13689858749740578555.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P11687967002991361697

`A171577(5*(n+1))`
-/

namespace A031338.P11687967002991361697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (5 * (n + 1))

end

end A031338.P11687967002991361697

namespace A031338

/-- `A171577(5*(n+1))` -/
def P11687967002991361697.Spec : Prop :=
  ∀ n, P11687967002991361697.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P1366401188569051137

`A318871(5*(n+1))`
-/

namespace A031338.P1366401188569051137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (5 * (n + 1))

end

end A031338.P1366401188569051137

namespace A031338

/-- `A318871(5*(n+1))` -/
def P1366401188569051137.Spec : Prop :=
  ∀ n, P1366401188569051137.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P1473005857199140186

`A330225(5*(n+1))`
-/

namespace A031338.P1473005857199140186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (5 * (n + 1))

end

end A031338.P1473005857199140186

namespace A031338

/-- `A330225(5*(n+1))` -/
def P1473005857199140186.Spec : Prop :=
  ∀ n, P1473005857199140186.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P9283104965314389486

`A383578(5*(n+1))`
-/

namespace A031338.P9283104965314389486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383578 (5 * (n + 1))

end

end A031338.P9283104965314389486

namespace A031338

/-- `A383578(5*(n+1))` -/
def P9283104965314389486.Spec : Prop :=
  ∀ n, P9283104965314389486.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P652711459161222868

`A004139(5*n+3)`
-/

namespace A031338.P652711459161222868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (5 * n + 3)

end

end A031338.P652711459161222868

namespace A031338

/-- `A004139(5*n+3)` -/
def P652711459161222868.Spec : Prop :=
  ∀ n, P652711459161222868.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P7431731199442111194

`A045319(5*n+4)`
-/

namespace A031338.P7431731199442111194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (5 * n + 4)

end

end A031338.P7431731199442111194

namespace A031338

/-- `A045319(5*n+4)` -/
def P7431731199442111194.Spec : Prop :=
  ∀ n, P7431731199442111194.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P6025996380697846738

`A065091(5*n+4)`
-/

namespace A031338.P6025996380697846738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (5 * n + 4)

end

end A031338.P6025996380697846738

namespace A031338

/-- `A065091(5*n+4)` -/
def P6025996380697846738.Spec : Prop :=
  ∀ n, P6025996380697846738.a n = A031338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6025996380697846738.correct : P6025996380697846738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031338] [A031338.P6025996380697846738.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031338

/-! ## A031338.P2040563678589144110

`sqrt(A001248(5*(n+1)))`
-/

namespace A031338.P2040563678589144110
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (5 * (n + 1)) : ℝ)

end

end A031338.P2040563678589144110

namespace A031338

/-- `sqrt(A001248(5*(n+1)))` -/
def P2040563678589144110.Spec : Prop :=
  ∀ n, P2040563678589144110.a n = (A031338 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2040563678589144110.correct : P2040563678589144110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031338] [A031338.P2040563678589144110.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A031338

/-! ## A031338.P3835802685803562051

`record[A000040(gcd(5, n)+n)]`
-/

namespace A031338.P3835802685803562051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.gcd 5 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031338.P3835802685803562051

namespace A031338

/-- `record[A000040(gcd(5, n)+n)]` -/
def P3835802685803562051.Spec : Prop :=
  ∀ n, P3835802685803562051.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P14792201282100295519

`A006093(5*(n+1))+1`
-/

namespace A031338.P14792201282100295519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (5 * (n + 1)) + 1

end

end A031338.P14792201282100295519

namespace A031338

/-- `A006093(5*(n+1))+1` -/
def P14792201282100295519.Spec : Prop :=
  ∀ n, P14792201282100295519.a n = A031338 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14792201282100295519.correct : P14792201282100295519.Spec := by
  sequence_tactic Tactics.unfold_references [A031338] [A031338.P14792201282100295519.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A031338

/-! ## A031338.P9533432136719860835

`A215848(4*n+n+3)`
-/

namespace A031338.P9533432136719860835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (4 * n + (n + 3))

end

end A031338.P9533432136719860835

namespace A031338

/-- `A215848(4*n+n+3)` -/
def P9533432136719860835.Spec : Prop :=
  ∀ n, P9533432136719860835.a n = A031338 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9533432136719860835.correct : P9533432136719860835.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031338] [A031338.P9533432136719860835.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031338

/-! ## A031338.P8246221074494371321

`A040976(2*n+3*n+5)+2`
-/

namespace A031338.P8246221074494371321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (2 * n + (3 * n + 5)) + 2

end

end A031338.P8246221074494371321

namespace A031338

/-- `A040976(2*n+3*n+5)+2` -/
def P8246221074494371321.Spec : Prop :=
  ∀ n, P8246221074494371321.a n = A031338 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8246221074494371321.correct : P8246221074494371321.Spec := by
  sequence_tactic Tactics.unfold_references [A031338] [A031338.P8246221074494371321.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031338

/-! ## A031338.P3072009018198304852

`A090417(A016873(n))`
-/

namespace A031338.P3072009018198304852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A016873 n).toNat

end

end A031338.P3072009018198304852

namespace A031338

/-- `A090417(A016873(n))` -/
def P3072009018198304852.Spec : Prop :=
  ∀ n, P3072009018198304852.a n = A031338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3072009018198304852.correct : P3072009018198304852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031338] [A031338.P3072009018198304852.a, A031338.P10894287961732410553.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016873, A016873.P366335242068170250.a, A090417, A090417.P16595927855475938041.a]

end A031338

/-! ## A031338.P9817028309538604786

`record[A000040(A266084(n))]`
-/

namespace A031338.P9817028309538604786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A266084 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031338.P9817028309538604786

namespace A031338

/-- `record[A000040(A266084(n))]` -/
def P9817028309538604786.Spec : Prop :=
  ∀ n, P9817028309538604786.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P7234517772816071727

`record[A000040(A116547(n+2))]`
-/

namespace A031338.P7234517772816071727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A116547 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031338.P7234517772816071727

namespace A031338

/-- `record[A000040(A116547(n+2))]` -/
def P7234517772816071727.Spec : Prop :=
  ∀ n, P7234517772816071727.a n = A031338 (n + 1)

end A031338

/-! ## A031338.P13427556630725237194

`record[A000040(A195140(n+2))]`
-/

namespace A031338.P13427556630725237194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A195140 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031338.P13427556630725237194

namespace A031338

/-- `record[A000040(A195140(n+2))]` -/
def P13427556630725237194.Spec : Prop :=
  ∀ n, P13427556630725237194.a n = A031338 (n + 1)

end A031338

/-!
# A031339: a(n) = prime(6*n).

The programs for A031339, the canonical program `A031339.P4660573578538509941` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031339 has offset 1).

The definition of A031339 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*(n+1))` (program `A031339.P4660573578538509941`, by `A031339.P4660573578538509941.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031339.P4660573578538509941

`A000040(6*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031339

/-- `A000040(6*(n+1))` -/
def P4660573578538509941.Spec : Prop :=
  ∀ n, P4660573578538509941.a n = A031339 (n + 1)

theorem P4660573578538509941.correct : P4660573578538509941.Spec := by
  intro n
  simp only [A031339, Nat.add_sub_cancel]

end A031339

/-! ## A031339.P7267128977214145174

`A031336((1+n)*2)`
-/

namespace A031339.P7267128977214145174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 ((1 + n) * 2)

end

end A031339.P7267128977214145174

namespace A031339

/-- `A031336((1+n)*2)` -/
def P7267128977214145174.Spec : Prop :=
  ∀ n, P7267128977214145174.a n = A031339 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7267128977214145174.correct : P7267128977214145174.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031339] [A031339.P7267128977214145174.a, A031339.P4660573578538509941.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A031339

/-! ## A031339.P8218921057029109981

`A031215(3*(1+n))`
-/

namespace A031339.P8218921057029109981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (3 * (1 + n))

end

end A031339.P8218921057029109981

namespace A031339

/-- `A031215(3*(1+n))` -/
def P8218921057029109981.Spec : Prop :=
  ∀ n, P8218921057029109981.a n = A031339 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8218921057029109981.correct : P8218921057029109981.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031339] [A031339.P8218921057029109981.a, A031339.P4660573578538509941.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031339

/-! ## A031339.P2070506453375397427

`A332806(A080148(2*n+n+3))`
-/

namespace A031339.P2070506453375397427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A080148 (2 * n + (n + 3))).toNat

end

end A031339.P2070506453375397427

namespace A031339

/-- `A332806(A080148(2*n+n+3))` -/
def P2070506453375397427.Spec : Prop :=
  ∀ n, P2070506453375397427.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P6954936620498259912

`∩[A031215(n+1), A031336(n+1)]`
-/

namespace A031339.P6954936620498259912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031339.P6954936620498259912

namespace A031339

/-- `∩[A031215(n+1), A031336(n+1)]` -/
def P6954936620498259912.Spec : Prop :=
  ∀ n, (P6954936620498259912.a n : ℤ) = A031339 (n + 1)

end A031339

/-! ## A031339.P2222540749664280018

`∩[A031336(n+1), A066207(n+1)]`
-/

namespace A031339.P2222540749664280018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031339.P2222540749664280018

namespace A031339

/-- `∩[A031336(n+1), A066207(n+1)]` -/
def P2222540749664280018.Spec : Prop :=
  ∀ n, (P2222540749664280018.a n : ℤ) = A031339 (n + 1)

end A031339

/-! ## A031339.P5974585945390604859

`A156037(A016969(n)+1)+1`
-/

namespace A031339.P5974585945390604859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A016969 n + 1).toNat + 1

end

end A031339.P5974585945390604859

namespace A031339

/-- `A156037(A016969(n)+1)+1` -/
def P5974585945390604859.Spec : Prop :=
  ∀ n, P5974585945390604859.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P13291327044369889435

`A090417(6*n+3)`
-/

namespace A031339.P13291327044369889435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (6 * n + 3)

end

end A031339.P13291327044369889435

namespace A031339

/-- `A090417(6*n+3)` -/
def P13291327044369889435.Spec : Prop :=
  ∀ n, P13291327044369889435.a n = A031339 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13291327044369889435.correct : P13291327044369889435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031339] [A031339.P13291327044369889435.a, A031339.P4660573578538509941.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A090417, A090417.P16595927855475938041.a]

end A031339

/-! ## A031339.P393027912455560060

`A108719(6*n+3)`
-/

namespace A031339.P393027912455560060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (6 * n + 3)

end

end A031339.P393027912455560060

namespace A031339

/-- `A108719(6*n+3)` -/
def P393027912455560060.Spec : Prop :=
  ∀ n, P393027912455560060.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P17219588169034489856

`A140461(6*n+3)`
-/

namespace A031339.P17219588169034489856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (6 * n + 3)

end

end A031339.P17219588169034489856

namespace A031339

/-- `A140461(6*n+3)` -/
def P17219588169034489856.Spec : Prop :=
  ∀ n, P17219588169034489856.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P17551353228813074565

`A004139(6*n+4)`
-/

namespace A031339.P17551353228813074565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (6 * n + 4)

end

end A031339.P17551353228813074565

namespace A031339

/-- `A004139(6*n+4)` -/
def P17551353228813074565.Spec : Prop :=
  ∀ n, P17551353228813074565.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P421625819568650536

`A215848(6*n+4)`
-/

namespace A031339.P421625819568650536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (6 * n + 4)

end

end A031339.P421625819568650536

namespace A031339

/-- `A215848(6*n+4)` -/
def P421625819568650536.Spec : Prop :=
  ∀ n, P421625819568650536.a n = A031339 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P421625819568650536.correct : P421625819568650536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031339] [A031339.P421625819568650536.a, A031339.P4660573578538509941.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031339

/-! ## A031339.P3485653293189967202

`A071621(A008458(n))`
-/

namespace A031339.P3485653293189967202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A008458 n).toNat

end

end A031339.P3485653293189967202

namespace A031339

/-- `A071621(A008458(n))` -/
def P3485653293189967202.Spec : Prop :=
  ∀ n, P3485653293189967202.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P8962205927872509064

`A006005(6*(1+n))`
-/

namespace A031339.P8962205927872509064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (6 * (1 + n))

end

end A031339.P8962205927872509064

namespace A031339

/-- `A006005(6*(1+n))` -/
def P8962205927872509064.Spec : Prop :=
  ∀ n, P8962205927872509064.a n = A031339 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8962205927872509064.correct : P8962205927872509064.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031339] [A031339.P8962205927872509064.a, A031339.P4660573578538509941.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031339

/-! ## A031339.P4014618484960399681

`A062720(6*(n+1))`
-/

namespace A031339.P4014618484960399681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (6 * (n + 1))

end

end A031339.P4014618484960399681

namespace A031339

/-- `A062720(6*(n+1))` -/
def P4014618484960399681.Spec : Prop :=
  ∀ n, P4014618484960399681.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P15833458368423115646

`A068519(6*(n+1))`
-/

namespace A031339.P15833458368423115646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (6 * (n + 1))

end

end A031339.P15833458368423115646

namespace A031339

/-- `A068519(6*(n+1))` -/
def P15833458368423115646.Spec : Prop :=
  ∀ n, P15833458368423115646.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P5177802499742984885

`A161847(6*(n+1))`
-/

namespace A031339.P5177802499742984885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (6 * (n + 1))

end

end A031339.P5177802499742984885

namespace A031339

/-- `A161847(6*(n+1))` -/
def P5177802499742984885.Spec : Prop :=
  ∀ n, P5177802499742984885.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P7168846872806596942

`A167480(6*(n+1))`
-/

namespace A031339.P7168846872806596942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167480 (6 * (n + 1))

end

end A031339.P7168846872806596942

namespace A031339

/-- `A167480(6*(n+1))` -/
def P7168846872806596942.Spec : Prop :=
  ∀ n, P7168846872806596942.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P10367117057649554036

`A171577(6*(n+1))`
-/

namespace A031339.P10367117057649554036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (6 * (n + 1))

end

end A031339.P10367117057649554036

namespace A031339

/-- `A171577(6*(n+1))` -/
def P10367117057649554036.Spec : Prop :=
  ∀ n, P10367117057649554036.a n = A031339 (n + 1)

end A031339

/-! ## A031339.P9664960074335693039

`A259175(6*(n+1))`
-/

namespace A031339.P9664960074335693039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259175 (6 * (n + 1))

end

end A031339.P9664960074335693039

namespace A031339

/-- `A259175(6*(n+1))` -/
def P9664960074335693039.Spec : Prop :=
  ∀ n, P9664960074335693039.a n = A031339 (n + 1)

end A031339

/-!
# A031340: a(n) = prime(7*n).

The programs for A031340, the canonical program `A031340.P5032686630011137364` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031340 has offset 1).

The definition of A031340 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1))` (program `A031340.P5032686630011137364`, by `A031340.P5032686630011137364.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031340.P5032686630011137364

`A000040(7*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031340

/-- `A000040(7*(n+1))` -/
def P5032686630011137364.Spec : Prop :=
  ∀ n, P5032686630011137364.a n = A031340 (n + 1)

theorem P5032686630011137364.correct : P5032686630011137364.Spec := by
  intro n
  simp only [A031340, Nat.add_sub_cancel]

end A031340

/-! ## A031340.P3091218829468855576

`A157996(7*n+2)`
-/

namespace A031340.P3091218829468855576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (7 * n + 2)

end

end A031340.P3091218829468855576

namespace A031340

/-- `A157996(7*n+2)` -/
def P3091218829468855576.Spec : Prop :=
  ∀ n, P3091218829468855576.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P15750269075020229320

`A090417(A017029(n))`
-/

namespace A031340.P15750269075020229320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017029 n).toNat

end

end A031340.P15750269075020229320

namespace A031340

/-- `A090417(A017029(n))` -/
def P15750269075020229320.Spec : Prop :=
  ∀ n, P15750269075020229320.a n = A031340 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15750269075020229320.correct : P15750269075020229320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031340] [A031340.P15750269075020229320.a, A031340.P5032686630011137364.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017029, A017029.P18040034652068019793.a, A090417, A090417.P16595927855475938041.a]

end A031340

/-! ## A031340.P10992865482351838414

`A006005(7*(n+1))`
-/

namespace A031340.P10992865482351838414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (7 * (n + 1))

end

end A031340.P10992865482351838414

namespace A031340

/-- `A006005(7*(n+1))` -/
def P10992865482351838414.Spec : Prop :=
  ∀ n, P10992865482351838414.a n = A031340 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10992865482351838414.correct : P10992865482351838414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031340] [A031340.P10992865482351838414.a, A031340.P5032686630011137364.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031340

/-! ## A031340.P5422709032458816164

`A083249(7*(n+1))`
-/

namespace A031340.P5422709032458816164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (7 * (n + 1))

end

end A031340.P5422709032458816164

namespace A031340

/-- `A083249(7*(n+1))` -/
def P5422709032458816164.Spec : Prop :=
  ∀ n, P5422709032458816164.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P3793900831159544516

`A161847(7*(n+1))`
-/

namespace A031340.P3793900831159544516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (7 * (n + 1))

end

end A031340.P3793900831159544516

namespace A031340

/-- `A161847(7*(n+1))` -/
def P3793900831159544516.Spec : Prop :=
  ∀ n, P3793900831159544516.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P3072519048130019519

`A171577(7*(n+1))`
-/

namespace A031340.P3072519048130019519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (7 * (n + 1))

end

end A031340.P3072519048130019519

namespace A031340

/-- `A171577(7*(n+1))` -/
def P3072519048130019519.Spec : Prop :=
  ∀ n, P3072519048130019519.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P1897085348505098631

`A318871(7*(n+1))`
-/

namespace A031340.P1897085348505098631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (7 * (n + 1))

end

end A031340.P1897085348505098631

namespace A031340

/-- `A318871(7*(n+1))` -/
def P1897085348505098631.Spec : Prop :=
  ∀ n, P1897085348505098631.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P8577800424349807100

`A330225(7*(n+1))`
-/

namespace A031340.P8577800424349807100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (7 * (n + 1))

end

end A031340.P8577800424349807100

namespace A031340

/-- `A330225(7*(n+1))` -/
def P8577800424349807100.Spec : Prop :=
  ∀ n, P8577800424349807100.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P12110383218125782465

`A383578(7*(n+1))`
-/

namespace A031340.P12110383218125782465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383578 (7 * (n + 1))

end

end A031340.P12110383218125782465

namespace A031340

/-- `A383578(7*(n+1))` -/
def P12110383218125782465.Spec : Prop :=
  ∀ n, P12110383218125782465.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P7731550661024579388

`A004139(7*n+5)`
-/

namespace A031340.P7731550661024579388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (7 * n + 5)

end

end A031340.P7731550661024579388

namespace A031340

/-- `A004139(7*n+5)` -/
def P7731550661024579388.Spec : Prop :=
  ∀ n, P7731550661024579388.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P5792211202178336205

`A215848(7*n+5)`
-/

namespace A031340.P5792211202178336205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (7 * n + 5)

end

end A031340.P5792211202178336205

namespace A031340

/-- `A215848(7*n+5)` -/
def P5792211202178336205.Spec : Prop :=
  ∀ n, P5792211202178336205.a n = A031340 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5792211202178336205.correct : P5792211202178336205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031340] [A031340.P5792211202178336205.a, A031340.P5032686630011137364.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031340

/-! ## A031340.P12953887637374741229

`A045344(7*n+6)`
-/

namespace A031340.P12953887637374741229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (7 * n + 6)

end

end A031340.P12953887637374741229

namespace A031340

/-- `A045344(7*n+6)` -/
def P12953887637374741229.Spec : Prop :=
  ∀ n, P12953887637374741229.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P4588800272671918784

`A065091(7*n+6)`
-/

namespace A031340.P4588800272671918784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (7 * n + 6)

end

end A031340.P4588800272671918784

namespace A031340

/-- `A065091(7*n+6)` -/
def P4588800272671918784.Spec : Prop :=
  ∀ n, P4588800272671918784.a n = A031340 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4588800272671918784.correct : P4588800272671918784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031340] [A031340.P4588800272671918784.a, A031340.P5032686630011137364.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031340

/-! ## A031340.P7767974646567267952

`A008578(7*n+8)`
-/

namespace A031340.P7767974646567267952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 * n + 8)

end

end A031340.P7767974646567267952

namespace A031340

/-- `A008578(7*n+8)` -/
def P7767974646567267952.Spec : Prop :=
  ∀ n, P7767974646567267952.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P12261799663310568128

`A046022(7*n+9)`
-/

namespace A031340.P12261799663310568128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (7 * n + 9)

end

end A031340.P12261799663310568128

namespace A031340

/-- `A046022(7*n+9)` -/
def P12261799663310568128.Spec : Prop :=
  ∀ n, P12261799663310568128.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P17279194585051591323

`A158611(7*n+9)`
-/

namespace A031340.P17279194585051591323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (7 * n + 9)

end

end A031340.P17279194585051591323

namespace A031340

/-- `A158611(7*n+9)` -/
def P17279194585051591323.Spec : Prop :=
  ∀ n, P17279194585051591323.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P3634960843056049417

`record[A000040(gcd(7, n)+n)]`
-/

namespace A031340.P3634960843056049417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.gcd 7 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031340.P3634960843056049417

namespace A031340

/-- `record[A000040(gcd(7, n)+n)]` -/
def P3634960843056049417.Spec : Prop :=
  ∀ n, P3634960843056049417.a n = A031340 (n + 1)

end A031340

/-! ## A031340.P2533571571192528554

`A040976(6*(n+1)+n+1)+2`
-/

namespace A031340.P2533571571192528554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (6 * (n + 1) + (n + 1)) + 2

end

end A031340.P2533571571192528554

namespace A031340

/-- `A040976(6*(n+1)+n+1)+2` -/
def P2533571571192528554.Spec : Prop :=
  ∀ n, P2533571571192528554.a n = A031340 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2533571571192528554.correct : P2533571571192528554.Spec := by
  sequence_tactic Tactics.unfold_references [A031340] [A031340.P2533571571192528554.a, A031340.P5032686630011137364.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031340

/-! ## A031340.P3724987986999402909

`A045319(A017053(n))`
-/

namespace A031340.P3724987986999402909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017053 n).toNat

end

end A031340.P3724987986999402909

namespace A031340

/-- `A045319(A017053(n))` -/
def P3724987986999402909.Spec : Prop :=
  ∀ n, P3724987986999402909.a n = A031340 (n + 1)

end A031340

/-!
# A031341: a(n) = prime(8*n).

The programs for A031341, the canonical program `A031341.P557508293890200669` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031341 has offset 1).

The definition of A031341 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1))` (program `A031341.P557508293890200669`, by `A031341.P557508293890200669.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031341.P557508293890200669

`A000040(8*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031341

/-- `A000040(8*(n+1))` -/
def P557508293890200669.Spec : Prop :=
  ∀ n, P557508293890200669.a n = A031341 (n + 1)

theorem P557508293890200669.correct : P557508293890200669.Spec := by
  intro n
  simp only [A031341, Nat.add_sub_cancel]

end A031341

/-! ## A031341.P3645422179781844204

`A031337(2*(1+n))`
-/

namespace A031341.P3645422179781844204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031337 (2 * (1 + n))

end

end A031341.P3645422179781844204

namespace A031341

/-- `A031337(2*(1+n))` -/
def P3645422179781844204.Spec : Prop :=
  ∀ n, P3645422179781844204.a n = A031341 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3645422179781844204.correct : P3645422179781844204.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031341] [A031341.P3645422179781844204.a, A031341.P557508293890200669.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031337, A031337.P9914527934000565798.a]

end A031341

/-! ## A031341.P8899174603750363992

`A373789(Δ[(2*(n+1))²])`
-/

namespace A031341.P8899174603750363992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373789 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031341.P8899174603750363992

namespace A031341

/-- `A373789(Δ[(2*(n+1))²])` -/
def P8899174603750363992.Spec : Prop :=
  ∀ n, P8899174603750363992.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P14083072531557141111

`A031215(4*(1+n))`
-/

namespace A031341.P14083072531557141111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (4 * (1 + n))

end

end A031341.P14083072531557141111

namespace A031341

/-- `A031215(4*(1+n))` -/
def P14083072531557141111.Spec : Prop :=
  ∀ n, P14083072531557141111.a n = A031341 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14083072531557141111.correct : P14083072531557141111.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031341] [A031341.P14083072531557141111.a, A031341.P557508293890200669.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031341

/-! ## A031341.P6863911948873280610

`A060191(3+4*n)`
-/

namespace A031341.P6863911948873280610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (3 + 4 * n)

end

end A031341.P6863911948873280610

namespace A031341

/-- `A060191(3+4*n)` -/
def P6863911948873280610.Spec : Prop :=
  ∀ n, P6863911948873280610.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P16635005683686631209

`record[A031215(A059029(n+1)+1)]`
-/

namespace A031341.P16635005683686631209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (A059029 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031341.P16635005683686631209

namespace A031341

/-- `record[A031215(A059029(n+1)+1)]` -/
def P16635005683686631209.Spec : Prop :=
  ∀ n, P16635005683686631209.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P11256280868827464957

`A065091(record[xor(7, n)])`
-/

namespace A031341.P11256280868827464957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031341.P11256280868827464957

namespace A031341

/-- `A065091(record[xor(7, n)])` -/
def P11256280868827464957.Spec : Prop :=
  ∀ n, P11256280868827464957.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P14717902191547647702

`A006005(8*(n+1))`
-/

namespace A031341.P14717902191547647702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (8 * (n + 1))

end

end A031341.P14717902191547647702

namespace A031341

/-- `A006005(8*(n+1))` -/
def P14717902191547647702.Spec : Prop :=
  ∀ n, P14717902191547647702.a n = A031341 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14717902191547647702.correct : P14717902191547647702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031341] [A031341.P14717902191547647702.a, A031341.P557508293890200669.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031341

/-! ## A031341.P6055704045872873703

`A014193(8*(n+1))`
-/

namespace A031341.P6055704045872873703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014193 (8 * (n + 1))

end

end A031341.P6055704045872873703

namespace A031341

/-- `A014193(8*(n+1))` -/
def P6055704045872873703.Spec : Prop :=
  ∀ n, P6055704045872873703.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P771697694417502124

`A062720(8*(n+1))`
-/

namespace A031341.P771697694417502124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (8 * (n + 1))

end

end A031341.P771697694417502124

namespace A031341

/-- `A062720(8*(n+1))` -/
def P771697694417502124.Spec : Prop :=
  ∀ n, P771697694417502124.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P9790218623993796246

`A068519(8*(n+1))`
-/

namespace A031341.P9790218623993796246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (8 * (n + 1))

end

end A031341.P9790218623993796246

namespace A031341

/-- `A068519(8*(n+1))` -/
def P9790218623993796246.Spec : Prop :=
  ∀ n, P9790218623993796246.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P9225166023850481526

`A083249(8*(n+1))`
-/

namespace A031341.P9225166023850481526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (8 * (n + 1))

end

end A031341.P9225166023850481526

namespace A031341

/-- `A083249(8*(n+1))` -/
def P9225166023850481526.Spec : Prop :=
  ∀ n, P9225166023850481526.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P6722626467464167151

`A161847(8*(n+1))`
-/

namespace A031341.P6722626467464167151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (8 * (n + 1))

end

end A031341.P6722626467464167151

namespace A031341

/-- `A161847(8*(n+1))` -/
def P6722626467464167151.Spec : Prop :=
  ∀ n, P6722626467464167151.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P11303116258327146484

`A167480(8*(n+1))`
-/

namespace A031341.P11303116258327146484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167480 (8 * (n + 1))

end

end A031341.P11303116258327146484

namespace A031341

/-- `A167480(8*(n+1))` -/
def P11303116258327146484.Spec : Prop :=
  ∀ n, P11303116258327146484.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P4008634414350386949

`A171577(8*(n+1))`
-/

namespace A031341.P4008634414350386949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (8 * (n + 1))

end

end A031341.P4008634414350386949

namespace A031341

/-- `A171577(8*(n+1))` -/
def P4008634414350386949.Spec : Prop :=
  ∀ n, P4008634414350386949.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P1955476995275417951

`A259175(8*(n+1))`
-/

namespace A031341.P1955476995275417951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259175 (8 * (n + 1))

end

end A031341.P1955476995275417951

namespace A031341

/-- `A259175(8*(n+1))` -/
def P1955476995275417951.Spec : Prop :=
  ∀ n, P1955476995275417951.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P3318760706075059466

`A273960(8*(n+1))`
-/

namespace A031341.P3318760706075059466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (8 * (n + 1))

end

end A031341.P3318760706075059466

namespace A031341

/-- `A273960(8*(n+1))` -/
def P3318760706075059466.Spec : Prop :=
  ∀ n, P3318760706075059466.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P14607585676450116925

`A330225(8*(n+1))`
-/

namespace A031341.P14607585676450116925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (8 * (n + 1))

end

end A031341.P14607585676450116925

namespace A031341

/-- `A330225(8*(n+1))` -/
def P14607585676450116925.Spec : Prop :=
  ∀ n, P14607585676450116925.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P6050303446751688777

`A346180(8*(n+1))`
-/

namespace A031341.P6050303446751688777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346180 (8 * (n + 1))

end

end A031341.P6050303446751688777

namespace A031341

/-- `A346180(8*(n+1))` -/
def P6050303446751688777.Spec : Prop :=
  ∀ n, P6050303446751688777.a n = A031341 (n + 1)

end A031341

/-! ## A031341.P9298479319577513299

`A350171(8*(n+1))`
-/

namespace A031341.P9298479319577513299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (8 * (n + 1))

end

end A031341.P9298479319577513299

namespace A031341

/-- `A350171(8*(n+1))` -/
def P9298479319577513299.Spec : Prop :=
  ∀ n, P9298479319577513299.a n = A031341 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9298479319577513299.correct : P9298479319577513299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031341] [A031341.P9298479319577513299.a, A031341.P557508293890200669.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A350171, A350171.P13869261041356617048.a]

end A031341

/-!
# A031342: a(n) = prime(9*n).

The programs for A031342, the canonical program `A031342.P7493403164457387370` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031342 has offset 1).

The definition of A031342 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1))` (program `A031342.P7493403164457387370`, by `A031342.P7493403164457387370.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031342.P7493403164457387370

`A000040(9*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031342

/-- `A000040(9*(n+1))` -/
def P7493403164457387370.Spec : Prop :=
  ∀ n, P7493403164457387370.a n = A031342 (n + 1)

theorem P7493403164457387370.correct : P7493403164457387370.Spec := by
  intro n
  simp only [A031342, Nat.add_sub_cancel]

end A031342

/-! ## A031342.P14591806893956958378

`A031336(3*(1+n))`
-/

namespace A031342.P14591806893956958378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (3 * (1 + n))

end

end A031342.P14591806893956958378

namespace A031342

/-- `A031336(3*(1+n))` -/
def P14591806893956958378.Spec : Prop :=
  ∀ n, P14591806893956958378.a n = A031342 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14591806893956958378.correct : P14591806893956958378.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031342] [A031342.P14591806893956958378.a, A031342.P7493403164457387370.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A031342

/-! ## A031342.P16104605379631234143

`p?[dr(n+3)*p?[2*n+1]]`
-/

namespace A031342.P16104605379631234143
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 3 : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031342.P16104605379631234143

namespace A031342

/-- `p?[dr(n+3)*p?[2*n+1]]` -/
def P16104605379631234143.Spec : Prop :=
  ∀ n, (P16104605379631234143.a n : ℤ) = A031342 (n + 1)

end A031342

/-! ## A031342.P10151441167453530407

`A006005(9*(1+n))`
-/

namespace A031342.P10151441167453530407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (9 * (1 + n))

end

end A031342.P10151441167453530407

namespace A031342

/-- `A006005(9*(1+n))` -/
def P10151441167453530407.Spec : Prop :=
  ∀ n, P10151441167453530407.a n = A031342 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10151441167453530407.correct : P10151441167453530407.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031342] [A031342.P10151441167453530407.a, A031342.P7493403164457387370.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031342

/-! ## A031342.P14941862346282860079

`A014193(9*(n+1))`
-/

namespace A031342.P14941862346282860079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014193 (9 * (n + 1))

end

end A031342.P14941862346282860079

namespace A031342

/-- `A014193(9*(n+1))` -/
def P14941862346282860079.Spec : Prop :=
  ∀ n, P14941862346282860079.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P17385378509212571246

`A068519(9*(n+1))`
-/

namespace A031342.P17385378509212571246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (9 * (n + 1))

end

end A031342.P17385378509212571246

namespace A031342

/-- `A068519(9*(n+1))` -/
def P17385378509212571246.Spec : Prop :=
  ∀ n, P17385378509212571246.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P9573492204770380163

`A083249(9*(n+1))`
-/

namespace A031342.P9573492204770380163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (9 * (n + 1))

end

end A031342.P9573492204770380163

namespace A031342

/-- `A083249(9*(n+1))` -/
def P9573492204770380163.Spec : Prop :=
  ∀ n, P9573492204770380163.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P9913598480494368882

`A161847(9*(n+1))`
-/

namespace A031342.P9913598480494368882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (9 * (n + 1))

end

end A031342.P9913598480494368882

namespace A031342

/-- `A161847(9*(n+1))` -/
def P9913598480494368882.Spec : Prop :=
  ∀ n, P9913598480494368882.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P807106153839353723

`A167480(9*(n+1))`
-/

namespace A031342.P807106153839353723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167480 (9 * (n + 1))

end

end A031342.P807106153839353723

namespace A031342

/-- `A167480(9*(n+1))` -/
def P807106153839353723.Spec : Prop :=
  ∀ n, P807106153839353723.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P9742124856621823154

`A171577(9*(n+1))`
-/

namespace A031342.P9742124856621823154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (9 * (n + 1))

end

end A031342.P9742124856621823154

namespace A031342

/-- `A171577(9*(n+1))` -/
def P9742124856621823154.Spec : Prop :=
  ∀ n, P9742124856621823154.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P17520671517384883813

`A259175(9*(n+1))`
-/

namespace A031342.P17520671517384883813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259175 (9 * (n + 1))

end

end A031342.P17520671517384883813

namespace A031342

/-- `A259175(9*(n+1))` -/
def P17520671517384883813.Spec : Prop :=
  ∀ n, P17520671517384883813.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P16709172763064313812

`A318871(9*(n+1))`
-/

namespace A031342.P16709172763064313812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (9 * (n + 1))

end

end A031342.P16709172763064313812

namespace A031342

/-- `A318871(9*(n+1))` -/
def P16709172763064313812.Spec : Prop :=
  ∀ n, P16709172763064313812.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P13072094709245037707

`A330225(9*(n+1))`
-/

namespace A031342.P13072094709245037707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (9 * (n + 1))

end

end A031342.P13072094709245037707

namespace A031342

/-- `A330225(9*(n+1))` -/
def P13072094709245037707.Spec : Prop :=
  ∀ n, P13072094709245037707.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P4866734736383000720

`A346180(9*(n+1))`
-/

namespace A031342.P4866734736383000720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346180 (9 * (n + 1))

end

end A031342.P4866734736383000720

namespace A031342

/-- `A346180(9*(n+1))` -/
def P4866734736383000720.Spec : Prop :=
  ∀ n, P4866734736383000720.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P5074312882693840195

`A383578(9*(n+1))`
-/

namespace A031342.P5074312882693840195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383578 (9 * (n + 1))

end

end A031342.P5074312882693840195

namespace A031342

/-- `A383578(9*(n+1))` -/
def P5074312882693840195.Spec : Prop :=
  ∀ n, P5074312882693840195.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P9563664076359274975

`A004139(9*n+7)`
-/

namespace A031342.P9563664076359274975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (9 * n + 7)

end

end A031342.P9563664076359274975

namespace A031342

/-- `A004139(9*n+7)` -/
def P9563664076359274975.Spec : Prop :=
  ∀ n, P9563664076359274975.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P1160036449452534019

`A065091(9*n+8)`
-/

namespace A031342.P1160036449452534019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (9 * n + 8)

end

end A031342.P1160036449452534019

namespace A031342

/-- `A065091(9*n+8)` -/
def P1160036449452534019.Spec : Prop :=
  ∀ n, P1160036449452534019.a n = A031342 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1160036449452534019.correct : P1160036449452534019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031342] [A031342.P1160036449452534019.a, A031342.P7493403164457387370.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031342

/-! ## A031342.P14105328448839395472

`A008578(9*n+10)`
-/

namespace A031342.P14105328448839395472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (9 * n + 10)

end

end A031342.P14105328448839395472

namespace A031342

/-- `A008578(9*n+10)` -/
def P14105328448839395472.Spec : Prop :=
  ∀ n, P14105328448839395472.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P12303797781320826804

`record[A000040(gcd(9, n)+n)]`
-/

namespace A031342.P12303797781320826804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.gcd 9 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031342.P12303797781320826804

namespace A031342

/-- `record[A000040(gcd(9, n)+n)]` -/
def P12303797781320826804.Spec : Prop :=
  ∀ n, P12303797781320826804.a n = A031342 (n + 1)

end A031342

/-! ## A031342.P16741138610665138827

`A040976(9*(n+1))+2`
-/

namespace A031342.P16741138610665138827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * (n + 1)) + 2

end

end A031342.P16741138610665138827

namespace A031342

/-- `A040976(9*(n+1))+2` -/
def P16741138610665138827.Spec : Prop :=
  ∀ n, P16741138610665138827.a n = A031342 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16741138610665138827.correct : P16741138610665138827.Spec := by
  sequence_tactic Tactics.unfold_references [A031342] [A031342.P16741138610665138827.a, A031342.P7493403164457387370.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031342

/-!
# A031343: a(n) = prime(10*n).

The programs for A031343, the canonical program `A031343.P4744976987974907385` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031343 has offset 1).

The definition of A031343 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1))` (program `A031343.P4744976987974907385`, by `A031343.P4744976987974907385.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031343.P4744976987974907385

`A000040(10*(n+1))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031343

/-- `A000040(10*(n+1))` -/
def P4744976987974907385.Spec : Prop :=
  ∀ n, P4744976987974907385.a n = A031343 (n + 1)

theorem P4744976987974907385.correct : P4744976987974907385.Spec := by
  intro n
  simp only [A031343, Nat.add_sub_cancel]

end A031343

/-! ## A031343.P404703138822701014

`A031338(2*(1+n))`
-/

namespace A031343.P404703138822701014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (2 * (1 + n))

end

end A031343.P404703138822701014

namespace A031343

/-- `A031338(2*(1+n))` -/
def P404703138822701014.Spec : Prop :=
  ∀ n, P404703138822701014.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P404703138822701014.correct : P404703138822701014.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031343] [A031343.P404703138822701014.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031338, A031338.P10894287961732410553.a]

end A031343

/-! ## A031343.P10935103581101807103

`A031215(5*(1+n))`
-/

namespace A031343.P10935103581101807103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (5 * (1 + n))

end

end A031343.P10935103581101807103

namespace A031343

/-- `A031215(5*(1+n))` -/
def P10935103581101807103.Spec : Prop :=
  ∀ n, P10935103581101807103.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10935103581101807103.correct : P10935103581101807103.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031343] [A031343.P10935103581101807103.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031343

/-! ## A031343.P17814872774020694470

`∩[A031215(n+1), A031338(n+1)]`
-/

namespace A031343.P17814872774020694470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031343.P17814872774020694470

namespace A031343

/-- `∩[A031215(n+1), A031338(n+1)]` -/
def P17814872774020694470.Spec : Prop :=
  ∀ n, (P17814872774020694470.a n : ℤ) = A031343 (n + 1)

end A031343

/-! ## A031343.P2336043144303317503

`∩[A031338(n+1), A066207(n+1)]`
-/

namespace A031343.P2336043144303317503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031343.P2336043144303317503

namespace A031343

/-- `∩[A031338(n+1), A066207(n+1)]` -/
def P2336043144303317503.Spec : Prop :=
  ∀ n, (P2336043144303317503.a n : ℤ) = A031343 (n + 1)

end A031343

/-! ## A031343.P7699101190098525268

`A006005(10*(1+n))`
-/

namespace A031343.P7699101190098525268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (10 * (1 + n))

end

end A031343.P7699101190098525268

namespace A031343

/-- `A006005(10*(1+n))` -/
def P7699101190098525268.Spec : Prop :=
  ∀ n, P7699101190098525268.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7699101190098525268.correct : P7699101190098525268.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031343] [A031343.P7699101190098525268.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031343

/-! ## A031343.P6097892013454868820

`A068519(10*(n+1))`
-/

namespace A031343.P6097892013454868820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (10 * (n + 1))

end

end A031343.P6097892013454868820

namespace A031343

/-- `A068519(10*(n+1))` -/
def P6097892013454868820.Spec : Prop :=
  ∀ n, P6097892013454868820.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P14507131268160020413

`A318871(10*(n+1))`
-/

namespace A031343.P14507131268160020413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (10 * (n + 1))

end

end A031343.P14507131268160020413

namespace A031343

/-- `A318871(10*(n+1))` -/
def P14507131268160020413.Spec : Prop :=
  ∀ n, P14507131268160020413.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P17011521556407757488

`A004139(10*n+8)`
-/

namespace A031343.P17011521556407757488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (10 * n + 8)

end

end A031343.P17011521556407757488

namespace A031343

/-- `A004139(10*n+8)` -/
def P17011521556407757488.Spec : Prop :=
  ∀ n, P17011521556407757488.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P12366566475289431948

`A065091(10*n+9)`
-/

namespace A031343.P12366566475289431948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (10 * n + 9)

end

end A031343.P12366566475289431948

namespace A031343

/-- `A065091(10*n+9)` -/
def P12366566475289431948.Spec : Prop :=
  ∀ n, P12366566475289431948.a n = A031343 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12366566475289431948.correct : P12366566475289431948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031343] [A031343.P12366566475289431948.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031343

/-! ## A031343.P15046715316298084787

`record[A000040(gcd(10, n)+n)]`
-/

namespace A031343.P15046715316298084787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.gcd 10 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031343.P15046715316298084787

namespace A031343

/-- `record[A000040(gcd(10, n)+n)]` -/
def P15046715316298084787.Spec : Prop :=
  ∀ n, P15046715316298084787.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P17347204893806903891

`A157996(5*(2*n+1))`
-/

namespace A031343.P17347204893806903891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (5 * (2 * n + 1))

end

end A031343.P17347204893806903891

namespace A031343

/-- `A157996(5*(2*n+1))` -/
def P17347204893806903891.Spec : Prop :=
  ∀ n, P17347204893806903891.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P12282272904649805085

`A008864(5*2*(n+1))-1`
-/

namespace A031343.P12282272904649805085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (5 * (2 * (n + 1))) - 1

end

end A031343.P12282272904649805085

namespace A031343

/-- `A008864(5*2*(n+1))-1` -/
def P12282272904649805085.Spec : Prop :=
  ∀ n, P12282272904649805085.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12282272904649805085.correct : P12282272904649805085.Spec := by
  sequence_tactic Tactics.unfold_references [A031343] [A031343.P12282272904649805085.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a] {features := []}

end A031343

/-! ## A031343.P10467171928133432423

`A006093(9*(n+1)+1+n)+1`
-/

namespace A031343.P10467171928133432423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (9 * (n + 1) + 1 + n) + 1

end

end A031343.P10467171928133432423

namespace A031343

/-- `A006093(9*(n+1)+1+n)+1` -/
def P10467171928133432423.Spec : Prop :=
  ∀ n, P10467171928133432423.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10467171928133432423.correct : P10467171928133432423.Spec := by
  sequence_tactic Tactics.unfold_references [A031343] [A031343.P10467171928133432423.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A031343

/-! ## A031343.P1708357713356319356

`A040976(9*(n+1)+n+1)+2`
-/

namespace A031343.P1708357713356319356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * (n + 1) + n + 1) + 2

end

end A031343.P1708357713356319356

namespace A031343

/-- `A040976(9*(n+1)+n+1)+2` -/
def P1708357713356319356.Spec : Prop :=
  ∀ n, P1708357713356319356.a n = A031343 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1708357713356319356.correct : P1708357713356319356.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031343] [A031343.P1708357713356319356.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031343

/-! ## A031343.P13507078477053634420

`A045319(A017377(n))`
-/

namespace A031343.P13507078477053634420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017377 n).toNat

end

end A031343.P13507078477053634420

namespace A031343

/-- `A045319(A017377(n))` -/
def P13507078477053634420.Spec : Prop :=
  ∀ n, P13507078477053634420.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P5027019209463343647

`A071621(A017317(n))`
-/

namespace A031343.P5027019209463343647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A017317 n).toNat

end

end A031343.P5027019209463343647

namespace A031343

/-- `A071621(A017317(n))` -/
def P5027019209463343647.Spec : Prop :=
  ∀ n, P5027019209463343647.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P10542763832134240527

`A078138(A017305(n))`
-/

namespace A031343.P10542763832134240527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (A017305 n).toNat

end

end A031343.P10542763832134240527

namespace A031343

/-- `A078138(A017305(n))` -/
def P10542763832134240527.Spec : Prop :=
  ∀ n, P10542763832134240527.a n = A031343 (n + 1)

end A031343

/-! ## A031343.P1575231540342539533

`A090417(A017353(n))`
-/

namespace A031343.P1575231540342539533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017353 n).toNat

end

end A031343.P1575231540342539533

namespace A031343

/-- `A090417(A017353(n))` -/
def P1575231540342539533.Spec : Prop :=
  ∀ n, P1575231540342539533.a n = A031343 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1575231540342539533.correct : P1575231540342539533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031343] [A031343.P1575231540342539533.a, A031343.P4744976987974907385.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017353, A017353.P13300573628236260796.a, A090417, A090417.P16595927855475938041.a]

end A031343

/-! ## A031343.P3244534642067864877

`A045344(A268044(2*(n+1)))`
-/

namespace A031343.P3244534642067864877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A268044 (2 * (n + 1))).toNat

end

end A031343.P3244534642067864877

namespace A031343

/-- `A045344(A268044(2*(n+1)))` -/
def P3244534642067864877.Spec : Prop :=
  ∀ n, P3244534642067864877.a n = A031343 (n + 1)

end A031343

/-!
# A031344: Write primes in base 10 but interpret as if in base 12.

The programs for A031344, there is no canonical definition to state claims against.
-/

/-! ## A031344.P7492206371482137469

`A102487(A000040(n+1)+1)`
-/

namespace A031344.P7492206371482137469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102487 (A000040 (n + 1) + 1).toNat

end

end A031344.P7492206371482137469

/-! ## A031344.P13313626229300478961

`A102487(A008864(1+n))`
-/

namespace A031344.P13313626229300478961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102487 (A008864 (1 + n)).toNat

end

end A031344.P13313626229300478961

/-!
# A031345: Write primes in base 10 but interpret as if in base 13.

The programs for A031345, there is no canonical definition to state claims against.
-/

/-! ## A031345.P10462320271295697203

`A094823(p?[comp[n²]])`
-/

namespace A031345.P10462320271295697203
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094823 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A031345.P10462320271295697203

/-!
# A031346: Multiplicative persistence: number of iterations of "multiply digits" needed to reach a number < 10.

The programs for A031346, the canonical program `A031346.P8914373458751936499` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031346 has offset 0).

The definition of A031346 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031346.P8914373458751936499

`(a(∏{digits}[n, #]%n)+1)%(1-∑{digits}[n, #]+n)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031346

/-- `(a(∏{digits}[n, #]%n)+1)%(1-∑{digits}[n, #]+n)` -/
def P8914373458751936499.Spec : Prop :=
  ∀ n, P8914373458751936499.a n = A031346 n

theorem P8914373458751936499.correct : P8914373458751936499.Spec := by
  intro n
  simp only [A031346]

end A031346

/-! ## A031346.P288470394920854058

`(a(A007954(n)%n)+1)%∑[char[10*n]]` with `a(0)=0`
-/

namespace A031346.P288470394920854058
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a (Int.tmod (A007954 n) (n : ℤ)).toNat + 1) % (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A031346.P288470394920854058

namespace A031346

/-- `(a(A007954(n)%n)+1)%∑[char[10*n]]` -/
def P288470394920854058.Spec : Prop :=
  ∀ n, (P288470394920854058.a n : ℤ) = A031346 n

end A031346

/-! ## A031346.P17927510186555032979

`a(A171765(n))+1` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0, a(7)=0, a(8)=0, a(9)=0`
-/

namespace A031346.P17927510186555032979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] fun n a =>
  a (A171765 n).toNat + 1

end

end A031346.P17927510186555032979

namespace A031346

/-- `a(A171765(n))+1` -/
def P17927510186555032979.Spec : Prop :=
  ∀ n, (P17927510186555032979.a n : ℤ) = A031346 n

end A031346

/-! ## A031346.P10292233139270048790

`and(A290622(n), A335808(n))`
-/

namespace A031346.P10292233139270048790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290622 n) (A335808 n)

end

end A031346.P10292233139270048790

namespace A031346

/-- `and(A290622(n), A335808(n))` -/
def P10292233139270048790.Spec : Prop :=
  ∀ n, P10292233139270048790.a n = A031346 n

end A031346

/-! ## A031346.P10538135129282615088

`and(A081857(n), A335808(n))`
-/

namespace A031346.P10538135129282615088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A081857 n) (A335808 n)

end

end A031346.P10538135129282615088

namespace A031346

/-- `and(A081857(n), A335808(n))` -/
def P10538135129282615088.Spec : Prop :=
  ∀ n, P10538135129282615088.a n = A031346 n

end A031346

/-! ## A031346.P7187712956151202517

`and(A190964(n), A335808(n))`
-/

namespace A031346.P7187712956151202517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A190964 n) (A335808 n)

end

end A031346.P7187712956151202517

namespace A031346

/-- `and(A190964(n), A335808(n))` -/
def P7187712956151202517.Spec : Prop :=
  ∀ n, P7187712956151202517.a n = A031346 n

end A031346

/-! ## A031346.P4040252034989227334

`and(A259595(n), A335808(n))`
-/

namespace A031346.P4040252034989227334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A259595 n) (A335808 n)

end

end A031346.P4040252034989227334

namespace A031346

/-- `and(A259595(n), A335808(n))` -/
def P4040252034989227334.Spec : Prop :=
  ∀ n, P4040252034989227334.a n = A031346 n

end A031346

/-! ## A031346.P14006616274271191998

`and(A322927(n), A335808(n))`
-/

namespace A031346.P14006616274271191998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A322927 n) (A335808 n)

end

end A031346.P14006616274271191998

namespace A031346

/-- `and(A322927(n), A335808(n))` -/
def P14006616274271191998.Spec : Prop :=
  ∀ n, P14006616274271191998.a n = A031346 n

end A031346

/-! ## A031346.P9807920286976295625

`and(A268099(n), A335808(n))`
-/

namespace A031346.P9807920286976295625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A268099 n) (A335808 n)

end

end A031346.P9807920286976295625

namespace A031346

/-- `and(A268099(n), A335808(n))` -/
def P9807920286976295625.Spec : Prop :=
  ∀ n, P9807920286976295625.a n = A031346 n

end A031346

/-! ## A031346.P14887113959148127001

`and(A289404(n), A335808(n))`
-/

namespace A031346.P14887113959148127001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A289404 n) (A335808 n)

end

end A031346.P14887113959148127001

namespace A031346

/-- `and(A289404(n), A335808(n))` -/
def P14887113959148127001.Spec : Prop :=
  ∀ n, P14887113959148127001.a n = A031346 n

end A031346

/-! ## A031346.P17718044475118290983

`and(A289889(n), A335808(n))`
-/

namespace A031346.P17718044475118290983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A289889 n) (A335808 n)

end

end A031346.P17718044475118290983

namespace A031346

/-- `and(A289889(n), A335808(n))` -/
def P17718044475118290983.Spec : Prop :=
  ∀ n, P17718044475118290983.a n = A031346 n

end A031346

/-! ## A031346.P1873370490444031077

`and(A290210(n), A335808(n))`
-/

namespace A031346.P1873370490444031077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A290210 n) (A335808 n)

end

end A031346.P1873370490444031077

namespace A031346

/-- `and(A290210(n), A335808(n))` -/
def P1873370490444031077.Spec : Prop :=
  ∀ n, P1873370490444031077.a n = A031346 n

end A031346

/-! ## A031346.P10038290753711775293

`and(A081973(n+1), A335808(n))`
-/

namespace A031346.P10038290753711775293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A081973 (n + 1)) (A335808 n)

end

end A031346.P10038290753711775293

namespace A031346

/-- `and(A081973(n+1), A335808(n))` -/
def P10038290753711775293.Spec : Prop :=
  ∀ n, P10038290753711775293.a n = A031346 n

end A031346

/-! ## A031346.P14707755099889873572

`and(A088653(n), A335808(n))`
-/

namespace A031346.P14707755099889873572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088653 n) (A335808 n)

end

end A031346.P14707755099889873572

namespace A031346

/-- `and(A088653(n), A335808(n))` -/
def P14707755099889873572.Spec : Prop :=
  ∀ n, P14707755099889873572.a n = A031346 n

end A031346

/-! ## A031346.P825641758561462723

`and(A164291(n+2), A335808(n))`
-/

namespace A031346.P825641758561462723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A164291 (n + 2)) (A335808 n)

end

end A031346.P825641758561462723

namespace A031346

/-- `and(A164291(n+2), A335808(n))` -/
def P825641758561462723.Spec : Prop :=
  ∀ n, P825641758561462723.a n = A031346 n

end A031346

/-! ## A031346.P14221123615637758762

`and(A335808(n), A387627(n))`
-/

namespace A031346.P14221123615637758762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A335808 n) (A387627 n)

end

end A031346.P14221123615637758762

namespace A031346

/-- `and(A335808(n), A387627(n))` -/
def P14221123615637758762.Spec : Prop :=
  ∀ n, P14221123615637758762.a n = A031346 n

end A031346

/-! ## A031346.P18065363017547418067

`and(A070199(n+1), A335808(n))`
-/

namespace A031346.P18065363017547418067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A070199 (n + 1)) (A335808 n)

end

end A031346.P18065363017547418067

namespace A031346

/-- `and(A070199(n+1), A335808(n))` -/
def P18065363017547418067.Spec : Prop :=
  ∀ n, P18065363017547418067.a n = A031346 n

end A031346

/-! ## A031346.P5495862186450672418

`and(A272263(n), A335808(n))`
-/

namespace A031346.P5495862186450672418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A272263 n) (A335808 n)

end

end A031346.P5495862186450672418

namespace A031346

/-- `and(A272263(n), A335808(n))` -/
def P5495862186450672418.Spec : Prop :=
  ∀ n, P5495862186450672418.a n = A031346 n

end A031346

/-! ## A031346.P1521831349384112028

`and(A060160(n+1), A335808(n))`
-/

namespace A031346.P1521831349384112028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060160 (n + 1)) (A335808 n)

end

end A031346.P1521831349384112028

namespace A031346

/-- `and(A060160(n+1), A335808(n))` -/
def P1521831349384112028.Spec : Prop :=
  ∀ n, P1521831349384112028.a n = A031346 n

end A031346

/-! ## A031346.P1630435906481411517

`and(A176953(n), A335808(n))`
-/

namespace A031346.P1630435906481411517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A176953 n) (A335808 n)

end

end A031346.P1630435906481411517

namespace A031346

/-- `and(A176953(n), A335808(n))` -/
def P1630435906481411517.Spec : Prop :=
  ∀ n, P1630435906481411517.a n = A031346 n

end A031346

/-!
# A031347: Multiplicative digital root of n (keep multiplying digits of n until reaching a single digit).

The programs for A031347, the canonical program `A031347.P16389186800142581980` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031347 has offset 0).

The definition of A031347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031347.P16389186800142581980

`char[comp[A034048(n+1)]]*A051802(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A031347

/-- `char[comp[A034048(n+1)]]*A051802(n)` -/
def P16389186800142581980.Spec : Prop :=
  ∀ n, P16389186800142581980.a n = A031347 n

theorem P16389186800142581980.correct : P16389186800142581980.Spec := by
  intro n
  simp only [A031347]

end A031347

/-! ## A031347.P16228400631085869699

`A381965(fp[A381965(n+1)])`
-/

namespace A031347.P16228400631085869699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381965 (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0)

end

end A031347.P16228400631085869699

namespace A031347

/-- `A381965(fp[A381965(n+1)])` -/
def P16228400631085869699.Spec : Prop :=
  ∀ n, P16228400631085869699.a n = A031347 n

end A031347

/-! ## A031347.P2562368400230125929

`A087471(n^A178334(n))-floor(acot(n))`
-/

namespace A031347.P2562368400230125929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A031347.P2562368400230125929

namespace A031347

/-- `A087471(n^A178334(n))-floor(acot(n))` -/
def P2562368400230125929.Spec : Prop :=
  ∀ n, P2562368400230125929.a n = A031347 n

end A031347

/-! ## A031347.P5862003637681664036

`A087471(n^A178334(n))-A000007(n)`
-/

namespace A031347.P5862003637681664036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - A000007 n

end

end A031347.P5862003637681664036

namespace A031347

/-- `A087471(n^A178334(n))-A000007(n)` -/
def P5862003637681664036.Spec : Prop :=
  ∀ n, P5862003637681664036.a n = A031347 n

end A031347

/-! ## A031347.P11660917729136338222

`A057427(n)*A087471(n^A178334(n))`
-/

namespace A031347.P11660917729136338222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A031347.P11660917729136338222

namespace A031347

/-- `A057427(n)*A087471(n^A178334(n))` -/
def P11660917729136338222.Spec : Prop :=
  ∀ n, P11660917729136338222.a n = A031347 n

end A031347

/-! ## A031347.P18290374427841883561

`lcm(A062157(n), A087471(n^A178334(n)))`
-/

namespace A031347.P18290374427841883561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062157 n) (A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat)

end

end A031347.P18290374427841883561

namespace A031347

/-- `lcm(A062157(n), A087471(n^A178334(n)))` -/
def P18290374427841883561.Spec : Prop :=
  ∀ n, (P18290374427841883561.a n : ℤ) = A031347 n

end A031347

/-! ## A031347.P7102127771574668780

`A057428(n)²*A087471(n^A178334(n))`
-/

namespace A031347.P7102127771574668780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n ^ 2 * A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A031347.P7102127771574668780

namespace A031347

/-- `A057428(n)²*A087471(n^A178334(n))` -/
def P7102127771574668780.Spec : Prop :=
  ∀ n, P7102127771574668780.a n = A031347 n

end A031347

/-! ## A031347.P5535374464739441111

`xor(A000007(2*n), A087471(n^A178334(n)))`
-/

namespace A031347.P5535374464739441111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (2 * n)) (A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat)

end

end A031347.P5535374464739441111

namespace A031347

/-- `xor(A000007(2*n), A087471(n^A178334(n)))` -/
def P5535374464739441111.Spec : Prop :=
  ∀ n, P5535374464739441111.a n = A031347 n

end A031347

/-! ## A031347.P8817291496215468089

`xor(A000038(n)/2, A087471(n^A178334(n)))`
-/

namespace A031347.P8817291496215468089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway ((A000038 n : ℚ) / 2)) (A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat)

end

end A031347.P8817291496215468089

namespace A031347

/-- `xor(A000038(n)/2, A087471(n^A178334(n)))` -/
def P8817291496215468089.Spec : Prop :=
  ∀ n, P8817291496215468089.a n = A031347 n

end A031347

/-! ## A031347.P17972234197951905029

`A087471(n^A178334(n))-A008683((n+1)²)`
-/

namespace A031347.P17972234197951905029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - A008683 ((n + 1) ^ 2)

end

end A031347.P17972234197951905029

namespace A031347

/-- `A087471(n^A178334(n))-A008683((n+1)²)` -/
def P17972234197951905029.Spec : Prop :=
  ∀ n, P17972234197951905029.a n = A031347 n

end A031347

/-! ## A031347.P7966091706603427578

`A000040(n+1)%2*A087471(n^A178334(n))`
-/

namespace A031347.P7966091706603427578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A031347.P7966091706603427578

namespace A031347

/-- `A000040(n+1)%2*A087471(n^A178334(n))` -/
def P7966091706603427578.Spec : Prop :=
  ∀ n, P7966091706603427578.a n = A031347 n

end A031347

/-! ## A031347.P9975180624762879113

`A087471(n^A178334(n))-and(1, A000010(n+2))`
-/

namespace A031347.P9975180624762879113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - Int.land 1 (A000010 (n + 2))

end

end A031347.P9975180624762879113

namespace A031347

/-- `A087471(n^A178334(n))-and(1, A000010(n+2))` -/
def P9975180624762879113.Spec : Prop :=
  ∀ n, P9975180624762879113.a n = A031347 n

end A031347

/-! ## A031347.P1609670275797205529

`A087471(n^A178334(n))-A000045(C(2, n+2))`
-/

namespace A031347.P1609670275797205529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat - A000045 (Nat.choose 2 (n + 2))

end

end A031347.P1609670275797205529

namespace A031347

/-- `A087471(n^A178334(n))-A000045(C(2, n+2))` -/
def P1609670275797205529.Spec : Prop :=
  ∀ n, P1609670275797205529.a n = A031347 n

end A031347

/-! ## A031347.P16591078541509029389

`A001221(A001316(n))*A087471(n^A178334(n))`
-/

namespace A031347.P16591078541509029389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A001316 n).toNat * A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A031347.P16591078541509029389

namespace A031347

/-- `A001221(A001316(n))*A087471(n^A178334(n))` -/
def P16591078541509029389.Spec : Prop :=
  ∀ n, P16591078541509029389.a n = A031347 n

end A031347

/-! ## A031347.P10016050227986668088

`A008683(2*A000040(n+1))*A087471(n^A178334(n))`
-/

namespace A031347.P10016050227986668088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * A000040 (n + 1)).toNat * A087471 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A178334 n : ℤ))).toNat

end

end A031347.P10016050227986668088

namespace A031347

/-- `A008683(2*A000040(n+1))*A087471(n^A178334(n))` -/
def P10016050227986668088.Spec : Prop :=
  ∀ n, P10016050227986668088.a n = A031347 n

end A031347

/-!
# A031353: 7-multiplicative persistence: number of iterations of "multiply 7th powers of digits" needed to reach 0 or 1.

The programs for A031353, there is no canonical definition to state claims against.
-/

/-! ## A031353.P14985128968936369145

`or(A010051(A186085(n)), A031350(n+1))`
-/

namespace A031353.P14985128968936369145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010051 (A186085 n).toNat) (A031350 (n + 1))

end

end A031353.P14985128968936369145

/-!
# A031356: 10-multiplicative persistence: number of iterations of "multiply 10th powers of digits" needed to reach 0 or 1.

The programs for A031356, there is no canonical definition to state claims against.
-/

/-! ## A031356.P1592881173149076193

`A031351(A056524(n+1))-floor(acot(n))`
-/

namespace A031356.P1592881173149076193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A031356.P1592881173149076193

/-! ## A031356.P4071700502386781259

`A031351(A020338(n+1))-A000007(n)`
-/

namespace A031356.P4071700502386781259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A020338 (n + 1)).toNat - A000007 n

end

end A031356.P4071700502386781259

/-! ## A031356.P640184203053546731

`A031351(A056524(1+n))-A000007(n)`
-/

namespace A031356.P640184203053546731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (1 + n)).toNat - A000007 n

end

end A031356.P640184203053546731

/-! ## A031356.P2016816693522395563

`A031351(A056524(n+1))*A057427(n)`
-/

namespace A031356.P2016816693522395563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat * A057427 n

end

end A031356.P2016816693522395563

/-! ## A031356.P10249178826672638681

`A031351(A056524(n+1))-A000038(n)/2`
-/

namespace A031356.P10249178826672638681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031351 (A056524 (n + 1)).toNat : ℚ) - (A000038 n : ℚ) / 2

end

end A031356.P10249178826672638681

/-! ## A031356.P1059917840356582615

`A031351(A056524(n+1))-A004277(n)%2`
-/

namespace A031356.P1059917840356582615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat - Int.tmod (A004277 n) 2

end

end A031356.P1059917840356582615

/-! ## A031356.P5529166616495714567

`A000040(n+1)%2*A031351(A056524(n+1))`
-/

namespace A031356.P5529166616495714567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A031351 (A056524 (n + 1)).toNat

end

end A031356.P5529166616495714567

/-! ## A031356.P9623342099779642197

`A031351(A056524(n+1))-and(1, A000010(n+2))`
-/

namespace A031356.P9623342099779642197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat - Int.land 1 (A000010 (n + 2))

end

end A031356.P9623342099779642197

/-! ## A031356.P15182973068954539929

`A031351(A056524(n+1))+A008683(2*(n+1)²)`
-/

namespace A031356.P15182973068954539929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat + A008683 (2 * (n + 1) ^ 2)

end

end A031356.P15182973068954539929

/-! ## A031356.P15397719484656774565

`A031351(A056524(n+1))-A000005(n²+1)%2`
-/

namespace A031356.P15397719484656774565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031351 (A056524 (n + 1)).toNat - Int.tmod (A000005 (n ^ 2 + 1)) 2

end

end A031356.P15397719484656774565

/-!
# A031358: Number of coincidence site lattices of index 4n+1 in lattice Z^2.

The programs for A031358, the canonical program `A031358.P14301978415640493643` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031358 has offset 0).

The definition of A031358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031358.P14301978415640493643

`∏{p}[1+4*n, and(2, -#)]`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A031358

/-- `∏{p}[1+4*n, and(2, -#)]` -/
def P14301978415640493643.Spec : Prop :=
  ∀ n, P14301978415640493643.a n = A031358 n

theorem P14301978415640493643.correct : P14301978415640493643.Spec := by
  intro n
  simp only [A031358]

end A031358

/-! ## A031358.P16415478544338214644

`∏{p}[4*n+1, (#+1)%4]`
-/

namespace A031358.P16415478544338214644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (p + 1) % 4

end

end A031358.P16415478544338214644

namespace A031358

/-- `∏{p}[4*n+1, (#+1)%4]` -/
def P16415478544338214644.Spec : Prop :=
  ∀ n, (P16415478544338214644.a n : ℤ) = A031358 n

end A031358

/-! ## A031358.P4408333552548807736

`A091379(1+4*n)`
-/

namespace A031358.P4408333552548807736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091379 (1 + 4 * n)

end

end A031358.P4408333552548807736

namespace A031358

/-- `A091379(1+4*n)` -/
def P4408333552548807736.Spec : Prop :=
  ∀ n, P4408333552548807736.a n = A031358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4408333552548807736.correct : P4408333552548807736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031358] [A031358.P4408333552548807736.a, A031358.P14301978415640493643.f1, A031358.P14301978415640493643.a] [A091379, A091379.P16306344978850964276.f1, A091379.P16306344978850964276.a]

end A031358

/-! ## A031358.P14909814052499393764

`∏{p}[4*n+1, A354107(#)]`
-/

namespace A031358.P14909814052499393764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A354107 p

end

end A031358.P14909814052499393764

namespace A031358

/-- `∏{p}[4*n+1, A354107(#)]` -/
def P14909814052499393764.Spec : Prop :=
  ∀ n, P14909814052499393764.a n = A031358 n

end A031358

/-! ## A031358.P8284945250465471550

`∏{p}[A016813(n), A292603(A016813(n)/#)]`
-/

namespace A031358.P8284945250465471550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A292603 (SequenceMachineLib.roundAway ((A016813 n : ℚ) / (p : ℚ))).toNat

end

end A031358.P8284945250465471550

namespace A031358

/-- `∏{p}[A016813(n), A292603(A016813(n)/#)]` -/
def P8284945250465471550.Spec : Prop :=
  ∀ n, P8284945250465471550.a n = A031358 n

end A031358

/-! ## A031358.P9788234198373533510

`∏{p}[A016813(n), A292603(#)]`
-/

namespace A031358.P9788234198373533510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A292603 p

end

end A031358.P9788234198373533510

namespace A031358

/-- `∏{p}[A016813(n), A292603(#)]` -/
def P9788234198373533510.Spec : Prop :=
  ∀ n, P9788234198373533510.a n = A031358 n

end A031358

/-! ## A031358.P7946358248784673973

`∏{p}[A130773(2*n), A130731(#)]`
-/

namespace A031358.P7946358248784673973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A130731 p

end

end A031358.P7946358248784673973

namespace A031358

/-- `∏{p}[A130773(2*n), A130731(#)]` -/
def P7946358248784673973.Spec : Prop :=
  ∀ n, P7946358248784673973.a n = A031358 n

end A031358

/-! ## A031358.P4746716056380423836

`A000089(1+4*n)`
-/

namespace A031358.P4746716056380423836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000089 (1 + 4 * n)

end

end A031358.P4746716056380423836

namespace A031358

/-- `A000089(1+4*n)` -/
def P4746716056380423836.Spec : Prop :=
  ∀ n, P4746716056380423836.a n = A031358 n

end A031358

/-! ## A031358.P7663578325926687435

`A000095(1+n*4)`
-/

namespace A031358.P7663578325926687435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000095 (1 + n * 4)

end

end A031358.P7663578325926687435

namespace A031358

/-- `A000095(1+n*4)` -/
def P7663578325926687435.Spec : Prop :=
  ∀ n, P7663578325926687435.a n = A031358 n

end A031358

/-! ## A031358.P17188124766492597430

`A091400(4*n+1)`
-/

namespace A031358.P17188124766492597430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091400 (4 * n + 1)

end

end A031358.P17188124766492597430

namespace A031358

/-- `A091400(4*n+1)` -/
def P17188124766492597430.Spec : Prop :=
  ∀ n, P17188124766492597430.a n = A031358 n

end A031358

/-! ## A031358.P16484485498489837145

`A350872(3*n+n+1)`
-/

namespace A031358.P16484485498489837145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350872 (3 * n + (n + 1))

end

end A031358.P16484485498489837145

namespace A031358

/-- `A350872(3*n+n+1)` -/
def P16484485498489837145.Spec : Prop :=
  ∀ n, P16484485498489837145.a n = A031358 n

end A031358

/-! ## A031358.P17111705961555342052

`A295819(A254667(2*n+1)+2*n)`
-/

namespace A031358.P17111705961555342052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295819 (A254667 (2 * n + 1) + (2 * n : ℤ)).toNat

end

end A031358.P17111705961555342052

namespace A031358

/-- `A295819(A254667(2*n+1)+2*n)` -/
def P17111705961555342052.Spec : Prop :=
  ∀ n, P17111705961555342052.a n = A031358 n

end A031358

/-! ## A031358.P263385486218781165

`A295819(8*n+2)`
-/

namespace A031358.P263385486218781165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295819 (8 * n + 2)

end

end A031358.P263385486218781165

namespace A031358

/-- `A295819(8*n+2)` -/
def P263385486218781165.Spec : Prop :=
  ∀ n, P263385486218781165.a n = A031358 n

end A031358

/-! ## A031358.P18325518671247024747

`A040000(n)*A106602(n)`
-/

namespace A031358.P18325518671247024747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A106602 n

end

end A031358.P18325518671247024747

namespace A031358

/-- `A040000(n)*A106602(n)` -/
def P18325518671247024747.Spec : Prop :=
  ∀ n, P18325518671247024747.a n = A031358 n

end A031358

/-! ## A031358.P8583498769492258056

`A036453(n+1)*A106602(n)`
-/

namespace A031358.P8583498769492258056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A106602 n

end

end A031358.P8583498769492258056

namespace A031358

/-- `A036453(n+1)*A106602(n)` -/
def P8583498769492258056.Spec : Prop :=
  ∀ n, P8583498769492258056.a n = A031358 n

end A031358

/-! ## A031358.P4889617176609362308

`A106602(n)*A130335(n+1)`
-/

namespace A031358.P4889617176609362308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106602 n * A130335 (n + 1)

end

end A031358.P4889617176609362308

namespace A031358

/-- `A106602(n)*A130335(n+1)` -/
def P4889617176609362308.Spec : Prop :=
  ∀ n, P4889617176609362308.a n = A031358 n

end A031358

/-! ## A031358.P1857057762850352938

`A106602(n)*A143098(n+1)`
-/

namespace A031358.P1857057762850352938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106602 n * A143098 (n + 1)

end

end A031358.P1857057762850352938

namespace A031358

/-- `A106602(n)*A143098(n+1)` -/
def P1857057762850352938.Spec : Prop :=
  ∀ n, P1857057762850352938.a n = A031358 n

end A031358

/-! ## A031358.P11352810134636474182

`A106602(n)*A216022(n+1)`
-/

namespace A031358.P11352810134636474182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106602 n * A216022 (n + 1)

end

end A031358.P11352810134636474182

namespace A031358

/-- `A106602(n)*A216022(n+1)` -/
def P11352810134636474182.Spec : Prop :=
  ∀ n, P11352810134636474182.a n = A031358 n

end A031358

/-!
# A031359: Bisection of A001615.

The programs for A031359, the canonical program `A031359.P2951281356129990427` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031359 has offset 1).

The definition of A031359 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031359.P14948681156063884790

`∑{d}[2*(n+1)-1, A008683(#)²*(2*(n+1)-1)/#]`
-/

namespace A031359.P14948681156063884790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A008683 d ^ 2 * ((2 * (n + 1) : ℤ) - 1) : ℚ) / (d : ℚ)

end

end A031359.P14948681156063884790

namespace A031359

/-- `∑{d}[2*(n+1)-1, A008683(#)²*(2*(n+1)-1)/#]` -/
def P14948681156063884790.Spec : Prop :=
  ∀ n, P14948681156063884790.a n = (A031359 (n + 1) : ℚ)

end A031359

/-! ## A031359.P2257015845758106404

`∑{d}[2*(n+1)-1, 2^A001221(#)*A000010((2*(n+1)-1)/#)]`
-/

namespace A031359.P2257015845758106404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (2 : ℚ) ^ (A001221 d : ℤ) * (A000010 (SequenceMachineLib.roundAway (((2 * (n + 1) : ℤ) - 1 : ℚ) / (d : ℚ))).toNat : ℚ)

end

end A031359.P2257015845758106404

namespace A031359

/-- `∑{d}[2*(n+1)-1, 2^A001221(#)*A000010((2*(n+1)-1)/#)]` -/
def P2257015845758106404.Spec : Prop :=
  ∀ n, P2257015845758106404.a n = (A031359 (n + 1) : ℚ)

end A031359

/-! ## A031359.P2951281356129990427

`A001615(2*n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A031359

/-- `A001615(2*n+1)` -/
def P2951281356129990427.Spec : Prop :=
  ∀ n, P2951281356129990427.a n = A031359 (n + 1)

theorem P2951281356129990427.correct : P2951281356129990427.Spec := by
  intro n
  simp only [A031359, Nat.add_sub_cancel]

end A031359

/-! ## A031359.P14706599650215717861

`∑{d}[∏{p}[2*n+1, #], (2*n+1)/#]`
-/

namespace A031359.P14706599650215717861
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (2 * n + 1 : ℚ) / (d : ℚ)

end

end A031359.P14706599650215717861

namespace A031359

/-- `∑{d}[∏{p}[2*n+1, #], (2*n+1)/#]` -/
def P14706599650215717861.Spec : Prop :=
  ∀ n, P14706599650215717861.a n = (A031359 (n + 1) : ℚ)

end A031359

/-! ## A031359.P18132848819674057878

`A347385(Δ[n²])`
-/

namespace A031359.P18132848819674057878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347385 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031359.P18132848819674057878

namespace A031359

/-- `A347385(Δ[n²])` -/
def P18132848819674057878.Spec : Prop :=
  ∀ n, P18132848819674057878.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P16876609386996917125

`abs(A158523(2*n+1))`
-/

namespace A031359.P16876609386996917125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A158523 (2 * n + 1)|

end

end A031359.P16876609386996917125

namespace A031359

/-- `abs(A158523(2*n+1))` -/
def P16876609386996917125.Spec : Prop :=
  ∀ n, P16876609386996917125.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P9978391733074396185

`(2*n+1)*∏{p}[2*n+1, A000203(#)/#]`
-/

namespace A031359.P9978391733074396185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (A000203 p : ℚ) / (p : ℚ))

end

end A031359.P9978391733074396185

namespace A031359

/-- `(2*n+1)*∏{p}[2*n+1, A000203(#)/#]` -/
def P9978391733074396185.Spec : Prop :=
  ∀ n, P9978391733074396185.a n = (A031359 (n + 1) : ℚ)

end A031359

/-! ## A031359.P6882006866496000435

`gcd(A000038(n), A158523(2*n+1))`
-/

namespace A031359.P6882006866496000435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A158523 (2 * n + 1))

end

end A031359.P6882006866496000435

namespace A031359

/-- `gcd(A000038(n), A158523(2*n+1))` -/
def P6882006866496000435.Spec : Prop :=
  ∀ n, (P6882006866496000435.a n : ℤ) = A031359 (n + 1)

end A031359

/-! ## A031359.P6163996237351882732

`lcm(A006466(n), A158523(2*n+1))`
-/

namespace A031359.P6163996237351882732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006466 n) (A158523 (2 * n + 1))

end

end A031359.P6163996237351882732

namespace A031359

/-- `lcm(A006466(n), A158523(2*n+1))` -/
def P6163996237351882732.Spec : Prop :=
  ∀ n, (P6163996237351882732.a n : ℤ) = A031359 (n + 1)

end A031359

/-! ## A031359.P11656221004424088758

`A292786(2*n+1)+A000010(2*n+1)`
-/

namespace A031359.P11656221004424088758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292786 (2 * n + 1) + A000010 (2 * n + 1)

end

end A031359.P11656221004424088758

namespace A031359

/-- `A292786(2*n+1)+A000010(2*n+1)` -/
def P11656221004424088758.Spec : Prop :=
  ∀ n, P11656221004424088758.a n = A031359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11656221004424088758.correct : P11656221004424088758.Spec := by
  sequence_tactic Tactics.unfold_references [A031359] [A031359.P11656221004424088758.a, A031359.P2951281356129990427.a] [A000010, A000010.P4673923239450215316.a, A001615, A001615.P12078511981713404634.a, A292786, A292786.P1789774906474236372.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a] {features := []}

end A031359

/-! ## A031359.P16413995973473044547

`A000010(2*n+1)+2*A318320(2*n+1)`
-/

namespace A031359.P16413995973473044547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + 1) + 2 * A318320 (2 * n + 1)

end

end A031359.P16413995973473044547

namespace A031359

/-- `A000010(2*n+1)+2*A318320(2*n+1)` -/
def P16413995973473044547.Spec : Prop :=
  ∀ n, P16413995973473044547.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P7455935992348822507

`A160890(2*n+1)/7`
-/

namespace A031359.P7455935992348822507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160890 (2 * n + 1) : ℚ) / 7

end

end A031359.P7455935992348822507

namespace A031359

/-- `A160890(2*n+1)/7` -/
def P7455935992348822507.Spec : Prop :=
  ∀ n, P7455935992348822507.a n = (A031359 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7455935992348822507.correct : P7455935992348822507.Spec := by
  sequence_tactic Tactics.unfold_references [A031359] [A031359.P7455935992348822507.a, A031359.P2951281356129990427.a] [A001615, A001615.P12078511981713404634.a, A160890, A160890.P9259257314874269544.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := []}

end A031359

/-! ## A031359.P2802694471331607083

`A000203(2*n+1)-A244963(2*n+1)`
-/

namespace A031359.P2802694471331607083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * n + 1) - A244963 (2 * n + 1)

end

end A031359.P2802694471331607083

namespace A031359

/-- `A000203(2*n+1)-A244963(2*n+1)` -/
def P2802694471331607083.Spec : Prop :=
  ∀ n, P2802694471331607083.a n = A031359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2802694471331607083.correct : P2802694471331607083.Spec := by
  sequence_tactic Tactics.unfold_references [A031359] [A031359.P2802694471331607083.a, A031359.P2951281356129990427.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001615, A001615.P12078511981713404634.a, A244963, A244963.P8812478636684031312.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := []}

end A031359

/-! ## A031359.P13518726228046547857

`A323364(2*n+1)-A323363(2*n+1)`
-/

namespace A031359.P13518726228046547857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323364 (2 * n + 1) - A323363 (2 * n + 1)

end

end A031359.P13518726228046547857

namespace A031359

/-- `A323364(2*n+1)-A323363(2*n+1)` -/
def P13518726228046547857.Spec : Prop :=
  ∀ n, P13518726228046547857.a n = A031359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13518726228046547857.correct : P13518726228046547857.Spec := by
  sequence_tactic Tactics.unfold_references [A031359] [A031359.P13518726228046547857.a, A031359.P2951281356129990427.a] [A001615, A001615.P12078511981713404634.a, A323363, A323363.P90347779852001049.a, A323364, A323364.P3739898756084347257.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008836, A008836.P691704047226663751.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A033999, A033999.P17703899380244199787.a] {features := []}

end A031359

/-! ## A031359.P7949743832587385170

`A342915(2*n+1)*A342917(2*n+1)`
-/

namespace A031359.P7949743832587385170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342915 (2 * n + 1) * A342917 (2 * n + 1)

end

end A031359.P7949743832587385170

namespace A031359

/-- `A342915(2*n+1)*A342917(2*n+1)` -/
def P7949743832587385170.Spec : Prop :=
  ∀ n, P7949743832587385170.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P8733877797862681852

`A344695(2*n+1)*A344697(2*n+1)`
-/

namespace A031359.P8733877797862681852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344695 (2 * n + 1) * A344697 (2 * n + 1)

end

end A031359.P8733877797862681852

namespace A031359

/-- `A344695(2*n+1)*A344697(2*n+1)` -/
def P8733877797862681852.Spec : Prop :=
  ∀ n, P8733877797862681852.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P17773229127339244020

`A344753(2*n+1)+A033879(2*n+1)`
-/

namespace A031359.P17773229127339244020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344753 (2 * n + 1) + A033879 (2 * n + 1)

end

end A031359.P17773229127339244020

namespace A031359

/-- `A344753(2*n+1)+A033879(2*n+1)` -/
def P17773229127339244020.Spec : Prop :=
  ∀ n, P17773229127339244020.a n = A031359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17773229127339244020.correct : P17773229127339244020.Spec := by
  sequence_tactic Tactics.unfold_references [A031359] [A031359.P17773229127339244020.a, A031359.P2951281356129990427.a] [A001615, A001615.P12078511981713404634.a, A033879, A033879.P5965131822542929609.a, A344753, A344753.P96052968177767744.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A306927, A306927.P17814691939423950955.a] {features := []}

end A031359

/-! ## A031359.P12351493016496464121

`A065558(Δ[n²])`
-/

namespace A031359.P12351493016496464121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065558 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031359.P12351493016496464121

namespace A031359

/-- `A065558(Δ[n²])` -/
def P12351493016496464121.Spec : Prop :=
  ∀ n, P12351493016496464121.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P17462791598151734976

`A159634(Δ[n²])`
-/

namespace A031359.P17462791598151734976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159634 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031359.P17462791598151734976

namespace A031359

/-- `A159634(Δ[n²])` -/
def P17462791598151734976.Spec : Prop :=
  ∀ n, P17462791598151734976.a n = A031359 (n + 1)

end A031359

/-! ## A031359.P6081738529975882531

`A253629(Δ[n²])`
-/

namespace A031359.P6081738529975882531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253629 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031359.P6081738529975882531

namespace A031359

/-- `A253629(Δ[n²])` -/
def P6081738529975882531.Spec : Prop :=
  ∀ n, P6081738529975882531.a n = A031359 (n + 1)

end A031359

/-!
# A031360: Number of symmetrically inequivalent coincidence rotations of index 2n-1 in lattice D_4.

The programs for A031360, there is no canonical definition to state claims against.
-/

/-! ## A031360.P2971264260761553656

`A031361(Δ[n²])`
-/

namespace A031360.P2971264260761553656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031361 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031360.P2971264260761553656

/-! ## A031360.P71487679373384027

`A031361(2*A005408(n))/2`
-/

namespace A031360.P71487679373384027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031361 (2 * A005408 n).toNat : ℚ) / 2

end

end A031360.P71487679373384027

/-! ## A031360.P10551603991523770445

`A031361(lcm(2, A005408(n)))/2`
-/

namespace A031360.P10551603991523770445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031361 (Int.lcm 2 (A005408 n)) : ℚ) / 2

end

end A031360.P10551603991523770445

/-!
# A031362: Number of coincidence site modules of index 10n+1 with 10-fold symmetry in plane.

The programs for A031362, there is no canonical definition to state claims against.
-/

/-! ## A031362.P12327756206819904585

`A329491(n+1)^p?[A295663(n+1)]`
-/

namespace A031362.P12327756206819904585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295663 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329491 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A031362.P12327756206819904585

/-! ## A031362.P9109774577321084399

`A329491(n+1)²*A294333(A301250(n+1))`
-/

namespace A031362.P9109774577321084399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329491 (n + 1) ^ 2 * A294333 (A301250 (n + 1)).toNat

end

end A031362.P9109774577321084399

/-! ## A031362.P13270220733943813918

`and(A369355(n+1), A378012(n))`
-/

namespace A031362.P13270220733943813918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A369355 (n + 1)) (A378012 n)

end

end A031362.P13270220733943813918

/-! ## A031362.P15682740678919030670

`and(A001394(n), A378012(n))`
-/

namespace A031362.P15682740678919030670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001394 n) (A378012 n)

end

end A031362.P15682740678919030670

/-! ## A031362.P16163419168566105952

`and(A337441(n), A378012(n))`
-/

namespace A031362.P16163419168566105952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A337441 n) (A378012 n)

end

end A031362.P16163419168566105952

/-!
# A031363: Positive numbers of the form x^2 + xy - y^2; or, of the form 5x^2 - y^2.

The programs for A031363, the canonical program `A031363.P1945995109535793114` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031363 has offset 1).

The definition of A031363 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6579 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A031363.P6151873397839292564

`A236331(1+n)/64`
-/

namespace A031363.P6151873397839292564
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236331 (1 + n) : ℚ) / 64

end

end A031363.P6151873397839292564

namespace A031363

/-- `A236331(1+n)/64` -/
def P6151873397839292564.Spec : Prop :=
  ∀ n, P6151873397839292564.a n = (A031363 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6151873397839292564.correct : P6151873397839292564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031363] [A031363.P6151873397839292564.a, A031363.P1945995109535793114.f1, A031363.P1945995109535793114.a] [A035259, A035259.P362125442738094677.f1, A035259.P362125442738094677.f2, A035259.P362125442738094677.a, A035263, A035263.P6825362395192920526.a, A236331, A236331.P7355864695801326223.a, A000035, A000035.P2023072528413494694.a, A001511, A001511.P17146462531039486101.a, A035202, A035202.P10943062038879965690.f1, A035202.P10943062038879965690.a, A006519, A006519.P10435570611646570274.a, A019590, A019590.P14414942524970611003.a, A035187, A035187.P4441846657332739051.a, A001878, A001878.P13516976986806296717.f1, A001878.P13516976986806296717.a, A001899, A001899.P11284131779432279770.f1, A001899.P11284131779432279770.a, A171977, A171977.P14092944863121073856.a, A373335, A373335.P16851351623866250956.a]

end A031363

/-! ## A031363.P1945995109535793114

`filter[A035259(n+1), A035263(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A031363

/-- `filter[A035259(n+1), A035263(#)]` -/
def P1945995109535793114.Spec : Prop :=
  ∀ n, P1945995109535793114.a n = A031363 (n + 1)

theorem P1945995109535793114.correct : P1945995109535793114.Spec := by
  intro n
  simp only [A031363, Nat.add_sub_cancel]

end A031363

/-! ## A031363.P5568617955858890670

`filter[A035259(n+1), A372574(#)]`
-/

namespace A031363.P5568617955858890670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A372574 (f1 j).toNat = 1) n)

end

end A031363.P5568617955858890670

namespace A031363

/-- `filter[A035259(n+1), A372574(#)]` -/
def P5568617955858890670.Spec : Prop :=
  ∀ n, P5568617955858890670.a n = A031363 (n + 1)

end A031363

/-! ## A031363.P5388911300463124990

`filter[A035259(n+1), A373136(#)]`
-/

namespace A031363.P5388911300463124990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373136 (f1 j).toNat = 1) n)

end

end A031363.P5388911300463124990

namespace A031363

/-- `filter[A035259(n+1), A373136(#)]` -/
def P5388911300463124990.Spec : Prop :=
  ∀ n, P5388911300463124990.a n = A031363 (n + 1)

end A031363

/-! ## A031363.P16090535486312562689

`∩[A035259(n+1), A339690(n+1)]`
-/

namespace A031363.P16090535486312562689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031363.P16090535486312562689

namespace A031363

/-- `∩[A035259(n+1), A339690(n+1)]` -/
def P16090535486312562689.Spec : Prop :=
  ∀ n, (P16090535486312562689.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P6659309077959141305

`∩[A035259(n+1), A036668(n+1)]`
-/

namespace A031363.P6659309077959141305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036668 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031363.P6659309077959141305

namespace A031363

/-- `∩[A035259(n+1), A036668(n+1)]` -/
def P6659309077959141305.Spec : Prop :=
  ∀ n, (P6659309077959141305.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P7254280592641857128

`∩[A003159(n+1), A035259(n+1)]`
-/

namespace A031363.P7254280592641857128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031363.P7254280592641857128

namespace A031363

/-- `∩[A003159(n+1), A035259(n+1)]` -/
def P7254280592641857128.Spec : Prop :=
  ∀ n, (P7254280592641857128.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P323252266560058380

`lt[1, A263850(n)]`
-/

namespace A031363.P323252266560058380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263850 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A031363.P323252266560058380

namespace A031363

/-- `lt[1, A263850(n)]` -/
def P323252266560058380.Spec : Prop :=
  ∀ n, (P323252266560058380.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P17347095810462284553

`lt[0, A031364(1+n)]+1`
-/

namespace A031363.P17347095810462284553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031364 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A031363.P17347095810462284553

namespace A031363

/-- `lt[0, A031364(1+n)]+1` -/
def P17347095810462284553.Spec : Prop :=
  ∀ n, (P17347095810462284553.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P14960514395425582529

`lt[0, A078473(n+1)]+1`
-/

namespace A031363.P14960514395425582529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078473 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A031363.P14960514395425582529

namespace A031363

/-- `lt[0, A078473(n+1)]+1` -/
def P14960514395425582529.Spec : Prop :=
  ∀ n, (P14960514395425582529.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P1848149375181875352

`eq[1, gcd(5, A321562(n+1))]+1`
-/

namespace A031363.P1848149375181875352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 5 (A321562 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A031363.P1848149375181875352

namespace A031363

/-- `eq[1, gcd(5, A321562(n+1))]+1` -/
def P1848149375181875352.Spec : Prop :=
  ∀ n, (P1848149375181875352.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P10406691180533739147

`record[gcd(n+1, val(A001157(n+1), 5))]`
-/

namespace A031363.P10406691180533739147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (SequenceMachineLib.valuation (A001157 (n + 1)).toNat 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031363.P10406691180533739147

namespace A031363

/-- `record[gcd(n+1, val(A001157(n+1), 5))]` -/
def P10406691180533739147.Spec : Prop :=
  ∀ n, (P10406691180533739147.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P18086244740546130055

`record[n%(A035187(n+1)+n)+1]`
-/

namespace A031363.P18086244740546130055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A035187 (n + 1) + (n : ℤ)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031363.P18086244740546130055

namespace A031363

/-- `record[n%(A035187(n+1)+n)+1]` -/
def P18086244740546130055.Spec : Prop :=
  ∀ n, P18086244740546130055.a n = A031363 (n + 1)

end A031363

/-! ## A031363.P12189962777832957591

`eq[2, A085192(a(A035187(n)))]` with `a(0)=3, a(1)=2`
-/

namespace A031363.P12189962777832957591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f2 =>
  A085192 (f2 (A035187 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031363.P12189962777832957591

namespace A031363

/-- `eq[2, A085192(a(A035187(n)))]` -/
def P12189962777832957591.Spec : Prop :=
  ∀ n, (P12189962777832957591.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P8994930776492777716

`eq[2, A091918(a(A035187(n))²)]` with `a(0)=3, a(1)=2`
-/

namespace A031363.P8994930776492777716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f2 =>
  A091918 (f2 (A035187 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031363.P8994930776492777716

namespace A031363

/-- `eq[2, A091918(a(A035187(n))²)]` -/
def P8994930776492777716.Spec : Prop :=
  ∀ n, (P8994930776492777716.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P12315285711438855636

`eq[2, A132749(a(A035187(n))²)]` with `a(0)=3, a(1)=2`
-/

namespace A031363.P12315285711438855636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f2 =>
  A132749 (f2 (A035187 n).toNat ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A031363.P12315285711438855636

namespace A031363

/-- `eq[2, A132749(a(A035187(n))²)]` -/
def P12315285711438855636.Spec : Prop :=
  ∀ n, (P12315285711438855636.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P1361940859196356638

`eq[1, char[A281385(n+1)]]`
-/

namespace A031363.P1361940859196356638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281385 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031363.P1361940859196356638

namespace A031363

/-- `eq[1, char[A281385(n+1)]]` -/
def P1361940859196356638.Spec : Prop :=
  ∀ n, (P1361940859196356638.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P6566459598486601485

`lt[0, char[A022344(n)]]`
-/

namespace A031363.P6566459598486601485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022344 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A031363.P6566459598486601485

namespace A031363

/-- `lt[0, char[A022344(n)]]` -/
def P6566459598486601485.Spec : Prop :=
  ∀ n, (P6566459598486601485.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P11375393243999931152

`eq[1, char[(n+1)²%A001950(n+1)+n]]`
-/

namespace A031363.P11375393243999931152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1) ^ 2 : ℤ) (A001950 (n + 1)) + (n : ℤ)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031363.P11375393243999931152

namespace A031363

/-- `eq[1, char[(n+1)²%A001950(n+1)+n]]` -/
def P11375393243999931152.Spec : Prop :=
  ∀ n, (P11375393243999931152.a n : ℤ) = A031363 (n + 1)

end A031363

/-! ## A031363.P625802270034731030

`eq[1, char[A035337(n)²%A035339(n)]]`
-/

namespace A031363.P625802270034731030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A035337 n ^ 2) (A035339 n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A031363.P625802270034731030

namespace A031363

/-- `eq[1, char[A035337(n)²%A035339(n)]]` -/
def P625802270034731030.Spec : Prop :=
  ∀ n, (P625802270034731030.a n : ℤ) = A031363 (n + 1)

end A031363

/-!
# A031364: Number of coincidence site modules of index 10n+1 in an icosahedral module.

The programs for A031364, there is no canonical definition to state claims against.
-/

/-! ## A031364.P12388010166060706020

`A000196(A035202(n+1)*A331143(n+1))`
-/

namespace A031364.P12388010166060706020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A035202 (n + 1) * A331143 (n + 1)).toNat

end

end A031364.P12388010166060706020

/-! ## A031364.P3176434284235718715

`and(A078473(n+1), A078477(A080535(n)))`
-/

namespace A031364.P3176434284235718715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A078473 (n + 1)) (A078477 (A080535 n).toNat)

end

end A031364.P3176434284235718715

/-! ## A031364.P12474575124780212786

`A078473(n+1)-A016389(A119502(n))`
-/

namespace A031364.P12474575124780212786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078473 (n + 1) - A016389 (A119502 n).toNat

end

end A031364.P12474575124780212786

/-! ## A031364.P6011600143601862005

`A000005(A328965(n))*A035187(n+1)`
-/

namespace A031364.P6011600143601862005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A328965 n).toNat * A035187 (n + 1)

end

end A031364.P6011600143601862005

/-!
# A031366: Number of symmetrically inequivalent coincidence rotations of icosian ring of index n.

The programs for A031366, there is no canonical definition to state claims against.
-/

/-! ## A031366.P7020217333410069132

`A331143(A043316(n+1))`
-/

namespace A031366.P7020217333410069132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331143 (A043316 (n + 1)).toNat

end

end A031366.P7020217333410069132

/-! ## A031366.P3407541898895364989

`A331143(A381225(n))`
-/

namespace A031366.P3407541898895364989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331143 (A381225 n).toNat

end

end A031366.P3407541898895364989

/-!
# A031367: Inflation orbit counts.

The programs for A031367, the canonical program `A031367.P15709645054624701543` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031367 has offset 1).

The definition of A031367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A031367.P15709645054624701543

`(n+1)*A060280(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A031367

/-- `(n+1)*A060280(n+1)` -/
def P15709645054624701543.Spec : Prop :=
  ∀ n, P15709645054624701543.a n = A031367 (n + 1)

theorem P15709645054624701543.correct : P15709645054624701543.Spec := by
  intro n
  simp only [A031367, Nat.add_sub_cancel]

end A031367

/-! ## A031367.P15192093694195053169

`(n+1)*(A006206(n+1)-char[1])`
-/

namespace A031367.P15192093694195053169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A006206 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A031367.P15192093694195053169

namespace A031367

/-- `(n+1)*(A006206(n+1)-char[1])` -/
def P15192093694195053169.Spec : Prop :=
  ∀ n, P15192093694195053169.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P9555796660129621230

`(n+1)*A006206(n+1)*A060576(n)`
-/

namespace A031367.P9555796660129621230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A006206 (n + 1) * A060576 n)

end

end A031367.P9555796660129621230

namespace A031367

/-- `(n+1)*A006206(n+1)*A060576(n)` -/
def P9555796660129621230.Spec : Prop :=
  ∀ n, P9555796660129621230.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P16329736117777468230

`A006206(1+n)%A000032(n)*(n+1)`
-/

namespace A031367.P16329736117777468230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006206 (1 + n)) (A000032 n) * (n + 1 : ℤ)

end

end A031367.P16329736117777468230

namespace A031367

/-- `A006206(1+n)%A000032(n)*(n+1)` -/
def P16329736117777468230.Spec : Prop :=
  ∀ n, P16329736117777468230.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P12138915966007724877

`(n+1)*lcm(A006206(n+1), A134323(n+1))`
-/

namespace A031367.P12138915966007724877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.lcm (A006206 (n + 1)) (A134323 (n + 1))

end

end A031367.P12138915966007724877

namespace A031367

/-- `(n+1)*lcm(A006206(n+1), A134323(n+1))` -/
def P12138915966007724877.Spec : Prop :=
  ∀ n, (P12138915966007724877.a n : ℤ) = A031367 (n + 1)

end A031367

/-! ## A031367.P6866955607067243024

`∑{d}[n+1, A008683((n+1)/#)*A001350(#)]`
-/

namespace A031367.P6866955607067243024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A001350 d

end

end A031367.P6866955607067243024

namespace A031367

/-- `∑{d}[n+1, A008683((n+1)/#)*A001350(#)]` -/
def P6866955607067243024.Spec : Prop :=
  ∀ n, P6866955607067243024.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P3744138393552499448

`∑{d}[n+1, A008683((n+1)/#)*(A000032(#)-1-(-1)^#)]`
-/

namespace A031367.P3744138393552499448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * (A000032 d - 1 - (-1) ^ d)

end

end A031367.P3744138393552499448

namespace A031367

/-- `∑{d}[n+1, A008683((n+1)/#)*(A000032(#)-1-(-1)^#)]` -/
def P3744138393552499448.Spec : Prop :=
  ∀ n, P3744138393552499448.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P13677715140708278542

`A060280(A110514(2*n))*A110514(2*n)`
-/

namespace A031367.P13677715140708278542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060280 (A110514 (2 * n)).toNat * A110514 (2 * n)

end

end A031367.P13677715140708278542

namespace A031367

/-- `A060280(A110514(2*n))*A110514(2*n)` -/
def P13677715140708278542.Spec : Prop :=
  ∀ n, P13677715140708278542.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P4064331829267400212

`A060280(A131732(2*n))*A131732(2*n)`
-/

namespace A031367.P4064331829267400212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060280 (A131732 (2 * n)).toNat * A131732 (2 * n)

end

end A031367.P4064331829267400212

namespace A031367

/-- `A060280(A131732(2*n))*A131732(2*n)` -/
def P4064331829267400212.Spec : Prop :=
  ∀ n, P4064331829267400212.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P8871217384478031065

`(n+1)*and(A006206(n+1), A052549(n))`
-/

namespace A031367.P8871217384478031065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.land (A006206 (n + 1)) (A052549 n)

end

end A031367.P8871217384478031065

namespace A031367

/-- `(n+1)*and(A006206(n+1), A052549(n))` -/
def P8871217384478031065.Spec : Prop :=
  ∀ n, P8871217384478031065.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P17567061658036449735

`(n+1)*and(A006206(n+1), A047859(n))`
-/

namespace A031367.P17567061658036449735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.land (A006206 (n + 1)) (A047859 n)

end

end A031367.P17567061658036449735

namespace A031367

/-- `(n+1)*and(A006206(n+1), A047859(n))` -/
def P17567061658036449735.Spec : Prop :=
  ∀ n, P17567061658036449735.a n = A031367 (n + 1)

end A031367

/-! ## A031367.P632215322382565805

`(n+1)*A348422(∑[n]+1)`
-/

namespace A031367.P632215322382565805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A348422 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A031367.P632215322382565805

namespace A031367

/-- `(n+1)*A348422(∑[n]+1)` -/
def P632215322382565805.Spec : Prop :=
  ∀ n, P632215322382565805.a n = A031367 (n + 1)

end A031367

/-!
# A031368: Odd-indexed primes: a(n) = prime(2n-1).

The programs for A031368, the canonical program `A031368.P13740709942306963407` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031368 has offset 1).

The definition of A031368 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(2*n+1)` (program `A031368.P13740709942306963407`, by `A031368.P13740709942306963407.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031368.P3529547152887844414

`A219603(n+1)/A000040(n+1)`
-/

namespace A031368.P3529547152887844414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219603 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A031368.P3529547152887844414

namespace A031368

/-- `A219603(n+1)/A000040(n+1)` -/
def P3529547152887844414.Spec : Prop :=
  ∀ n, P3529547152887844414.a n = (A031368 (n + 1) : ℚ)

end A031368

/-! ## A031368.P13740709942306963407

`A000040(2*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031368

/-- `A000040(2*n+1)` -/
def P13740709942306963407.Spec : Prop :=
  ∀ n, P13740709942306963407.a n = A031368 (n + 1)

theorem P13740709942306963407.correct : P13740709942306963407.Spec := by
  intro n
  simp only [A031368, Nat.add_sub_cancel]

end A031368

/-! ## A031368.P14889722970412698262

`A000040(2*(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031368.P14889722970412698262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * (n + 1) - 1)

end

end A031368.P14889722970412698262

namespace A031368

/-- `A000040(2*(n+1)-1)` -/
def P14889722970412698262.Spec : Prop :=
  ∀ n, P14889722970412698262.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14889722970412698262.correct : P14889722970412698262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P14889722970412698262.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031368

/-! ## A031368.P12524562229868360695

`A001748(2*n+1)/3`
-/

namespace A031368.P12524562229868360695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (2 * n + 1) : ℚ) / 3

end

end A031368.P12524562229868360695

namespace A031368

/-- `A001748(2*n+1)/3` -/
def P12524562229868360695.Spec : Prop :=
  ∀ n, P12524562229868360695.a n = (A031368 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12524562229868360695.correct : P12524562229868360695.Spec := by
  sequence_tactic Tactics.unfold_references [A031368] [A031368.P12524562229868360695.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031368

/-! ## A031368.P8788639652936612682

`A001749(2*n+1)/4`
-/

namespace A031368.P8788639652936612682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (2 * n + 1) : ℚ) / 4

end

end A031368.P8788639652936612682

namespace A031368

/-- `A001749(2*n+1)/4` -/
def P8788639652936612682.Spec : Prop :=
  ∀ n, P8788639652936612682.a n = (A031368 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8788639652936612682.correct : P8788639652936612682.Spec := by
  sequence_tactic Tactics.unfold_references [A031368] [A031368.P8788639652936612682.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a] {features := []}

end A031368

/-! ## A031368.P12690809390862955640

`A109723(n)-A109722(n)`
-/

namespace A031368.P12690809390862955640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n - A109722 n

end

end A031368.P12690809390862955640

namespace A031368

/-- `A109723(n)-A109722(n)` -/
def P12690809390862955640.Spec : Prop :=
  ∀ n, P12690809390862955640.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12690809390862955640.correct : P12690809390862955640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P12690809390862955640.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A109722, A109722.P10188503146465590831.a, A109723, A109723.P9563710613651025040.a, A007504, A007504.P14310834286015847203.a, A014284, A014284.P18183547548072881472.a]

end A031368

/-! ## A031368.P12705426705939949881

`A135275(n+1)+A088680(n+1)`
-/

namespace A031368.P12705426705939949881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135275 (n + 1) + A088680 (n + 1)

end

end A031368.P12705426705939949881

namespace A031368

/-- `A135275(n+1)+A088680(n+1)` -/
def P12705426705939949881.Spec : Prop :=
  ∀ n, P12705426705939949881.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12705426705939949881.correct : P12705426705939949881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P12705426705939949881.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A088680, A088680.P2200563258996376312.a, A135275, A135275.P16862639582719451523.a]

end A031368

/-! ## A031368.P18256871089129484270

`A031215(n+1)-A078584(n+1)`
-/

namespace A031368.P18256871089129484270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1) - A078584 (n + 1)

end

end A031368.P18256871089129484270

namespace A031368

/-- `A031215(n+1)-A078584(n+1)` -/
def P18256871089129484270.Spec : Prop :=
  ∀ n, P18256871089129484270.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18256871089129484270.correct : P18256871089129484270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P18256871089129484270.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A078584, A078584.P9091488304949966444.a]

end A031368

/-! ## A031368.P4754235840854348500

`A100479(n+1)-A031215(n+1)`
-/

namespace A031368.P4754235840854348500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100479 (n + 1) - A031215 (n + 1)

end

end A031368.P4754235840854348500

namespace A031368

/-- `A100479(n+1)-A031215(n+1)` -/
def P4754235840854348500.Spec : Prop :=
  ∀ n, P4754235840854348500.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4754235840854348500.correct : P4754235840854348500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P4754235840854348500.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A100479, A100479.P2671842593850112912.a]

end A031368

/-! ## A031368.P12745987225219388343

`A092163(n+1)-A135274(n+1)`
-/

namespace A031368.P12745987225219388343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092163 (n + 1) - A135274 (n + 1)

end

end A031368.P12745987225219388343

namespace A031368

/-- `A092163(n+1)-A135274(n+1)` -/
def P12745987225219388343.Spec : Prop :=
  ∀ n, P12745987225219388343.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12745987225219388343.correct : P12745987225219388343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P12745987225219388343.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A092163, A092163.P2119975698864424644.a, A135274, A135274.P7919152232479587774.a]

end A031368

/-! ## A031368.P14484930133070165988

`A135277(n+1)-A092163(n+1)`
-/

namespace A031368.P14484930133070165988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135277 (n + 1) - A092163 (n + 1)

end

end A031368.P14484930133070165988

namespace A031368

/-- `A135277(n+1)-A092163(n+1)` -/
def P14484930133070165988.Spec : Prop :=
  ∀ n, P14484930133070165988.a n = A031368 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14484930133070165988.correct : P14484930133070165988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031368] [A031368.P14484930133070165988.a, A031368.P13740709942306963407.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A092163, A092163.P2119975698864424644.a, A135277, A135277.P16978678375135393666.a]

end A031368

/-! ## A031368.P4151171213380132981

`A089581(n+1)/A031215(n+1)`
-/

namespace A031368.P4151171213380132981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089581 (n + 1) : ℚ) / (A031215 (n + 1) : ℚ)

end

end A031368.P4151171213380132981

namespace A031368

/-- `A089581(n+1)/A031215(n+1)` -/
def P4151171213380132981.Spec : Prop :=
  ∀ n, P4151171213380132981.a n = (A031368 (n + 1) : ℚ)

end A031368

/-! ## A031368.P339961994833765192

`A007797(n+1)%A031215(n+1)`
-/

namespace A031368.P339961994833765192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007797 (n + 1)) (A031215 (n + 1))

end

end A031368.P339961994833765192

namespace A031368

/-- `A007797(n+1)%A031215(n+1)` -/
def P339961994833765192.Spec : Prop :=
  ∀ n, P339961994833765192.a n = A031368 (n + 1)

end A031368

/-! ## A031368.P1130470725838711374

`gcd(A089581(n+1), A219603(n+1))`
-/

namespace A031368.P1130470725838711374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A089581 (n + 1)) (A219603 (n + 1))

end

end A031368.P1130470725838711374

namespace A031368

/-- `gcd(A089581(n+1), A219603(n+1))` -/
def P1130470725838711374.Spec : Prop :=
  ∀ n, (P1130470725838711374.a n : ℤ) = A031368 (n + 1)

end A031368

/-! ## A031368.P16605933475419510332

`p?[A324812(n+1)]`
-/

namespace A031368.P16605933475419510332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031368.P16605933475419510332

namespace A031368

/-- `p?[A324812(n+1)]` -/
def P16605933475419510332.Spec : Prop :=
  ∀ n, P16605933475419510332.a n = A031368 (n + 1)

end A031368

/-! ## A031368.P12595444321463751221

`A156037(2*n+1)+1`
-/

namespace A031368.P12595444321463751221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (2 * n + 1) + 1

end

end A031368.P12595444321463751221

namespace A031368

/-- `A156037(2*n+1)+1` -/
def P12595444321463751221.Spec : Prop :=
  ∀ n, P12595444321463751221.a n = A031368 (n + 1)

end A031368

/-! ## A031368.P13357764823151172951

`p?[p?[2*n+1]-char[2*n]]`
-/

namespace A031368.P13357764823151172951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A031368.P13357764823151172951

namespace A031368

/-- `p?[p?[2*n+1]-char[2*n]]` -/
def P13357764823151172951.Spec : Prop :=
  ∀ n, P13357764823151172951.a n = A031368 (n + 1)

end A031368

/-! ## A031368.P4726503819315496003

`p?[xor(p?[2*n+1], char[2*n])]`
-/

namespace A031368.P4726503819315496003
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)) (if ∃ j, f3 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031368.P4726503819315496003

namespace A031368

/-- `p?[xor(p?[2*n+1], char[2*n])]` -/
def P4726503819315496003.Spec : Prop :=
  ∀ n, (P4726503819315496003.a n : ℤ) = A031368 (n + 1)

end A031368

/-! ## A031368.P8405399099794761066

`A045344(A004277(n))`
-/

namespace A031368.P8405399099794761066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A004277 n).toNat

end

end A031368.P8405399099794761066

namespace A031368

/-- `A045344(A004277(n))` -/
def P8405399099794761066.Spec : Prop :=
  ∀ n, P8405399099794761066.a n = A031368 (n + 1)

end A031368

/-! ## A031368.P11843212621770630478

`A213642(Δ[n²])`
-/

namespace A031368.P11843212621770630478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031368.P11843212621770630478

namespace A031368

/-- `A213642(Δ[n²])` -/
def P11843212621770630478.Spec : Prop :=
  ∀ n, P11843212621770630478.a n = A031368 (n + 1)

end A031368

/-!
# A031369: a(n) = prime(3n-1).

The programs for A031369, the canonical program `A031369.P7838803522888195590` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031369 has offset 1).

The definition of A031369 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(3*(n+1)-1)` (program `A031369.P7838803522888195590`, by `A031369.P7838803522888195590.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031369.P7838803522888195590

`A000040(3*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031369

/-- `A000040(3*(n+1)-1)` -/
def P7838803522888195590.Spec : Prop :=
  ∀ n, P7838803522888195590.a n = A031369 (n + 1)

theorem P7838803522888195590.correct : P7838803522888195590.Spec := by
  intro n
  simp only [A031369, Nat.add_sub_cancel]

end A031369

/-! ## A031369.P4790533930488143348

`A247665(A248387(3*n+2))`
-/

namespace A031369.P4790533930488143348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247665 (A248387 (3 * n + 2)).toNat

end

end A031369.P4790533930488143348

namespace A031369

/-- `A247665(A248387(3*n+2))` -/
def P4790533930488143348.Spec : Prop :=
  ∀ n, P4790533930488143348.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P15835619253201267633

`∪[A031372(n+1), A031393(n+1)]`
-/

namespace A031369.P15835619253201267633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031393 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031369.P15835619253201267633

namespace A031369

/-- `∪[A031372(n+1), A031393(n+1)]` -/
def P15835619253201267633.Spec : Prop :=
  ∀ n, (P15835619253201267633.a n : ℤ) = A031369 (n + 1)

end A031369

/-! ## A031369.P11457473552324676495

`max(A091735(n+1), A091738(n+1))`
-/

namespace A031369.P11457473552324676495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A091735 (n + 1)) (A091738 (n + 1))

end

end A031369.P11457473552324676495

namespace A031369

/-- `max(A091735(n+1), A091738(n+1))` -/
def P11457473552324676495.Spec : Prop :=
  ∀ n, P11457473552324676495.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P13637420023791315275

`A007504(3*n+2)-A007504(3*n+1)`
-/

namespace A031369.P13637420023791315275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (3 * n + 2) - A007504 (3 * n + 1)

end

end A031369.P13637420023791315275

namespace A031369

/-- `A007504(3*n+2)-A007504(3*n+1)` -/
def P13637420023791315275.Spec : Prop :=
  ∀ n, P13637420023791315275.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P4071911669952117213

`A008347(3*n+1)+A008347(A016789(n))`
-/

namespace A031369.P4071911669952117213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (3 * n + 1) + A008347 (A016789 n).toNat

end

end A031369.P4071911669952117213

namespace A031369

/-- `A008347(3*n+1)+A008347(A016789(n))` -/
def P4071911669952117213.Spec : Prop :=
  ∀ n, P4071911669952117213.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P11127550677732254982

`A055670(3*n+2)-1`
-/

namespace A031369.P11127550677732254982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (3 * n + 2) - 1

end

end A031369.P11127550677732254982

namespace A031369

/-- `A055670(3*n+2)-1` -/
def P11127550677732254982.Spec : Prop :=
  ∀ n, P11127550677732254982.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P6921550845269697214

`A001748(3*n+2)/3`
-/

namespace A031369.P6921550845269697214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (3 * n + 2) : ℚ) / 3

end

end A031369.P6921550845269697214

namespace A031369

/-- `A001748(3*n+2)/3` -/
def P6921550845269697214.Spec : Prop :=
  ∀ n, P6921550845269697214.a n = (A031369 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6921550845269697214.correct : P6921550845269697214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031369] [A031369.P6921550845269697214.a, A031369.P7838803522888195590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031369

/-! ## A031369.P4720246091769913519

`A001749(3*n+2)/4`
-/

namespace A031369.P4720246091769913519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (3 * n + 2) : ℚ) / 4

end

end A031369.P4720246091769913519

namespace A031369

/-- `A001749(3*n+2)/4` -/
def P4720246091769913519.Spec : Prop :=
  ∀ n, P4720246091769913519.a n = (A031369 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4720246091769913519.correct : P4720246091769913519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031369] [A031369.P4720246091769913519.a, A031369.P7838803522888195590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a]

end A031369

/-! ## A031369.P17372480411654650228

`A065091(1+3*n)`
-/

namespace A031369.P17372480411654650228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 3 * n)

end

end A031369.P17372480411654650228

namespace A031369

/-- `A065091(1+3*n)` -/
def P17372480411654650228.Spec : Prop :=
  ∀ n, P17372480411654650228.a n = A031369 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17372480411654650228.correct : P17372480411654650228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031369] [A031369.P17372480411654650228.a, A031369.P7838803522888195590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031369

/-! ## A031369.P9025760404032732882

`A048974(3*n+1)-2`
-/

namespace A031369.P9025760404032732882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048974 (3 * n + 1) - 2

end

end A031369.P9025760404032732882

namespace A031369

/-- `A048974(3*n+1)-2` -/
def P9025760404032732882.Spec : Prop :=
  ∀ n, P9025760404032732882.a n = A031369 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9025760404032732882.correct : P9025760404032732882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031369] [A031369.P9025760404032732882.a, A031369.P7838803522888195590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A048974, A048974.P12620924037349992420.a, A065091, A065091.P6971844946592549357.a]

end A031369

/-! ## A031369.P13805656551743594321

`or(1, A045319(3*n+1))`
-/

namespace A031369.P13805656551743594321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A045319 (3 * n + 1))

end

end A031369.P13805656551743594321

namespace A031369

/-- `or(1, A045319(3*n+1))` -/
def P13805656551743594321.Spec : Prop :=
  ∀ n, P13805656551743594321.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P12589168105815616942

`A004139(A008486(n))`
-/

namespace A031369.P12589168105815616942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008486 n).toNat

end

end A031369.P12589168105815616942

namespace A031369

/-- `A004139(A008486(n))` -/
def P12589168105815616942.Spec : Prop :=
  ∀ n, P12589168105815616942.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P5962614795217389296

`A045319(A008486(n)+1)`
-/

namespace A031369.P5962614795217389296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008486 n + 1).toNat

end

end A031369.P5962614795217389296

namespace A031369

/-- `A045319(A008486(n)+1)` -/
def P5962614795217389296.Spec : Prop :=
  ∀ n, P5962614795217389296.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P16098227421835436410

`A008578(3*(1+n))`
-/

namespace A031369.P16098227421835436410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 * (1 + n))

end

end A031369.P16098227421835436410

namespace A031369

/-- `A008578(3*(1+n))` -/
def P16098227421835436410.Spec : Prop :=
  ∀ n, P16098227421835436410.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P16247574491005608601

`A182986(3*(n+1))`
-/

namespace A031369.P16247574491005608601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (3 * (n + 1))

end

end A031369.P16247574491005608601

namespace A031369

/-- `A182986(3*(n+1))` -/
def P16247574491005608601.Spec : Prop :=
  ∀ n, P16247574491005608601.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P872847086159723044

`A006005(2+3*n)`
-/

namespace A031369.P872847086159723044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 + 3 * n)

end

end A031369.P872847086159723044

namespace A031369

/-- `A006005(2+3*n)` -/
def P872847086159723044.Spec : Prop :=
  ∀ n, P872847086159723044.a n = A031369 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P872847086159723044.correct : P872847086159723044.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031369] [A031369.P872847086159723044.a, A031369.P7838803522888195590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031369

/-! ## A031369.P17453236254492462579

`A161847(3*n+2)`
-/

namespace A031369.P17453236254492462579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (3 * n + 2)

end

end A031369.P17453236254492462579

namespace A031369

/-- `A161847(3*n+2)` -/
def P17453236254492462579.Spec : Prop :=
  ∀ n, P17453236254492462579.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P1308237255764956543

`A318871(3*n+2)`
-/

namespace A031369.P1308237255764956543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (3 * n + 2)

end

end A031369.P1308237255764956543

namespace A031369

/-- `A318871(3*n+2)` -/
def P1308237255764956543.Spec : Prop :=
  ∀ n, P1308237255764956543.a n = A031369 (n + 1)

end A031369

/-! ## A031369.P8715584605762605736

`A330225(3*n+2)`
-/

namespace A031369.P8715584605762605736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (3 * n + 2)

end

end A031369.P8715584605762605736

namespace A031369

/-- `A330225(3*n+2)` -/
def P8715584605762605736.Spec : Prop :=
  ∀ n, P8715584605762605736.a n = A031369 (n + 1)

end A031369

/-!
# A031370: a(n) = prime(4n-1).

The programs for A031370, the canonical program `A031370.P11220492069330290192` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031370 has offset 1).

The definition of A031370 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(4*(n+1)-1)` (program `A031370.P11220492069330290192`, by `A031370.P11220492069330290192.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031370.P11220492069330290192

`A000040(4*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031370

/-- `A000040(4*(n+1)-1)` -/
def P11220492069330290192.Spec : Prop :=
  ∀ n, P11220492069330290192.a n = A031370 (n + 1)

theorem P11220492069330290192.correct : P11220492069330290192.Spec := by
  intro n
  simp only [A031370, Nat.add_sub_cancel]

end A031370

/-! ## A031370.P2626228354564712356

`∪[A031374(n+1), A031908(n+1)]`
-/

namespace A031370.P2626228354564712356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031908 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031370.P2626228354564712356

namespace A031370

/-- `∪[A031374(n+1), A031908(n+1)]` -/
def P2626228354564712356.Spec : Prop :=
  ∀ n, (P2626228354564712356.a n : ℤ) = A031370 (n + 1)

end A031370

/-! ## A031370.P9115598881235146625

`A060192(Δ[n²])`
-/

namespace A031370.P9115598881235146625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031370.P9115598881235146625

namespace A031370

/-- `A060192(Δ[n²])` -/
def P9115598881235146625.Spec : Prop :=
  ∀ n, P9115598881235146625.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P16787721119484309318

`A031368(2*(1+n))`
-/

namespace A031370.P16787721119484309318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (2 * (1 + n))

end

end A031370.P16787721119484309318

namespace A031370

/-- `A031368(2*(1+n))` -/
def P16787721119484309318.Spec : Prop :=
  ∀ n, P16787721119484309318.a n = A031370 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16787721119484309318.correct : P16787721119484309318.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031370] [A031370.P16787721119484309318.a, A031370.P11220492069330290192.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031370

/-! ## A031370.P16872373349052252290

`∩[A031368(n+1), A060192(n)]`
-/

namespace A031370.P16872373349052252290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031370.P16872373349052252290

namespace A031370

/-- `∩[A031368(n+1), A060192(n)]` -/
def P16872373349052252290.Spec : Prop :=
  ∀ n, (P16872373349052252290.a n : ℤ) = A031370 (n + 1)

end A031370

/-! ## A031370.P15993094932759464060

`∩[A324812(n+1), A060192(n)]`
-/

namespace A031370.P15993094932759464060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031370.P15993094932759464060

namespace A031370

/-- `∩[A324812(n+1), A060192(n)]` -/
def P15993094932759464060.Spec : Prop :=
  ∀ n, (P15993094932759464060.a n : ℤ) = A031370 (n + 1)

end A031370

/-! ## A031370.P5091296558501250839

`∩[A060192(n), A352143(n+1)]`
-/

namespace A031370.P5091296558501250839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031370.P5091296558501250839

namespace A031370

/-- `∩[A060192(n), A352143(n+1)]` -/
def P5091296558501250839.Spec : Prop :=
  ∀ n, (P5091296558501250839.a n : ℤ) = A031370 (n + 1)

end A031370

/-! ## A031370.P6904494360243660198

`A108719(A008574(n))`
-/

namespace A031370.P6904494360243660198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008574 n).toNat

end

end A031370.P6904494360243660198

namespace A031370

/-- `A108719(A008574(n))` -/
def P6904494360243660198.Spec : Prop :=
  ∀ n, P6904494360243660198.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P16220845029943482111

`A000040(record[xor(3, n)])`
-/

namespace A031370.P16220845029943482111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031370.P16220845029943482111

namespace A031370

/-- `A000040(record[xor(3, n)])` -/
def P16220845029943482111.Spec : Prop :=
  ∀ n, P16220845029943482111.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P11976851729306438176

`A008578(4*(1+n))`
-/

namespace A031370.P11976851729306438176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (4 * (1 + n))

end

end A031370.P11976851729306438176

namespace A031370

/-- `A008578(4*(1+n))` -/
def P11976851729306438176.Spec : Prop :=
  ∀ n, P11976851729306438176.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P4290519055035905540

`A171525(4*(n+1))`
-/

namespace A031370.P4290519055035905540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (4 * (n + 1))

end

end A031370.P4290519055035905540

namespace A031370

/-- `A171525(4*(n+1))` -/
def P4290519055035905540.Spec : Prop :=
  ∀ n, P4290519055035905540.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P1792058136880150662

`A175787(4*(n+1))`
-/

namespace A031370.P1792058136880150662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (4 * (n + 1))

end

end A031370.P1792058136880150662

namespace A031370

/-- `A175787(4*(n+1))` -/
def P1792058136880150662.Spec : Prop :=
  ∀ n, P1792058136880150662.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P12265127538164835053

`A182986(4*(n+1))`
-/

namespace A031370.P12265127538164835053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (4 * (n + 1))

end

end A031370.P12265127538164835053

namespace A031370

/-- `A182986(4*(n+1))` -/
def P12265127538164835053.Spec : Prop :=
  ∀ n, P12265127538164835053.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P6278603736380797635

`A045344(4*n+2)`
-/

namespace A031370.P6278603736380797635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (4 * n + 2)

end

end A031370.P6278603736380797635

namespace A031370

/-- `A045344(4*n+2)` -/
def P6278603736380797635.Spec : Prop :=
  ∀ n, P6278603736380797635.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P15071744995981286606

`A065091(4*n+2)`
-/

namespace A031370.P15071744995981286606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (4 * n + 2)

end

end A031370.P15071744995981286606

namespace A031370

/-- `A065091(4*n+2)` -/
def P15071744995981286606.Spec : Prop :=
  ∀ n, P15071744995981286606.a n = A031370 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15071744995981286606.correct : P15071744995981286606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031370] [A031370.P15071744995981286606.a, A031370.P11220492069330290192.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031370

/-! ## A031370.P10344901630052201043

`A140475(4*n+2)`
-/

namespace A031370.P10344901630052201043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (4 * n + 2)

end

end A031370.P10344901630052201043

namespace A031370

/-- `A140475(4*n+2)` -/
def P10344901630052201043.Spec : Prop :=
  ∀ n, P10344901630052201043.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P4668386819044997417

`A093515(8*n+4)`
-/

namespace A031370.P4668386819044997417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (8 * n + 4)

end

end A031370.P4668386819044997417

namespace A031370

/-- `A093515(8*n+4)` -/
def P4668386819044997417.Spec : Prop :=
  ∀ n, P4668386819044997417.a n = A031370 (n + 1)

end A031370

/-! ## A031370.P11318987163455896579

`sqrt(A280076(4*(n+1)))`
-/

namespace A031370.P11318987163455896579
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A280076 (4 * (n + 1)) : ℝ)

end

end A031370.P11318987163455896579

namespace A031370

/-- `sqrt(A280076(4*(n+1)))` -/
def P11318987163455896579.Spec : Prop :=
  ∀ n, P11318987163455896579.a n = (A031370 (n + 1) : ℝ)

end A031370

/-! ## A031370.P7555615375252353610

`A006005(3*(n+1)+n)`
-/

namespace A031370.P7555615375252353610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (3 * (n + 1) + n)

end

end A031370.P7555615375252353610

namespace A031370

/-- `A006005(3*(n+1)+n)` -/
def P7555615375252353610.Spec : Prop :=
  ∀ n, P7555615375252353610.a n = A031370 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7555615375252353610.correct : P7555615375252353610.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031370] [A031370.P7555615375252353610.a, A031370.P11220492069330290192.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031370

/-! ## A031370.P13477613914735069128

`A171577(3*(n+1)+n)`
-/

namespace A031370.P13477613914735069128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (3 * (n + 1) + n)

end

end A031370.P13477613914735069128

namespace A031370

/-- `A171577(3*(n+1)+n)` -/
def P13477613914735069128.Spec : Prop :=
  ∀ n, P13477613914735069128.a n = A031370 (n + 1)

end A031370

/-!
# A031371: a(n) = prime(5n-1).

The programs for A031371, the canonical program `A031371.P523496209099209207` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031371 has offset 1).

The definition of A031371 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(5*(n+1)-1)` (program `A031371.P523496209099209207`, by `A031371.P523496209099209207.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031371.P523496209099209207

`A000040(5*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031371

/-- `A000040(5*(n+1)-1)` -/
def P523496209099209207.Spec : Prop :=
  ∀ n, P523496209099209207.a n = A031371 (n + 1)

theorem P523496209099209207.correct : P523496209099209207.Spec := by
  intro n
  simp only [A031371, Nat.add_sub_cancel]

end A031371

/-! ## A031371.P13001049561363545808

`∪[A031376(n+1), A031914(n+1)]`
-/

namespace A031371.P13001049561363545808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031371.P13001049561363545808

namespace A031371

/-- `∪[A031376(n+1), A031914(n+1)]` -/
def P13001049561363545808.Spec : Prop :=
  ∀ n, (P13001049561363545808.a n : ℤ) = A031371 (n + 1)

end A031371

/-! ## A031371.P2028835058454881065

`A008578(5*(1+n))`
-/

namespace A031371.P2028835058454881065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (5 * (1 + n))

end

end A031371.P2028835058454881065

namespace A031371

/-- `A008578(5*(1+n))` -/
def P2028835058454881065.Spec : Prop :=
  ∀ n, P2028835058454881065.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P17805162871286606962

`A116974(5*(n+1))`
-/

namespace A031371.P17805162871286606962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (5 * (n + 1))

end

end A031371.P17805162871286606962

namespace A031371

/-- `A116974(5*(n+1))` -/
def P17805162871286606962.Spec : Prop :=
  ∀ n, P17805162871286606962.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P15920470496392250752

`A171525(5*(n+1))`
-/

namespace A031371.P15920470496392250752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (5 * (n + 1))

end

end A031371.P15920470496392250752

namespace A031371

/-- `A171525(5*(n+1))` -/
def P15920470496392250752.Spec : Prop :=
  ∀ n, P15920470496392250752.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P10355491248074076901

`A175787(5*(n+1))`
-/

namespace A031371.P10355491248074076901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (5 * (n + 1))

end

end A031371.P10355491248074076901

namespace A031371

/-- `A175787(5*(n+1))` -/
def P10355491248074076901.Spec : Prop :=
  ∀ n, P10355491248074076901.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P18004727026135398852

`A182986(5*(n+1))`
-/

namespace A031371.P18004727026135398852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (5 * (n + 1))

end

end A031371.P18004727026135398852

namespace A031371

/-- `A182986(5*(n+1))` -/
def P18004727026135398852.Spec : Prop :=
  ∀ n, P18004727026135398852.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P9492995724726989915

`A045319(5*n+3)`
-/

namespace A031371.P9492995724726989915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (5 * n + 3)

end

end A031371.P9492995724726989915

namespace A031371

/-- `A045319(5*n+3)` -/
def P9492995724726989915.Spec : Prop :=
  ∀ n, P9492995724726989915.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P1377547592619785877

`A065091(5*n+3)`
-/

namespace A031371.P1377547592619785877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (5 * n + 3)

end

end A031371.P1377547592619785877

namespace A031371

/-- `A065091(5*n+3)` -/
def P1377547592619785877.Spec : Prop :=
  ∀ n, P1377547592619785877.a n = A031371 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1377547592619785877.correct : P1377547592619785877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031371] [A031371.P1377547592619785877.a, A031371.P523496209099209207.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031371

/-! ## A031371.P17212930011181569669

`sqrt(A280076(5*(n+1)))`
-/

namespace A031371.P17212930011181569669
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A280076 (5 * (n + 1)) : ℝ)

end

end A031371.P17212930011181569669

namespace A031371

/-- `sqrt(A280076(5*(n+1)))` -/
def P17212930011181569669.Spec : Prop :=
  ∀ n, P17212930011181569669.a n = (A031371 (n + 1) : ℝ)

end A031371

/-! ## A031371.P12152093714259231675

`A006005(4*(n+1)+n)`
-/

namespace A031371.P12152093714259231675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (4 * (n + 1) + n)

end

end A031371.P12152093714259231675

namespace A031371

/-- `A006005(4*(n+1)+n)` -/
def P12152093714259231675.Spec : Prop :=
  ∀ n, P12152093714259231675.a n = A031371 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12152093714259231675.correct : P12152093714259231675.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031371] [A031371.P12152093714259231675.a, A031371.P523496209099209207.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031371

/-! ## A031371.P7163392742483220030

`A215848(4*n+2+n)`
-/

namespace A031371.P7163392742483220030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (4 * n + 2 + n)

end

end A031371.P7163392742483220030

namespace A031371

/-- `A215848(4*n+2+n)` -/
def P7163392742483220030.Spec : Prop :=
  ∀ n, P7163392742483220030.a n = A031371 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7163392742483220030.correct : P7163392742483220030.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031371] [A031371.P7163392742483220030.a, A031371.P523496209099209207.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031371

/-! ## A031371.P14862813974152931620

`A040976(3*n+2*(n+2))+2`
-/

namespace A031371.P14862813974152931620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (3 * n + 2 * (n + 2)) + 2

end

end A031371.P14862813974152931620

namespace A031371

/-- `A040976(3*n+2*(n+2))+2` -/
def P14862813974152931620.Spec : Prop :=
  ∀ n, P14862813974152931620.a n = A031371 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14862813974152931620.correct : P14862813974152931620.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031371] [A031371.P14862813974152931620.a, A031371.P523496209099209207.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031371

/-! ## A031371.P439866285471744364

`A004139(A016873(n))`
-/

namespace A031371.P439866285471744364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A016873 n).toNat

end

end A031371.P439866285471744364

namespace A031371

/-- `A004139(A016873(n))` -/
def P439866285471744364.Spec : Prop :=
  ∀ n, P439866285471744364.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P2573804584549156924

`A090417(A016861(n))`
-/

namespace A031371.P2573804584549156924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A016861 n).toNat

end

end A031371.P2573804584549156924

namespace A031371

/-- `A090417(A016861(n))` -/
def P2573804584549156924.Spec : Prop :=
  ∀ n, P2573804584549156924.a n = A031371 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2573804584549156924.correct : P2573804584549156924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031371] [A031371.P2573804584549156924.a, A031371.P523496209099209207.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016861, A016861.P12760207785627616280.a, A090417, A090417.P16595927855475938041.a]

end A031371

/-! ## A031371.P14753960748487686431

`A108719(A008706(n)+1)`
-/

namespace A031371.P14753960748487686431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008706 n + 1).toNat

end

end A031371.P14753960748487686431

namespace A031371

/-- `A108719(A008706(n)+1)` -/
def P14753960748487686431.Spec : Prop :=
  ∀ n, P14753960748487686431.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P15069398554924288957

`A046022(A016861(n+1))`
-/

namespace A031371.P15069398554924288957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A016861 (n + 1)).toNat

end

end A031371.P15069398554924288957

namespace A031371

/-- `A046022(A016861(n+1))` -/
def P15069398554924288957.Spec : Prop :=
  ∀ n, P15069398554924288957.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P8617117671081917581

`A111688(5*(2*n+1))`
-/

namespace A031371.P8617117671081917581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111688 (5 * (2 * n + 1))

end

end A031371.P8617117671081917581

namespace A031371

/-- `A111688(5*(2*n+1))` -/
def P8617117671081917581.Spec : Prop :=
  ∀ n, P8617117671081917581.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P4967944110594050753

`A116570(5*(2*n+1))`
-/

namespace A031371.P4967944110594050753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 (5 * (2 * n + 1))

end

end A031371.P4967944110594050753

namespace A031371

/-- `A116570(5*(2*n+1))` -/
def P4967944110594050753.Spec : Prop :=
  ∀ n, P4967944110594050753.a n = A031371 (n + 1)

end A031371

/-! ## A031371.P15022588592860491666

`A063934(A017341(n))`
-/

namespace A031371.P15022588592860491666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A017341 n).toNat

end

end A031371.P15022588592860491666

namespace A031371

/-- `A063934(A017341(n))` -/
def P15022588592860491666.Spec : Prop :=
  ∀ n, P15022588592860491666.a n = A031371 (n + 1)

end A031371

/-!
# A031372: a(n) = prime(6*n - 1).

The programs for A031372, the canonical program `A031372.P15207058253949471696` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031372 has offset 1).

The definition of A031372 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*(n+1)-1)` (program `A031372.P15207058253949471696`, by `A031372.P15207058253949471696.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031372.P15207058253949471696

`A000040(6*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031372

/-- `A000040(6*(n+1)-1)` -/
def P15207058253949471696.Spec : Prop :=
  ∀ n, P15207058253949471696.a n = A031372 (n + 1)

theorem P15207058253949471696.correct : P15207058253949471696.Spec := by
  intro n
  simp only [A031372, Nat.add_sub_cancel]

end A031372

/-! ## A031372.P16782165588753498518

`A373789(Δ[3*(n+1)²])`
-/

namespace A031372.P16782165588753498518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373789 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031372.P16782165588753498518

namespace A031372

/-- `A373789(Δ[3*(n+1)²])` -/
def P16782165588753498518.Spec : Prop :=
  ∀ n, P16782165588753498518.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P16039731002755944786

`A031369(2*(1+n))`
-/

namespace A031372.P16039731002755944786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (2 * (1 + n))

end

end A031372.P16039731002755944786

namespace A031372

/-- `A031369(2*(1+n))` -/
def P16039731002755944786.Spec : Prop :=
  ∀ n, P16039731002755944786.a n = A031372 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16039731002755944786.correct : P16039731002755944786.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031372] [A031372.P16039731002755944786.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031369, A031369.P7838803522888195590.a]

end A031372

/-! ## A031372.P18333195443396175643

`A091735(2*(n+1))`
-/

namespace A031372.P18333195443396175643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091735 (2 * (n + 1))

end

end A031372.P18333195443396175643

namespace A031372

/-- `A091735(2*(n+1))` -/
def P18333195443396175643.Spec : Prop :=
  ∀ n, P18333195443396175643.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P8974438276241682544

`∩[A031369(n+1), A091735(n+1)]`
-/

namespace A031372.P8974438276241682544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091735 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031372.P8974438276241682544

namespace A031372

/-- `∩[A031369(n+1), A091735(n+1)]` -/
def P8974438276241682544.Spec : Prop :=
  ∀ n, (P8974438276241682544.a n : ℤ) = A031372 (n + 1)

end A031372

/-! ## A031372.P11009693646531645524

`A031368(3*(1+n))`
-/

namespace A031372.P11009693646531645524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (3 * (1 + n))

end

end A031372.P11009693646531645524

namespace A031372

/-- `A031368(3*(1+n))` -/
def P11009693646531645524.Spec : Prop :=
  ∀ n, P11009693646531645524.a n = A031372 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11009693646531645524.correct : P11009693646531645524.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031372] [A031372.P11009693646531645524.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031372

/-! ## A031372.P14631719737969930019

`A001749(6*n+5)/4`
-/

namespace A031372.P14631719737969930019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (6 * n + 5) : ℚ) / 4

end

end A031372.P14631719737969930019

namespace A031372

/-- `A001749(6*n+5)/4` -/
def P14631719737969930019.Spec : Prop :=
  ∀ n, P14631719737969930019.a n = (A031372 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14631719737969930019.correct : P14631719737969930019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031372] [A031372.P14631719737969930019.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a]

end A031372

/-! ## A031372.P15958644603266124941

`∩[A031368(n+1), A031369(n+1)]`
-/

namespace A031372.P15958644603266124941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031372.P15958644603266124941

namespace A031372

/-- `∩[A031368(n+1), A031369(n+1)]` -/
def P15958644603266124941.Spec : Prop :=
  ∀ n, (P15958644603266124941.a n : ℤ) = A031372 (n + 1)

end A031372

/-! ## A031372.P3903343825542903217

`∩[A031369(n+1), A324812(n+1)]`
-/

namespace A031372.P3903343825542903217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031372.P3903343825542903217

namespace A031372

/-- `∩[A031369(n+1), A324812(n+1)]` -/
def P3903343825542903217.Spec : Prop :=
  ∀ n, (P3903343825542903217.a n : ℤ) = A031372 (n + 1)

end A031372

/-! ## A031372.P3958116704985287477

`∩[A031369(n+1), A352143(n+1)]`
-/

namespace A031372.P3958116704985287477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031372.P3958116704985287477

namespace A031372

/-- `∩[A031369(n+1), A352143(n+1)]` -/
def P3958116704985287477.Spec : Prop :=
  ∀ n, (P3958116704985287477.a n : ℤ) = A031372 (n + 1)

end A031372

/-! ## A031372.P250751094206612091

`A156037(6*n+5)+1`
-/

namespace A031372.P250751094206612091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (6 * n + 5) + 1

end

end A031372.P250751094206612091

namespace A031372

/-- `A156037(6*n+5)+1` -/
def P250751094206612091.Spec : Prop :=
  ∀ n, P250751094206612091.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P13628638851976566682

`A004139(6*n+3)`
-/

namespace A031372.P13628638851976566682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (6 * n + 3)

end

end A031372.P13628638851976566682

namespace A031372

/-- `A004139(6*n+3)` -/
def P13628638851976566682.Spec : Prop :=
  ∀ n, P13628638851976566682.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P13246344000967688192

`A173135(6*n+3)`
-/

namespace A031372.P13246344000967688192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (6 * n + 3)

end

end A031372.P13246344000967688192

namespace A031372

/-- `A173135(6*n+3)` -/
def P13246344000967688192.Spec : Prop :=
  ∀ n, P13246344000967688192.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P1383919561359597235

`A215848(6*n+3)`
-/

namespace A031372.P1383919561359597235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (6 * n + 3)

end

end A031372.P1383919561359597235

namespace A031372

/-- `A215848(6*n+3)` -/
def P1383919561359597235.Spec : Prop :=
  ∀ n, P1383919561359597235.a n = A031372 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1383919561359597235.correct : P1383919561359597235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031372] [A031372.P1383919561359597235.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031372

/-! ## A031372.P6389104320048643222

`A045319(A016957(n))`
-/

namespace A031372.P6389104320048643222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A016957 n).toNat

end

end A031372.P6389104320048643222

namespace A031372

/-- `A045319(A016957(n))` -/
def P6389104320048643222.Spec : Prop :=
  ∀ n, P6389104320048643222.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P5273280034475002018

`A090417(A016933(n))`
-/

namespace A031372.P5273280034475002018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A016933 n).toNat

end

end A031372.P5273280034475002018

namespace A031372

/-- `A090417(A016933(n))` -/
def P5273280034475002018.Spec : Prop :=
  ∀ n, P5273280034475002018.a n = A031372 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5273280034475002018.correct : P5273280034475002018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031372] [A031372.P5273280034475002018.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016933, A016933.P15647137774340761443.a, A090417, A090417.P16595927855475938041.a]

end A031372

/-! ## A031372.P1934761107147132663

`A045344(A016933(n)+2)`
-/

namespace A031372.P1934761107147132663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A016933 n + 2).toNat

end

end A031372.P1934761107147132663

namespace A031372

/-- `A045344(A016933(n)+2)` -/
def P1934761107147132663.Spec : Prop :=
  ∀ n, P1934761107147132663.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P2278238188340905664

`A065091(2*A016789(n))`
-/

namespace A031372.P2278238188340905664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 * A016789 n).toNat

end

end A031372.P2278238188340905664

namespace A031372

/-- `A065091(2*A016789(n))` -/
def P2278238188340905664.Spec : Prop :=
  ∀ n, P2278238188340905664.a n = A031372 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2278238188340905664.correct : P2278238188340905664.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031372] [A031372.P2278238188340905664.a, A031372.P15207058253949471696.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016789, A016789.P8277564872725303677.a, A065091, A065091.P6971844946592549357.a]

end A031372

/-! ## A031372.P690912781233220304

`A140461(A047229(2*(2*n+1)))`
-/

namespace A031372.P690912781233220304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (A047229 (2 * (2 * n + 1))).toNat

end

end A031372.P690912781233220304

namespace A031372

/-- `A140461(A047229(2*(2*n+1)))` -/
def P690912781233220304.Spec : Prop :=
  ∀ n, P690912781233220304.a n = A031372 (n + 1)

end A031372

/-! ## A031372.P1776126065733833279

`A008578(6*(n+1))`
-/

namespace A031372.P1776126065733833279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (6 * (n + 1))

end

end A031372.P1776126065733833279

namespace A031372

/-- `A008578(6*(n+1))` -/
def P1776126065733833279.Spec : Prop :=
  ∀ n, P1776126065733833279.a n = A031372 (n + 1)

end A031372

/-!
# A031373: a(n) = prime(7n-1).

The programs for A031373, the canonical program `A031373.P15475474767460795559` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031373 has offset 1).

The definition of A031373 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1)-1)` (program `A031373.P15475474767460795559`, by `A031373.P15475474767460795559.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031373.P15475474767460795559

`A000040(7*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031373

/-- `A000040(7*(n+1)-1)` -/
def P15475474767460795559.Spec : Prop :=
  ∀ n, P15475474767460795559.a n = A031373 (n + 1)

theorem P15475474767460795559.correct : P15475474767460795559.Spec := by
  intro n
  simp only [A031373, Nat.add_sub_cancel]

end A031373

/-! ## A031373.P14820799205756807778

`A156037(7*n+6)+1`
-/

namespace A031373.P14820799205756807778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (7 * n + 6) + 1

end

end A031373.P14820799205756807778

namespace A031373

/-- `A156037(7*n+6)+1` -/
def P14820799205756807778.Spec : Prop :=
  ∀ n, P14820799205756807778.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P2681437466347562382

`A215848(6*n+4+n)`
-/

namespace A031373.P2681437466347562382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (6 * n + 4 + n)

end

end A031373.P2681437466347562382

namespace A031373

/-- `A215848(6*n+4+n)` -/
def P2681437466347562382.Spec : Prop :=
  ∀ n, P2681437466347562382.a n = A031373 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2681437466347562382.correct : P2681437466347562382.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031373] [A031373.P2681437466347562382.a, A031373.P15475474767460795559.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031373

/-! ## A031373.P7202120671981322716

`A004139(A017029(n))`
-/

namespace A031373.P7202120671981322716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A017029 n).toNat

end

end A031373.P7202120671981322716

namespace A031373

/-- `A004139(A017029(n))` -/
def P7202120671981322716.Spec : Prop :=
  ∀ n, P7202120671981322716.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P9056322261858854571

`A090417(A017017(n))`
-/

namespace A031373.P9056322261858854571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017017 n).toNat

end

end A031373.P9056322261858854571

namespace A031373

/-- `A090417(A017017(n))` -/
def P9056322261858854571.Spec : Prop :=
  ∀ n, P9056322261858854571.a n = A031373 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9056322261858854571.correct : P9056322261858854571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031373] [A031373.P9056322261858854571.a, A031373.P15475474767460795559.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017017, A017017.P16632027915442464889.a, A090417, A090417.P16595927855475938041.a]

end A031373

/-! ## A031373.P12979958293645762501

`A071621(A008458(n)+n)`
-/

namespace A031373.P12979958293645762501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A008458 n + (n : ℤ)).toNat

end

end A031373.P12979958293645762501

namespace A031373

/-- `A071621(A008458(n)+n)` -/
def P12979958293645762501.Spec : Prop :=
  ∀ n, P12979958293645762501.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P17385790816254144893

`A008578(7*(1+n))`
-/

namespace A031373.P17385790816254144893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 * (1 + n))

end

end A031373.P17385790816254144893

namespace A031373

/-- `A008578(7*(1+n))` -/
def P17385790816254144893.Spec : Prop :=
  ∀ n, P17385790816254144893.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P3506420114160628549

`A116974(7*(n+1))`
-/

namespace A031373.P3506420114160628549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (7 * (n + 1))

end

end A031373.P3506420114160628549

namespace A031373

/-- `A116974(7*(n+1))` -/
def P3506420114160628549.Spec : Prop :=
  ∀ n, P3506420114160628549.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P6186947089593390941

`A161428(7*(n+1))`
-/

namespace A031373.P6186947089593390941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (7 * (n + 1))

end

end A031373.P6186947089593390941

namespace A031373

/-- `A161428(7*(n+1))` -/
def P6186947089593390941.Spec : Prop :=
  ∀ n, P6186947089593390941.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P11815468162612364505

`A162786(7*(n+1))`
-/

namespace A031373.P11815468162612364505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162786 (7 * (n + 1))

end

end A031373.P11815468162612364505

namespace A031373

/-- `A162786(7*(n+1))` -/
def P11815468162612364505.Spec : Prop :=
  ∀ n, P11815468162612364505.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P8684269291263255942

`A171525(7*(n+1))`
-/

namespace A031373.P8684269291263255942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (7 * (n + 1))

end

end A031373.P8684269291263255942

namespace A031373

/-- `A171525(7*(n+1))` -/
def P8684269291263255942.Spec : Prop :=
  ∀ n, P8684269291263255942.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P11395523766056005556

`A175787(7*(n+1))`
-/

namespace A031373.P11395523766056005556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (7 * (n + 1))

end

end A031373.P11395523766056005556

namespace A031373

/-- `A175787(7*(n+1))` -/
def P11395523766056005556.Spec : Prop :=
  ∀ n, P11395523766056005556.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P11073677871331469307

`A182986(7*(n+1))`
-/

namespace A031373.P11073677871331469307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (7 * (n + 1))

end

end A031373.P11073677871331469307

namespace A031373

/-- `A182986(7*(n+1))` -/
def P11073677871331469307.Spec : Prop :=
  ∀ n, P11073677871331469307.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P12617578096600818167

`A045319(A017041(n))`
-/

namespace A031373.P12617578096600818167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017041 n).toNat

end

end A031373.P12617578096600818167

namespace A031373

/-- `A045319(A017041(n))` -/
def P12617578096600818167.Spec : Prop :=
  ∀ n, P12617578096600818167.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P18258691142090198005

`A046022(A016993(n+1))`
-/

namespace A031373.P18258691142090198005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A016993 (n + 1)).toNat

end

end A031373.P18258691142090198005

namespace A031373

/-- `A046022(A016993(n+1))` -/
def P18258691142090198005.Spec : Prop :=
  ∀ n, P18258691142090198005.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P3885350623436509585

`A066050(A017017(n+1))`
-/

namespace A031373.P3885350623436509585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (A017017 (n + 1)).toNat

end

end A031373.P3885350623436509585

namespace A031373

/-- `A066050(A017017(n+1))` -/
def P3885350623436509585.Spec : Prop :=
  ∀ n, P3885350623436509585.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P12277660218000110381

`A067126(A017005(n+1))`
-/

namespace A031373.P12277660218000110381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (A017005 (n + 1)).toNat

end

end A031373.P12277660218000110381

namespace A031373

/-- `A067126(A017005(n+1))` -/
def P12277660218000110381.Spec : Prop :=
  ∀ n, P12277660218000110381.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P18243595659065711785

`A065091(A016813(2*n+1)-n)`
-/

namespace A031373.P18243595659065711785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A016813 (2 * n + 1) - (n : ℤ)).toNat

end

end A031373.P18243595659065711785

namespace A031373

/-- `A065091(A016813(2*n+1)-n)` -/
def P18243595659065711785.Spec : Prop :=
  ∀ n, P18243595659065711785.a n = A031373 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P18243595659065711785.correct : P18243595659065711785.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031373] [A031373.P18243595659065711785.a, A031373.P15475474767460795559.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016813, A016813.P15626904835145642280.a, A065091, A065091.P6971844946592549357.a]

end A031373

/-! ## A031373.P6924816976366739216

`A103825(A358053(n+1))`
-/

namespace A031373.P6924816976366739216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103825 (A358053 (n + 1)).toNat

end

end A031373.P6924816976366739216

namespace A031373

/-- `A103825(A358053(n+1))` -/
def P6924816976366739216.Spec : Prop :=
  ∀ n, P6924816976366739216.a n = A031373 (n + 1)

end A031373

/-! ## A031373.P3546332313317838311

`A075643(7*(n+1))`
-/

namespace A031373.P3546332313317838311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075643 (7 * (n + 1))

end

end A031373.P3546332313317838311

namespace A031373

/-- `A075643(7*(n+1))` -/
def P3546332313317838311.Spec : Prop :=
  ∀ n, P3546332313317838311.a n = A031373 (n + 1)

end A031373

/-!
# A031374: a(n) = prime(8*n - 1).

The programs for A031374, the canonical program `A031374.P6218413521165039251` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031374 has offset 1).

The definition of A031374 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-1)` (program `A031374.P6218413521165039251`, by `A031374.P6218413521165039251.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031374.P6218413521165039251

`A000040(8*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031374

/-- `A000040(8*(n+1)-1)` -/
def P6218413521165039251.Spec : Prop :=
  ∀ n, P6218413521165039251.a n = A031374 (n + 1)

theorem P6218413521165039251.correct : P6218413521165039251.Spec := by
  intro n
  simp only [A031374, Nat.add_sub_cancel]

end A031374

/-! ## A031374.P10132094233209620537

`A031370(2*(1+n))`
-/

namespace A031374.P10132094233209620537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031370 (2 * (1 + n))

end

end A031374.P10132094233209620537

namespace A031374

/-- `A031370(2*(1+n))` -/
def P10132094233209620537.Spec : Prop :=
  ∀ n, P10132094233209620537.a n = A031374 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10132094233209620537.correct : P10132094233209620537.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031374] [A031374.P10132094233209620537.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031370, A031370.P11220492069330290192.a]

end A031374

/-! ## A031374.P16469779776982019234

`A031368(4*(1+n))`
-/

namespace A031374.P16469779776982019234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (4 * (1 + n))

end

end A031374.P16469779776982019234

namespace A031374

/-- `A031368(4*(1+n))` -/
def P16469779776982019234.Spec : Prop :=
  ∀ n, P16469779776982019234.a n = A031374 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16469779776982019234.correct : P16469779776982019234.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031374] [A031374.P16469779776982019234.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031374

/-! ## A031374.P10177172541309649329

`A060192(4*n+3)`
-/

namespace A031374.P10177172541309649329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 (4 * n + 3)

end

end A031374.P10177172541309649329

namespace A031374

/-- `A060192(4*n+3)` -/
def P10177172541309649329.Spec : Prop :=
  ∀ n, P10177172541309649329.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P11783559211692540235

`A001749(8*n+7)/4`
-/

namespace A031374.P11783559211692540235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (8 * n + 7) : ℚ) / 4

end

end A031374.P11783559211692540235

namespace A031374

/-- `A001749(8*n+7)/4` -/
def P11783559211692540235.Spec : Prop :=
  ∀ n, P11783559211692540235.a n = (A031374 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11783559211692540235.correct : P11783559211692540235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031374] [A031374.P11783559211692540235.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a]

end A031374

/-! ## A031374.P650005195801043723

`A332806(A080147(A332805(A080147(2*n+1))))`
-/

namespace A031374.P650005195801043723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A080147 (A332805 (A080147 (2 * n + 1)).toNat).toNat).toNat

end

end A031374.P650005195801043723

namespace A031374

/-- `A332806(A080147(A332805(A080147(2*n+1))))` -/
def P650005195801043723.Spec : Prop :=
  ∀ n, P650005195801043723.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P5737948621045736048

`A000040(record[xor(7, n)])`
-/

namespace A031374.P5737948621045736048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031374.P5737948621045736048

namespace A031374

/-- `A000040(record[xor(7, n)])` -/
def P5737948621045736048.Spec : Prop :=
  ∀ n, P5737948621045736048.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P16662080950779461324

`A008578(8*(1+n))`
-/

namespace A031374.P16662080950779461324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (8 * (1 + n))

end

end A031374.P16662080950779461324

namespace A031374

/-- `A008578(8*(1+n))` -/
def P16662080950779461324.Spec : Prop :=
  ∀ n, P16662080950779461324.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P15016664745875466705

`A116974(8*(n+1))`
-/

namespace A031374.P15016664745875466705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (8 * (n + 1))

end

end A031374.P15016664745875466705

namespace A031374

/-- `A116974(8*(n+1))` -/
def P15016664745875466705.Spec : Prop :=
  ∀ n, P15016664745875466705.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P17141824307803473713

`A161428(8*(n+1))`
-/

namespace A031374.P17141824307803473713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (8 * (n + 1))

end

end A031374.P17141824307803473713

namespace A031374

/-- `A161428(8*(n+1))` -/
def P17141824307803473713.Spec : Prop :=
  ∀ n, P17141824307803473713.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P3885045479950507459

`A162786(8*(n+1))`
-/

namespace A031374.P3885045479950507459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162786 (8 * (n + 1))

end

end A031374.P3885045479950507459

namespace A031374

/-- `A162786(8*(n+1))` -/
def P3885045479950507459.Spec : Prop :=
  ∀ n, P3885045479950507459.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P6368640210710035697

`A171525(8*(n+1))`
-/

namespace A031374.P6368640210710035697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (8 * (n + 1))

end

end A031374.P6368640210710035697

namespace A031374

/-- `A171525(8*(n+1))` -/
def P6368640210710035697.Spec : Prop :=
  ∀ n, P6368640210710035697.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P3457741072100305131

`A175787(8*(n+1))`
-/

namespace A031374.P3457741072100305131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (8 * (n + 1))

end

end A031374.P3457741072100305131

namespace A031374

/-- `A175787(8*(n+1))` -/
def P3457741072100305131.Spec : Prop :=
  ∀ n, P3457741072100305131.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P9942576772873649345

`A182986(8*(n+1))`
-/

namespace A031374.P9942576772873649345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (8 * (n + 1))

end

end A031374.P9942576772873649345

namespace A031374

/-- `A182986(8*(n+1))` -/
def P9942576772873649345.Spec : Prop :=
  ∀ n, P9942576772873649345.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P11322251579924915249

`A240960(8*(n+1))`
-/

namespace A031374.P11322251579924915249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240960 (8 * (n + 1))

end

end A031374.P11322251579924915249

namespace A031374

/-- `A240960(8*(n+1))` -/
def P11322251579924915249.Spec : Prop :=
  ∀ n, P11322251579924915249.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P5648174273906640374

`A090417(8*n+4)`
-/

namespace A031374.P5648174273906640374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (8 * n + 4)

end

end A031374.P5648174273906640374

namespace A031374

/-- `A090417(8*n+4)` -/
def P5648174273906640374.Spec : Prop :=
  ∀ n, P5648174273906640374.a n = A031374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5648174273906640374.correct : P5648174273906640374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031374] [A031374.P5648174273906640374.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A090417, A090417.P16595927855475938041.a]

end A031374

/-! ## A031374.P5799508003183063428

`A108719(8*n+4)`
-/

namespace A031374.P5799508003183063428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (8 * n + 4)

end

end A031374.P5799508003183063428

namespace A031374

/-- `A108719(8*n+4)` -/
def P5799508003183063428.Spec : Prop :=
  ∀ n, P5799508003183063428.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P332435701486430292

`A140461(8*n+4)`
-/

namespace A031374.P332435701486430292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (8 * n + 4)

end

end A031374.P332435701486430292

namespace A031374

/-- `A140461(8*n+4)` -/
def P332435701486430292.Spec : Prop :=
  ∀ n, P332435701486430292.a n = A031374 (n + 1)

end A031374

/-! ## A031374.P747217788300480114

`A065091(8*n+6)`
-/

namespace A031374.P747217788300480114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (8 * n + 6)

end

end A031374.P747217788300480114

namespace A031374

/-- `A065091(8*n+6)` -/
def P747217788300480114.Spec : Prop :=
  ∀ n, P747217788300480114.a n = A031374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P747217788300480114.correct : P747217788300480114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031374] [A031374.P747217788300480114.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031374

/-! ## A031374.P2254898750886296300

`A006093(8*n+7)+1`
-/

namespace A031374.P2254898750886296300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (8 * n + 7) + 1

end

end A031374.P2254898750886296300

namespace A031374

/-- `A006093(8*n+7)+1` -/
def P2254898750886296300.Spec : Prop :=
  ∀ n, P2254898750886296300.a n = A031374 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2254898750886296300.correct : P2254898750886296300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031374] [A031374.P2254898750886296300.a, A031374.P6218413521165039251.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031374

/-!
# A031375: a(n) = prime(9n-1).

The programs for A031375, the canonical program `A031375.P6511818016845057507` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031375 has offset 1).

The definition of A031375 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-1)` (program `A031375.P6511818016845057507`, by `A031375.P6511818016845057507.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031375.P6511818016845057507

`A000040(9*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031375

/-- `A000040(9*(n+1)-1)` -/
def P6511818016845057507.Spec : Prop :=
  ∀ n, P6511818016845057507.a n = A031375 (n + 1)

theorem P6511818016845057507.correct : P6511818016845057507.Spec := by
  intro n
  simp only [A031375, Nat.add_sub_cancel]

end A031375

/-! ## A031375.P5774649278653956323

`A031369(3*(1+n))`
-/

namespace A031375.P5774649278653956323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (3 * (1 + n))

end

end A031375.P5774649278653956323

namespace A031375

/-- `A031369(3*(1+n))` -/
def P5774649278653956323.Spec : Prop :=
  ∀ n, P5774649278653956323.a n = A031375 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5774649278653956323.correct : P5774649278653956323.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031375] [A031375.P5774649278653956323.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031369, A031369.P7838803522888195590.a]

end A031375

/-! ## A031375.P4705780523955255680

`A008578(9*(1+n))`
-/

namespace A031375.P4705780523955255680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (9 * (1 + n))

end

end A031375.P4705780523955255680

namespace A031375

/-- `A008578(9*(1+n))` -/
def P4705780523955255680.Spec : Prop :=
  ∀ n, P4705780523955255680.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P4799255432702570672

`A116974(9*(n+1))`
-/

namespace A031375.P4799255432702570672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (9 * (n + 1))

end

end A031375.P4799255432702570672

namespace A031375

/-- `A116974(9*(n+1))` -/
def P4799255432702570672.Spec : Prop :=
  ∀ n, P4799255432702570672.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P3528954166068063578

`A161428(9*(n+1))`
-/

namespace A031375.P3528954166068063578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (9 * (n + 1))

end

end A031375.P3528954166068063578

namespace A031375

/-- `A161428(9*(n+1))` -/
def P3528954166068063578.Spec : Prop :=
  ∀ n, P3528954166068063578.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P5410023311632460791

`A162786(9*(n+1))`
-/

namespace A031375.P5410023311632460791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162786 (9 * (n + 1))

end

end A031375.P5410023311632460791

namespace A031375

/-- `A162786(9*(n+1))` -/
def P5410023311632460791.Spec : Prop :=
  ∀ n, P5410023311632460791.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P6680938144869782754

`A171525(9*(n+1))`
-/

namespace A031375.P6680938144869782754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171525 (9 * (n + 1))

end

end A031375.P6680938144869782754

namespace A031375

/-- `A171525(9*(n+1))` -/
def P6680938144869782754.Spec : Prop :=
  ∀ n, P6680938144869782754.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P8628145272206532531

`A175787(9*(n+1))`
-/

namespace A031375.P8628145272206532531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (9 * (n + 1))

end

end A031375.P8628145272206532531

namespace A031375

/-- `A175787(9*(n+1))` -/
def P8628145272206532531.Spec : Prop :=
  ∀ n, P8628145272206532531.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P3217023031307990029

`A182986(9*(n+1))`
-/

namespace A031375.P3217023031307990029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (9 * (n + 1))

end

end A031375.P3217023031307990029

namespace A031375

/-- `A182986(9*(n+1))` -/
def P3217023031307990029.Spec : Prop :=
  ∀ n, P3217023031307990029.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P57713905549237736

`A240960(9*(n+1))`
-/

namespace A031375.P57713905549237736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240960 (9 * (n + 1))

end

end A031375.P57713905549237736

namespace A031375

/-- `A240960(9*(n+1))` -/
def P57713905549237736.Spec : Prop :=
  ∀ n, P57713905549237736.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P3032154116192034833

`A065091(9*n+7)`
-/

namespace A031375.P3032154116192034833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (9 * n + 7)

end

end A031375.P3032154116192034833

namespace A031375

/-- `A065091(9*n+7)` -/
def P3032154116192034833.Spec : Prop :=
  ∀ n, P3032154116192034833.a n = A031375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3032154116192034833.correct : P3032154116192034833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031375] [A031375.P3032154116192034833.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031375

/-! ## A031375.P9706815580160144428

`A162788(9*n+10)`
-/

namespace A031375.P9706815580160144428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (9 * n + 10)

end

end A031375.P9706815580160144428

namespace A031375

/-- `A162788(9*n+10)` -/
def P9706815580160144428.Spec : Prop :=
  ∀ n, P9706815580160144428.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P10576005516291564410

`A158611(9*(n+1)+1)`
-/

namespace A031375.P10576005516291564410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (9 * (n + 1) + 1)

end

end A031375.P10576005516291564410

namespace A031375

/-- `A158611(9*(n+1)+1)` -/
def P10576005516291564410.Spec : Prop :=
  ∀ n, P10576005516291564410.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P3375833219275104180

`A004139(8*n+6+n)`
-/

namespace A031375.P3375833219275104180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (8 * n + 6 + n)

end

end A031375.P3375833219275104180

namespace A031375

/-- `A004139(8*n+6+n)` -/
def P3375833219275104180.Spec : Prop :=
  ∀ n, P3375833219275104180.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P728211795752832103

`A008864(9*(n+1)-1)-1`
-/

namespace A031375.P728211795752832103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (9 * (n + 1) - 1) - 1

end

end A031375.P728211795752832103

namespace A031375

/-- `A008864(9*(n+1)-1)-1` -/
def P728211795752832103.Spec : Prop :=
  ∀ n, P728211795752832103.a n = A031375 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P728211795752832103.correct : P728211795752832103.Spec := by
  sequence_tactic Tactics.unfold_references [A031375] [A031375.P728211795752832103.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a] {features := []}

end A031375

/-! ## A031375.P11630400574839566144

`A040976(abs(9*(n+1)-2)+1)+2`
-/

namespace A031375.P11630400574839566144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (|(9 * (n + 1) : ℤ) - 2| + 1).toNat + 2

end

end A031375.P11630400574839566144

namespace A031375

/-- `A040976(abs(9*(n+1)-2)+1)+2` -/
def P11630400574839566144.Spec : Prop :=
  ∀ n, P11630400574839566144.a n = A031375 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11630400574839566144.correct : P11630400574839566144.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031375] [A031375.P11630400574839566144.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031375

/-! ## A031375.P9531733668352178076

`A006093(7*(n+1)+2*n+1)+1`
-/

namespace A031375.P9531733668352178076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (7 * (n + 1) + (2 * n + 1)) + 1

end

end A031375.P9531733668352178076

namespace A031375

/-- `A006093(7*(n+1)+2*n+1)+1` -/
def P9531733668352178076.Spec : Prop :=
  ∀ n, P9531733668352178076.a n = A031375 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9531733668352178076.correct : P9531733668352178076.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031375] [A031375.P9531733668352178076.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031375

/-! ## A031375.P8590748188496600512

`A045319(A017245(n))`
-/

namespace A031375.P8590748188496600512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017245 n).toNat

end

end A031375.P8590748188496600512

namespace A031375

/-- `A045319(A017245(n))` -/
def P8590748188496600512.Spec : Prop :=
  ∀ n, P8590748188496600512.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P6927452462161604236

`A071621(A017185(n))`
-/

namespace A031375.P6927452462161604236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A017185 n).toNat

end

end A031375.P6927452462161604236

namespace A031375

/-- `A071621(A017185(n))` -/
def P6927452462161604236.Spec : Prop :=
  ∀ n, P6927452462161604236.a n = A031375 (n + 1)

end A031375

/-! ## A031375.P14273882728777011987

`A090417(A017221(n))`
-/

namespace A031375.P14273882728777011987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017221 n).toNat

end

end A031375.P14273882728777011987

namespace A031375

/-- `A090417(A017221(n))` -/
def P14273882728777011987.Spec : Prop :=
  ∀ n, P14273882728777011987.a n = A031375 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14273882728777011987.correct : P14273882728777011987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031375] [A031375.P14273882728777011987.a, A031375.P6511818016845057507.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017221, A017221.P17146920171309072654.a, A090417, A090417.P16595927855475938041.a]

end A031375

/-!
# A031376: a(n) = prime(10*n - 1).

The programs for A031376, the canonical program `A031376.P7113975391194711635` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031376 has offset 1).

The definition of A031376 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-1)` (program `A031376.P7113975391194711635`, by `A031376.P7113975391194711635.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031376.P7113975391194711635

`A000040(10*(n+1)-1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031376

/-- `A000040(10*(n+1)-1)` -/
def P7113975391194711635.Spec : Prop :=
  ∀ n, P7113975391194711635.a n = A031376 (n + 1)

theorem P7113975391194711635.correct : P7113975391194711635.Spec := by
  intro n
  simp only [A031376, Nat.add_sub_cancel]

end A031376

/-! ## A031376.P7969875734806075214

`A031371(2*(1+n))`
-/

namespace A031376.P7969875734806075214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (2 * (1 + n))

end

end A031376.P7969875734806075214

namespace A031376

/-- `A031371(2*(1+n))` -/
def P7969875734806075214.Spec : Prop :=
  ∀ n, P7969875734806075214.a n = A031376 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7969875734806075214.correct : P7969875734806075214.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P7969875734806075214.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031371, A031371.P523496209099209207.a]

end A031376

/-! ## A031376.P11317209270122946418

`A031368(5*(1+n))`
-/

namespace A031376.P11317209270122946418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (5 * (1 + n))

end

end A031376.P11317209270122946418

namespace A031376

/-- `A031368(5*(1+n))` -/
def P11317209270122946418.Spec : Prop :=
  ∀ n, P11317209270122946418.a n = A031376 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11317209270122946418.correct : P11317209270122946418.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P11317209270122946418.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031376

/-! ## A031376.P5392893817930314932

`A001749(A017377(n))/4`
-/

namespace A031376.P5392893817930314932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017377 n).toNat : ℚ) / 4

end

end A031376.P5392893817930314932

namespace A031376

/-- `A001749(A017377(n))/4` -/
def P5392893817930314932.Spec : Prop :=
  ∀ n, P5392893817930314932.a n = (A031376 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5392893817930314932.correct : P5392893817930314932.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P5392893817930314932.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017377, A017377.P8985772118360569930.a]

end A031376

/-! ## A031376.P4003247209285022910

`∩[A031368(n+1), A031371(n+1)]`
-/

namespace A031376.P4003247209285022910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031376.P4003247209285022910

namespace A031376

/-- `∩[A031368(n+1), A031371(n+1)]` -/
def P4003247209285022910.Spec : Prop :=
  ∀ n, (P4003247209285022910.a n : ℤ) = A031376 (n + 1)

end A031376

/-! ## A031376.P2663377625684830511

`∩[A031371(n+1), A324812(n+1)]`
-/

namespace A031376.P2663377625684830511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031376.P2663377625684830511

namespace A031376

/-- `∩[A031371(n+1), A324812(n+1)]` -/
def P2663377625684830511.Spec : Prop :=
  ∀ n, (P2663377625684830511.a n : ℤ) = A031376 (n + 1)

end A031376

/-! ## A031376.P3998204346776697792

`∩[A031371(n+1), A352143(n+1)]`
-/

namespace A031376.P3998204346776697792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031376.P3998204346776697792

namespace A031376

/-- `∩[A031371(n+1), A352143(n+1)]` -/
def P3998204346776697792.Spec : Prop :=
  ∀ n, (P3998204346776697792.a n : ℤ) = A031376 (n + 1)

end A031376

/-! ## A031376.P4473943509716633559

`A008578(10*(1+n))`
-/

namespace A031376.P4473943509716633559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (10 * (1 + n))

end

end A031376.P4473943509716633559

namespace A031376

/-- `A008578(10*(1+n))` -/
def P4473943509716633559.Spec : Prop :=
  ∀ n, P4473943509716633559.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P9872230474856529104

`A116974(10*(n+1))`
-/

namespace A031376.P9872230474856529104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (10 * (n + 1))

end

end A031376.P9872230474856529104

namespace A031376

/-- `A116974(10*(n+1))` -/
def P9872230474856529104.Spec : Prop :=
  ∀ n, P9872230474856529104.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P13603773555206441154

`A175787(10*(n+1))`
-/

namespace A031376.P13603773555206441154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (10 * (n + 1))

end

end A031376.P13603773555206441154

namespace A031376

/-- `A175787(10*(n+1))` -/
def P13603773555206441154.Spec : Prop :=
  ∀ n, P13603773555206441154.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P5300083865258957116

`A182986(10*(n+1))`
-/

namespace A031376.P5300083865258957116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (10 * (n + 1))

end

end A031376.P5300083865258957116

namespace A031376

/-- `A182986(10*(n+1))` -/
def P5300083865258957116.Spec : Prop :=
  ∀ n, P5300083865258957116.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P17005267427936125347

`A140461(6+n*10)`
-/

namespace A031376.P17005267427936125347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 (6 + n * 10)

end

end A031376.P17005267427936125347

namespace A031376

/-- `A140461(6+n*10)` -/
def P17005267427936125347.Spec : Prop :=
  ∀ n, P17005267427936125347.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P9446885984377184800

`A004139(10*n+7)`
-/

namespace A031376.P9446885984377184800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (10 * n + 7)

end

end A031376.P9446885984377184800

namespace A031376

/-- `A004139(10*n+7)` -/
def P9446885984377184800.Spec : Prop :=
  ∀ n, P9446885984377184800.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P17068882737804874040

`A215848(10*n+7)`
-/

namespace A031376.P17068882737804874040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (10 * n + 7)

end

end A031376.P17068882737804874040

namespace A031376

/-- `A215848(10*n+7)` -/
def P17068882737804874040.Spec : Prop :=
  ∀ n, P17068882737804874040.a n = A031376 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17068882737804874040.correct : P17068882737804874040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031376] [A031376.P17068882737804874040.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031376

/-! ## A031376.P9770496573564062929

`A006093(9*(n+1)+n)+1`
-/

namespace A031376.P9770496573564062929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (9 * (n + 1) + n) + 1

end

end A031376.P9770496573564062929

namespace A031376

/-- `A006093(9*(n+1)+n)+1` -/
def P9770496573564062929.Spec : Prop :=
  ∀ n, P9770496573564062929.a n = A031376 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9770496573564062929.correct : P9770496573564062929.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P9770496573564062929.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031376

/-! ## A031376.P10546225532381301540

`A008864(2*(5*n+4)+1)-1`
-/

namespace A031376.P10546225532381301540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (2 * (5 * n + 4) + 1) - 1

end

end A031376.P10546225532381301540

namespace A031376

/-- `A008864(2*(5*n+4)+1)-1` -/
def P10546225532381301540.Spec : Prop :=
  ∀ n, P10546225532381301540.a n = A031376 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10546225532381301540.correct : P10546225532381301540.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P10546225532381301540.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031376

/-! ## A031376.P11185905027644179784

`A040976(2*(5*n+4)+1)+2`
-/

namespace A031376.P11185905027644179784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (2 * (5 * n + 4) + 1) + 2

end

end A031376.P11185905027644179784

namespace A031376

/-- `A040976(2*(5*n+4)+1)+2` -/
def P11185905027644179784.Spec : Prop :=
  ∀ n, P11185905027644179784.a n = A031376 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11185905027644179784.correct : P11185905027644179784.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031376] [A031376.P11185905027644179784.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031376

/-! ## A031376.P9178360607280145194

`A045319(A017365(n))`
-/

namespace A031376.P9178360607280145194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017365 n).toNat

end

end A031376.P9178360607280145194

namespace A031376

/-- `A045319(A017365(n))` -/
def P9178360607280145194.Spec : Prop :=
  ∀ n, P9178360607280145194.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P8611872812983942824

`A071621(A017305(n))`
-/

namespace A031376.P8611872812983942824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A017305 n).toNat

end

end A031376.P8611872812983942824

namespace A031376

/-- `A071621(A017305(n))` -/
def P8611872812983942824.Spec : Prop :=
  ∀ n, P8611872812983942824.a n = A031376 (n + 1)

end A031376

/-! ## A031376.P13378013280507932194

`A090417(A017341(n))`
-/

namespace A031376.P13378013280507932194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017341 n).toNat

end

end A031376.P13378013280507932194

namespace A031376

/-- `A090417(A017341(n))` -/
def P13378013280507932194.Spec : Prop :=
  ∀ n, P13378013280507932194.a n = A031376 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13378013280507932194.correct : P13378013280507932194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031376] [A031376.P13378013280507932194.a, A031376.P7113975391194711635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017341, A017341.P14977180853961305525.a, A090417, A090417.P16595927855475938041.a]

end A031376

/-!
# A031377: a(n) = prime(3n-2).

The programs for A031377, the canonical program `A031377.P14585949674201147163` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031377 has offset 1).

The definition of A031377 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(3*n+1)` (program `A031377.P14585949674201147163`, by `A031377.P14585949674201147163.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031377.P14585949674201147163

`A000040(3*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031377

/-- `A000040(3*n+1)` -/
def P14585949674201147163.Spec : Prop :=
  ∀ n, P14585949674201147163.a n = A031377 (n + 1)

theorem P14585949674201147163.correct : P14585949674201147163.Spec := by
  intro n
  simp only [A031377, Nat.add_sub_cancel]

end A031377

/-! ## A031377.P2980469161821621959

`A000040(3*(n+1)-2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031377.P2980469161821621959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (3 * (n + 1) - 2)

end

end A031377.P2980469161821621959

namespace A031377

/-- `A000040(3*(n+1)-2)` -/
def P2980469161821621959.Spec : Prop :=
  ∀ n, P2980469161821621959.a n = A031377 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2980469161821621959.correct : P2980469161821621959.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031377] [A031377.P2980469161821621959.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031377

/-! ## A031377.P2569108697658365113

`∪[A031380(n+1), A031906(n+1)]`
-/

namespace A031377.P2569108697658365113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031377.P2569108697658365113

namespace A031377

/-- `∪[A031380(n+1), A031906(n+1)]` -/
def P2569108697658365113.Spec : Prop :=
  ∀ n, (P2569108697658365113.a n : ℤ) = A031377 (n + 1)

end A031377

/-! ## A031377.P9687118686013885645

`min(A091735(n+1), A091738(n+1))`
-/

namespace A031377.P9687118686013885645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A091735 (n + 1)) (A091738 (n + 1))

end

end A031377.P9687118686013885645

namespace A031377

/-- `min(A091735(n+1), A091738(n+1))` -/
def P9687118686013885645.Spec : Prop :=
  ∀ n, P9687118686013885645.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P12442272591123244915

`A031369(n+1)-A001223(3*n+1)`
-/

namespace A031377.P12442272591123244915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1) - A001223 (3 * n + 1)

end

end A031377.P12442272591123244915

namespace A031377

/-- `A031369(n+1)-A001223(3*n+1)` -/
def P12442272591123244915.Spec : Prop :=
  ∀ n, P12442272591123244915.a n = A031377 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12442272591123244915.correct : P12442272591123244915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031377] [A031377.P12442272591123244915.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A031369, A031369.P7838803522888195590.a]

end A031377

/-! ## A031377.P3073257635688972205

`A007504(A016777(n))-A007504(3*n)`
-/

namespace A031377.P3073257635688972205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A016777 n).toNat - A007504 (3 * n)

end

end A031377.P3073257635688972205

namespace A031377

/-- `A007504(A016777(n))-A007504(3*n)` -/
def P3073257635688972205.Spec : Prop :=
  ∀ n, P3073257635688972205.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P16886860391121280318

`A001748(3*n+1)/3`
-/

namespace A031377.P16886860391121280318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (3 * n + 1) : ℚ) / 3

end

end A031377.P16886860391121280318

namespace A031377

/-- `A001748(3*n+1)/3` -/
def P16886860391121280318.Spec : Prop :=
  ∀ n, P16886860391121280318.a n = (A031377 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16886860391121280318.correct : P16886860391121280318.Spec := by
  sequence_tactic Tactics.unfold_references [A031377] [A031377.P16886860391121280318.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031377

/-! ## A031377.P15598907560611129441

`A001749(3*n+1)/4`
-/

namespace A031377.P15598907560611129441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (3 * n + 1) : ℚ) / 4

end

end A031377.P15598907560611129441

namespace A031377

/-- `A001749(3*n+1)/4` -/
def P15598907560611129441.Spec : Prop :=
  ∀ n, P15598907560611129441.a n = (A031377 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15598907560611129441.correct : P15598907560611129441.Spec := by
  sequence_tactic Tactics.unfold_references [A031377] [A031377.P15598907560611129441.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a] {features := []}

end A031377

/-! ## A031377.P10638737352645458865

`A161847(1+3*n)`
-/

namespace A031377.P10638737352645458865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (1 + 3 * n)

end

end A031377.P10638737352645458865

namespace A031377

/-- `A161847(1+3*n)` -/
def P10638737352645458865.Spec : Prop :=
  ∀ n, P10638737352645458865.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P9129815622393187595

`sqrt(A001248(3*n+1))`
-/

namespace A031377.P9129815622393187595
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (3 * n + 1) : ℝ)

end

end A031377.P9129815622393187595

namespace A031377

/-- `sqrt(A001248(3*n+1))` -/
def P9129815622393187595.Spec : Prop :=
  ∀ n, P9129815622393187595.a n = (A031377 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9129815622393187595.correct : P9129815622393187595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031377] [A031377.P9129815622393187595.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A031377

/-! ## A031377.P2647056558546182202

`A006093(3*n+1)+1`
-/

namespace A031377.P2647056558546182202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (3 * n + 1) + 1

end

end A031377.P2647056558546182202

namespace A031377

/-- `A006093(3*n+1)+1` -/
def P2647056558546182202.Spec : Prop :=
  ∀ n, P2647056558546182202.a n = A031377 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2647056558546182202.correct : P2647056558546182202.Spec := by
  sequence_tactic Tactics.unfold_references [A031377] [A031377.P2647056558546182202.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a] {features := []}

end A031377

/-! ## A031377.P11306934315988175163

`A008864(3*n+1)-1`
-/

namespace A031377.P11306934315988175163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (3 * n + 1) - 1

end

end A031377.P11306934315988175163

namespace A031377

/-- `A008864(3*n+1)-1` -/
def P11306934315988175163.Spec : Prop :=
  ∀ n, P11306934315988175163.a n = A031377 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11306934315988175163.correct : P11306934315988175163.Spec := by
  sequence_tactic Tactics.unfold_references [A031377] [A031377.P11306934315988175163.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a] {features := []}

end A031377

/-! ## A031377.P2152980010666770767

`A100484(3*n+1)/2`
-/

namespace A031377.P2152980010666770767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100484 (3 * n + 1) : ℚ) / 2

end

end A031377.P2152980010666770767

namespace A031377

/-- `A100484(3*n+1)/2` -/
def P2152980010666770767.Spec : Prop :=
  ∀ n, P2152980010666770767.a n = (A031377 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2152980010666770767.correct : P2152980010666770767.Spec := by
  sequence_tactic Tactics.unfold_references [A031377] [A031377.P2152980010666770767.a, A031377.P14585949674201147163.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a] {features := []}

end A031377

/-! ## A031377.P8221357851345657053

`A045319(A008486(n))`
-/

namespace A031377.P8221357851345657053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008486 n).toNat

end

end A031377.P8221357851345657053

namespace A031377

/-- `A045319(A008486(n))` -/
def P8221357851345657053.Spec : Prop :=
  ∀ n, P8221357851345657053.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P12913989970760855428

`A045344(A004277(n)+n)`
-/

namespace A031377.P12913989970760855428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A004277 n + (n : ℤ)).toNat

end

end A031377.P12913989970760855428

namespace A031377

/-- `A045344(A004277(n)+n)` -/
def P12913989970760855428.Spec : Prop :=
  ∀ n, P12913989970760855428.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P11824247235511733024

`record[A000040(A071045(n)+1)]`
-/

namespace A031377.P11824247235511733024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A071045 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031377.P11824247235511733024

namespace A031377

/-- `record[A000040(A071045(n)+1)]` -/
def P11824247235511733024.Spec : Prop :=
  ∀ n, P11824247235511733024.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P13977947381511377873

`A158611((1+n)*3)`
-/

namespace A031377.P13977947381511377873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 ((1 + n) * 3)

end

end A031377.P13977947381511377873

namespace A031377

/-- `A158611((1+n)*3)` -/
def P13977947381511377873.Spec : Prop :=
  ∀ n, P13977947381511377873.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P9737684164579038590

`A335402(3*(n+1))`
-/

namespace A031377.P9737684164579038590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (3 * (n + 1))

end

end A031377.P9737684164579038590

namespace A031377

/-- `A335402(3*(n+1))` -/
def P9737684164579038590.Spec : Prop :=
  ∀ n, P9737684164579038590.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P7889142850400960077

`A008578(3*n+2)`
-/

namespace A031377.P7889142850400960077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 * n + 2)

end

end A031377.P7889142850400960077

namespace A031377

/-- `A008578(3*n+2)` -/
def P7889142850400960077.Spec : Prop :=
  ∀ n, P7889142850400960077.a n = A031377 (n + 1)

end A031377

/-! ## A031377.P10906376912715100102

`A182986(3*n+2)`
-/

namespace A031377.P10906376912715100102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (3 * n + 2)

end

end A031377.P10906376912715100102

namespace A031377

/-- `A182986(3*n+2)` -/
def P10906376912715100102.Spec : Prop :=
  ∀ n, P10906376912715100102.a n = A031377 (n + 1)

end A031377

/-!
# A031378: a(n) = prime(4*n - 2).

The programs for A031378, the canonical program `A031378.P701728384603288061` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031378 has offset 1).

The definition of A031378 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(4*(n+1)-2)` (program `A031378.P701728384603288061`, by `A031378.P701728384603288061.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031378.P7182389519507571766

`A031215(2*n+1)`
-/

namespace A031378.P7182389519507571766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (2 * n + 1)

end

end A031378.P7182389519507571766

namespace A031378

/-- `A031215(2*n+1)` -/
def P7182389519507571766.Spec : Prop :=
  ∀ n, P7182389519507571766.a n = A031378 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7182389519507571766.correct : P7182389519507571766.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031378] [A031378.P7182389519507571766.a, A031378.P701728384603288061.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031378

/-! ## A031378.P701728384603288061

`A000040(4*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031378

/-- `A000040(4*(n+1)-2)` -/
def P701728384603288061.Spec : Prop :=
  ∀ n, P701728384603288061.a n = A031378 (n + 1)

theorem P701728384603288061.correct : P701728384603288061.Spec := by
  intro n
  simp only [A031378, Nat.add_sub_cancel]

end A031378

/-! ## A031378.P10951429204273475008

`∪[A031382(n+1), A031912(n+1)]`
-/

namespace A031378.P10951429204273475008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031378.P10951429204273475008

namespace A031378

/-- `∪[A031382(n+1), A031912(n+1)]` -/
def P10951429204273475008.Spec : Prop :=
  ∀ n, (P10951429204273475008.a n : ℤ) = A031378 (n + 1)

end A031378

/-! ## A031378.P16587132798674615432

`A060192(2*n)`
-/

namespace A031378.P16587132798674615432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 (2 * n)

end

end A031378.P16587132798674615432

namespace A031378

/-- `A060192(2*n)` -/
def P16587132798674615432.Spec : Prop :=
  ∀ n, P16587132798674615432.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P7751654511931189486

`A001748(A016825(n))/3`
-/

namespace A031378.P7751654511931189486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A016825 n).toNat : ℚ) / 3

end

end A031378.P7751654511931189486

namespace A031378

/-- `A001748(A016825(n))/3` -/
def P7751654511931189486.Spec : Prop :=
  ∀ n, P7751654511931189486.a n = (A031378 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7751654511931189486.correct : P7751654511931189486.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031378] [A031378.P7751654511931189486.a, A031378.P701728384603288061.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A016825, A016825.P4712696052905976233.a]

end A031378

/-! ## A031378.P16431059969565142932

`∩[A031215(n+1), A060192(n)]`
-/

namespace A031378.P16431059969565142932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031378.P16431059969565142932

namespace A031378

/-- `∩[A031215(n+1), A060192(n)]` -/
def P16431059969565142932.Spec : Prop :=
  ∀ n, (P16431059969565142932.a n : ℤ) = A031378 (n + 1)

end A031378

/-! ## A031378.P4198215580051659898

`∩[A060192(n), A066207(n+1)]`
-/

namespace A031378.P4198215580051659898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031378.P4198215580051659898

namespace A031378

/-- `∩[A060192(n), A066207(n+1)]` -/
def P4198215580051659898.Spec : Prop :=
  ∀ n, (P4198215580051659898.a n : ℤ) = A031378 (n + 1)

end A031378

/-! ## A031378.P13345206443399976595

`A004139(A008574(n))`
-/

namespace A031378.P13345206443399976595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008574 n).toNat

end

end A031378.P13345206443399976595

namespace A031378

/-- `A004139(A008574(n))` -/
def P13345206443399976595.Spec : Prop :=
  ∀ n, P13345206443399976595.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P12615859552693730629

`A008578(record[xor(3, n)])`
-/

namespace A031378.P12615859552693730629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031378.P12615859552693730629

namespace A031378

/-- `A008578(record[xor(3, n)])` -/
def P12615859552693730629.Spec : Prop :=
  ∀ n, P12615859552693730629.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P10571151821647710939

`A065091(1+4*n)`
-/

namespace A031378.P10571151821647710939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 4 * n)

end

end A031378.P10571151821647710939

namespace A031378

/-- `A065091(1+4*n)` -/
def P10571151821647710939.Spec : Prop :=
  ∀ n, P10571151821647710939.a n = A031378 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10571151821647710939.correct : P10571151821647710939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031378] [A031378.P10571151821647710939.a, A031378.P701728384603288061.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031378

/-! ## A031378.P9719386293426191581

`A158611(4*(n+1))`
-/

namespace A031378.P9719386293426191581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (4 * (n + 1))

end

end A031378.P9719386293426191581

namespace A031378

/-- `A158611(4*(n+1))` -/
def P9719386293426191581.Spec : Prop :=
  ∀ n, P9719386293426191581.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P8408847954598140046

`A006005(4*n+2)`
-/

namespace A031378.P8408847954598140046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (4 * n + 2)

end

end A031378.P8408847954598140046

namespace A031378

/-- `A006005(4*n+2)` -/
def P8408847954598140046.Spec : Prop :=
  ∀ n, P8408847954598140046.a n = A031378 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8408847954598140046.correct : P8408847954598140046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031378] [A031378.P8408847954598140046.a, A031378.P701728384603288061.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031378

/-! ## A031378.P14343573278612917455

`A062720(4*n+2)`
-/

namespace A031378.P14343573278612917455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (4 * n + 2)

end

end A031378.P14343573278612917455

namespace A031378

/-- `A062720(4*n+2)` -/
def P14343573278612917455.Spec : Prop :=
  ∀ n, P14343573278612917455.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P7990917654855410224

`A161847(4*n+2)`
-/

namespace A031378.P7990917654855410224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (4 * n + 2)

end

end A031378.P7990917654855410224

namespace A031378

/-- `A161847(4*n+2)` -/
def P7990917654855410224.Spec : Prop :=
  ∀ n, P7990917654855410224.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P14216136317991072221

`A273960(4*n+2)`
-/

namespace A031378.P14216136317991072221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (4 * n + 2)

end

end A031378.P14216136317991072221

namespace A031378

/-- `A273960(4*n+2)` -/
def P14216136317991072221.Spec : Prop :=
  ∀ n, P14216136317991072221.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P2336811485599120354

`A318871(4*n+2)`
-/

namespace A031378.P2336811485599120354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (4 * n + 2)

end

end A031378.P2336811485599120354

namespace A031378

/-- `A318871(4*n+2)` -/
def P2336811485599120354.Spec : Prop :=
  ∀ n, P2336811485599120354.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P7886254839398508606

`A330225(4*n+2)`
-/

namespace A031378.P7886254839398508606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (4 * n + 2)

end

end A031378.P7886254839398508606

namespace A031378

/-- `A330225(4*n+2)` -/
def P7886254839398508606.Spec : Prop :=
  ∀ n, P7886254839398508606.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P11302010038597923939

`A350171(4*n+2)`
-/

namespace A031378.P11302010038597923939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (4 * n + 2)

end

end A031378.P11302010038597923939

namespace A031378

/-- `A350171(4*n+2)` -/
def P11302010038597923939.Spec : Prop :=
  ∀ n, P11302010038597923939.a n = A031378 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11302010038597923939.correct : P11302010038597923939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031378] [A031378.P11302010038597923939.a, A031378.P701728384603288061.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A350171, A350171.P13869261041356617048.a]

end A031378

/-! ## A031378.P2423405001935914325

`A350173(4*n+2)`
-/

namespace A031378.P2423405001935914325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350173 (4 * n + 2)

end

end A031378.P2423405001935914325

namespace A031378

/-- `A350173(4*n+2)` -/
def P2423405001935914325.Spec : Prop :=
  ∀ n, P2423405001935914325.a n = A031378 (n + 1)

end A031378

/-! ## A031378.P16195768139962546392

`A182986(3*(n+1)+n)`
-/

namespace A031378.P16195768139962546392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (3 * (n + 1) + n)

end

end A031378.P16195768139962546392

namespace A031378

/-- `A182986(3*(n+1)+n)` -/
def P16195768139962546392.Spec : Prop :=
  ∀ n, P16195768139962546392.a n = A031378 (n + 1)

end A031378

/-!
# A031379: a(n) = prime(5*n - 2).

The programs for A031379, the canonical program `A031379.P15124732238001696136` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031379 has offset 1).

The definition of A031379 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(5*(n+1)-2)` (program `A031379.P15124732238001696136`, by `A031379.P15124732238001696136.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031379.P15124732238001696136

`A000040(5*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031379

/-- `A000040(5*(n+1)-2)` -/
def P15124732238001696136.Spec : Prop :=
  ∀ n, P15124732238001696136.a n = A031379 (n + 1)

theorem P15124732238001696136.correct : P15124732238001696136.Spec := by
  intro n
  simp only [A031379, Nat.add_sub_cancel]

end A031379

/-! ## A031379.P11553635578591015333

`∪[A031384(n+1), A031917(n+1)]`
-/

namespace A031379.P11553635578591015333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031379.P11553635578591015333

namespace A031379

/-- `∪[A031384(n+1), A031917(n+1)]` -/
def P11553635578591015333.Spec : Prop :=
  ∀ n, (P11553635578591015333.a n : ℤ) = A031379 (n + 1)

end A031379

/-! ## A031379.P18214959282378897042

`A108719(A008706(n))`
-/

namespace A031379.P18214959282378897042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008706 n).toNat

end

end A031379.P18214959282378897042

namespace A031379

/-- `A108719(A008706(n))` -/
def P18214959282378897042.Spec : Prop :=
  ∀ n, P18214959282378897042.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P9894081582397225955

`A046022(5*(1+n))`
-/

namespace A031379.P9894081582397225955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (5 * (1 + n))

end

end A031379.P9894081582397225955

namespace A031379

/-- `A046022(5*(1+n))` -/
def P9894081582397225955.Spec : Prop :=
  ∀ n, P9894081582397225955.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P5015924754674306048

`A158611(5*(n+1))`
-/

namespace A031379.P5015924754674306048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (5 * (n + 1))

end

end A031379.P5015924754674306048

namespace A031379

/-- `A158611(5*(n+1))` -/
def P5015924754674306048.Spec : Prop :=
  ∀ n, P5015924754674306048.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P15685326466711162538

`A215848(1+5*n)`
-/

namespace A031379.P15685326466711162538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 5 * n)

end

end A031379.P15685326466711162538

namespace A031379

/-- `A215848(1+5*n)` -/
def P15685326466711162538.Spec : Prop :=
  ∀ n, P15685326466711162538.a n = A031379 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15685326466711162538.correct : P15685326466711162538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031379] [A031379.P15685326466711162538.a, A031379.P15124732238001696136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031379

/-! ## A031379.P12190392593336779199

`A335402(5*(n+1))`
-/

namespace A031379.P12190392593336779199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (5 * (n + 1))

end

end A031379.P12190392593336779199

namespace A031379

/-- `A335402(5*(n+1))` -/
def P12190392593336779199.Spec : Prop :=
  ∀ n, P12190392593336779199.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P12405960422359268521

`A045344(5*n+2)`
-/

namespace A031379.P12405960422359268521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (5 * n + 2)

end

end A031379.P12405960422359268521

namespace A031379

/-- `A045344(5*n+2)` -/
def P12405960422359268521.Spec : Prop :=
  ∀ n, P12405960422359268521.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P7172801959148942383

`A065091(5*n+2)`
-/

namespace A031379.P7172801959148942383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (5 * n + 2)

end

end A031379.P7172801959148942383

namespace A031379

/-- `A065091(5*n+2)` -/
def P7172801959148942383.Spec : Prop :=
  ∀ n, P7172801959148942383.a n = A031379 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7172801959148942383.correct : P7172801959148942383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031379] [A031379.P7172801959148942383.a, A031379.P15124732238001696136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031379

/-! ## A031379.P12150872924023483240

`A006005(5*n+3)`
-/

namespace A031379.P12150872924023483240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (5 * n + 3)

end

end A031379.P12150872924023483240

namespace A031379

/-- `A006005(5*n+3)` -/
def P12150872924023483240.Spec : Prop :=
  ∀ n, P12150872924023483240.a n = A031379 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12150872924023483240.correct : P12150872924023483240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031379] [A031379.P12150872924023483240.a, A031379.P15124732238001696136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031379

/-! ## A031379.P10686835555777431750

`A008578(5*n+4)`
-/

namespace A031379.P10686835555777431750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (5 * n + 4)

end

end A031379.P10686835555777431750

namespace A031379

/-- `A008578(5*n+4)` -/
def P10686835555777431750.Spec : Prop :=
  ∀ n, P10686835555777431750.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P18443925725073904855

`A175787(5*n+4)`
-/

namespace A031379.P18443925725073904855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (5 * n + 4)

end

end A031379.P18443925725073904855

namespace A031379

/-- `A175787(5*n+4)` -/
def P18443925725073904855.Spec : Prop :=
  ∀ n, P18443925725073904855.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P2841012688836149573

`A040976(A016885(n))+2`
-/

namespace A031379.P2841012688836149573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A016885 n).toNat + 2

end

end A031379.P2841012688836149573

namespace A031379

/-- `A040976(A016885(n))+2` -/
def P2841012688836149573.Spec : Prop :=
  ∀ n, P2841012688836149573.a n = A031379 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2841012688836149573.correct : P2841012688836149573.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031379] [A031379.P2841012688836149573.a, A031379.P15124732238001696136.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016885, A016885.P12442016633976001399.a, A040976, A040976.P11599754272797435513.a]

end A031379

/-! ## A031379.P1405397806337655591

`record[A000040(A185452(n+1))]`
-/

namespace A031379.P1405397806337655591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A185452 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031379.P1405397806337655591

namespace A031379

/-- `record[A000040(A185452(n+1))]` -/
def P1405397806337655591.Spec : Prop :=
  ∀ n, P1405397806337655591.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P17416730252022178576

`record[A000040(A074067(n+2)+1)]`
-/

namespace A031379.P17416730252022178576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A074067 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031379.P17416730252022178576

namespace A031379

/-- `record[A000040(A074067(n+2)+1)]` -/
def P17416730252022178576.Spec : Prop :=
  ∀ n, P17416730252022178576.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P1372469547839141249

`record[A000040(A241155(n+1)+2)]`
-/

namespace A031379.P1372469547839141249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A241155 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031379.P1372469547839141249

namespace A031379

/-- `record[A000040(A241155(n+1)+2)]` -/
def P1372469547839141249.Spec : Prop :=
  ∀ n, P1372469547839141249.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P16699688787170777158

`A182986(A008588(n+1)-(n+2))`
-/

namespace A031379.P16699688787170777158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A008588 (n + 1) - (n + 2 : ℤ)).toNat

end

end A031379.P16699688787170777158

namespace A031379

/-- `A182986(A008588(n+1)-(n+2))` -/
def P16699688787170777158.Spec : Prop :=
  ∀ n, P16699688787170777158.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P12201772619153844420

`A067747(5*(2*n+1))`
-/

namespace A031379.P12201772619153844420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (5 * (2 * n + 1))

end

end A031379.P12201772619153844420

namespace A031379

/-- `A067747(5*(2*n+1))` -/
def P12201772619153844420.Spec : Prop :=
  ∀ n, P12201772619153844420.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P7708068174913853361

`A109763(5*(2*n+1))`
-/

namespace A031379.P7708068174913853361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (5 * (2 * n + 1))

end

end A031379.P7708068174913853361

namespace A031379

/-- `A109763(5*(2*n+1))` -/
def P7708068174913853361.Spec : Prop :=
  ∀ n, P7708068174913853361.a n = A031379 (n + 1)

end A031379

/-! ## A031379.P4815630179023469088

`A129767(5*(2*n+1))`
-/

namespace A031379.P4815630179023469088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (5 * (2 * n + 1))

end

end A031379.P4815630179023469088

namespace A031379

/-- `A129767(5*(2*n+1))` -/
def P4815630179023469088.Spec : Prop :=
  ∀ n, P4815630179023469088.a n = A031379 (n + 1)

end A031379

/-!
# A031380: a(n) = prime(6*n - 2).

The programs for A031380, the canonical program `A031380.P15909299554830182336` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031380 has offset 1).

The definition of A031380 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*(n+1)-2)` (program `A031380.P15909299554830182336`, by `A031380.P15909299554830182336.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031380.P15909299554830182336

`A000040(6*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031380

/-- `A000040(6*(n+1)-2)` -/
def P15909299554830182336.Spec : Prop :=
  ∀ n, P15909299554830182336.a n = A031380 (n + 1)

theorem P15909299554830182336.correct : P15909299554830182336.Spec := by
  intro n
  simp only [A031380, Nat.add_sub_cancel]

end A031380

/-! ## A031380.P7403523942630660826

`A031377((1+n)*2)`
-/

namespace A031380.P7403523942630660826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 ((1 + n) * 2)

end

end A031380.P7403523942630660826

namespace A031380

/-- `A031377((1+n)*2)` -/
def P7403523942630660826.Spec : Prop :=
  ∀ n, P7403523942630660826.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7403523942630660826.correct : P7403523942630660826.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P7403523942630660826.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031377, A031377.P14585949674201147163.a]

end A031380

/-! ## A031380.P6194291155192674287

`A091738(2*(1+n))`
-/

namespace A031380.P6194291155192674287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091738 (2 * (1 + n))

end

end A031380.P6194291155192674287

namespace A031380

/-- `A091738(2*(1+n))` -/
def P6194291155192674287.Spec : Prop :=
  ∀ n, P6194291155192674287.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P7659257677581989487

`∩[A031377(n+1), A091738(n+1)]`
-/

namespace A031380.P7659257677581989487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031380.P7659257677581989487

namespace A031380

/-- `∩[A031377(n+1), A091738(n+1)]` -/
def P7659257677581989487.Spec : Prop :=
  ∀ n, (P7659257677581989487.a n : ℤ) = A031380 (n + 1)

end A031380

/-! ## A031380.P9537328967170474908

`A031215(2+3*n)`
-/

namespace A031380.P9537328967170474908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (2 + 3 * n)

end

end A031380.P9537328967170474908

namespace A031380

/-- `A031215(2+3*n)` -/
def P9537328967170474908.Spec : Prop :=
  ∀ n, P9537328967170474908.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9537328967170474908.correct : P9537328967170474908.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P9537328967170474908.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031380

/-! ## A031380.P996564912937967025

`A055670(6*n+4)-1`
-/

namespace A031380.P996564912937967025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (6 * n + 4) - 1

end

end A031380.P996564912937967025

namespace A031380

/-- `A055670(6*n+4)-1` -/
def P996564912937967025.Spec : Prop :=
  ∀ n, P996564912937967025.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P13823115311287007980

`A001748(6*n+4)/3`
-/

namespace A031380.P13823115311287007980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (6 * n + 4) : ℚ) / 3

end

end A031380.P13823115311287007980

namespace A031380

/-- `A001748(6*n+4)/3` -/
def P13823115311287007980.Spec : Prop :=
  ∀ n, P13823115311287007980.a n = (A031380 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13823115311287007980.correct : P13823115311287007980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031380] [A031380.P13823115311287007980.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031380

/-! ## A031380.P8413003343136740295

`∩[A031215(n+1), A031377(n+1)]`
-/

namespace A031380.P8413003343136740295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031380.P8413003343136740295

namespace A031380

/-- `∩[A031215(n+1), A031377(n+1)]` -/
def P8413003343136740295.Spec : Prop :=
  ∀ n, (P8413003343136740295.a n : ℤ) = A031380 (n + 1)

end A031380

/-! ## A031380.P5019486177662260407

`∩[A031377(n+1), A066207(n+1)]`
-/

namespace A031380.P5019486177662260407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031380.P5019486177662260407

namespace A031380

/-- `∩[A031377(n+1), A066207(n+1)]` -/
def P5019486177662260407.Spec : Prop :=
  ∀ n, (P5019486177662260407.a n : ℤ) = A031380 (n + 1)

end A031380

/-! ## A031380.P11967312234905197348

`A004139(2+6*n)`
-/

namespace A031380.P11967312234905197348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (2 + 6 * n)

end

end A031380.P11967312234905197348

namespace A031380

/-- `A004139(2+6*n)` -/
def P11967312234905197348.Spec : Prop :=
  ∀ n, P11967312234905197348.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P626162928312282519

`A215848(2+6*n)`
-/

namespace A031380.P626162928312282519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (2 + 6 * n)

end

end A031380.P626162928312282519

namespace A031380

/-- `A215848(2+6*n)` -/
def P626162928312282519.Spec : Prop :=
  ∀ n, P626162928312282519.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P626162928312282519.correct : P626162928312282519.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P626162928312282519.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031380

/-! ## A031380.P16646776437390847127

`A045319(3+n*6)`
-/

namespace A031380.P16646776437390847127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (3 + n * 6)

end

end A031380.P16646776437390847127

namespace A031380

/-- `A045319(3+n*6)` -/
def P16646776437390847127.Spec : Prop :=
  ∀ n, P16646776437390847127.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P5585073749112162815

`A045344(6*n+3)`
-/

namespace A031380.P5585073749112162815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (6 * n + 3)

end

end A031380.P5585073749112162815

namespace A031380

/-- `A045344(6*n+3)` -/
def P5585073749112162815.Spec : Prop :=
  ∀ n, P5585073749112162815.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P12729324317623224221

`A065091(6*n+3)`
-/

namespace A031380.P12729324317623224221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (6 * n + 3)

end

end A031380.P12729324317623224221

namespace A031380

/-- `A065091(6*n+3)` -/
def P12729324317623224221.Spec : Prop :=
  ∀ n, P12729324317623224221.a n = A031380 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12729324317623224221.correct : P12729324317623224221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031380] [A031380.P12729324317623224221.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031380

/-! ## A031380.P1253427125258555511

`A140475(6*n+3)`
-/

namespace A031380.P1253427125258555511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (6 * n + 3)

end

end A031380.P1253427125258555511

namespace A031380

/-- `A140475(6*n+3)` -/
def P1253427125258555511.Spec : Prop :=
  ∀ n, P1253427125258555511.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P12668748324934552755

`A093515(6*(2*n+1))`
-/

namespace A031380.P12668748324934552755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (6 * (2 * n + 1))

end

end A031380.P12668748324934552755

namespace A031380

/-- `A093515(6*(2*n+1))` -/
def P12668748324934552755.Spec : Prop :=
  ∀ n, P12668748324934552755.a n = A031380 (n + 1)

end A031380

/-! ## A031380.P4946664021674036076

`A006093(3*Δ[n²]+1)+1`
-/

namespace A031380.P4946664021674036076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (3 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 1).toNat + 1

end

end A031380.P4946664021674036076

namespace A031380

/-- `A006093(3*Δ[n²]+1)+1` -/
def P4946664021674036076.Spec : Prop :=
  ∀ n, P4946664021674036076.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4946664021674036076.correct : P4946664021674036076.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P4946664021674036076.f1, A031380.P4946664021674036076.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031380

/-! ## A031380.P2190367976912575864

`A040976(3*(2*n+1)+1)+2`
-/

namespace A031380.P2190367976912575864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (3 * (2 * n + 1) + 1) + 2

end

end A031380.P2190367976912575864

namespace A031380

/-- `A040976(3*(2*n+1)+1)+2` -/
def P2190367976912575864.Spec : Prop :=
  ∀ n, P2190367976912575864.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2190367976912575864.correct : P2190367976912575864.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P2190367976912575864.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031380

/-! ## A031380.P6422598285270096216

`A008864(2*n+4*(n+1))-1`
-/

namespace A031380.P6422598285270096216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (2 * n + 4 * (n + 1)) - 1

end

end A031380.P6422598285270096216

namespace A031380

/-- `A008864(2*n+4*(n+1))-1` -/
def P6422598285270096216.Spec : Prop :=
  ∀ n, P6422598285270096216.a n = A031380 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6422598285270096216.correct : P6422598285270096216.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031380] [A031380.P6422598285270096216.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031380

/-! ## A031380.P16198996189823011378

`A090417(A016921(n))`
-/

namespace A031380.P16198996189823011378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A016921 n).toNat

end

end A031380.P16198996189823011378

namespace A031380

/-- `A090417(A016921(n))` -/
def P16198996189823011378.Spec : Prop :=
  ∀ n, P16198996189823011378.a n = A031380 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16198996189823011378.correct : P16198996189823011378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031380] [A031380.P16198996189823011378.a, A031380.P15909299554830182336.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016921, A016921.P18318603358862595186.a, A090417, A090417.P16595927855475938041.a]

end A031380

/-!
# A031381: a(n) = prime(7*n - 2).

The programs for A031381, the canonical program `A031381.P8878317618231561466` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031381 has offset 1).

The definition of A031381 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1)-2)` (program `A031381.P8878317618231561466`, by `A031381.P8878317618231561466.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031381.P8878317618231561466

`A000040(7*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031381

/-- `A000040(7*(n+1)-2)` -/
def P8878317618231561466.Spec : Prop :=
  ∀ n, P8878317618231561466.a n = A031381 (n + 1)

theorem P8878317618231561466.correct : P8878317618231561466.Spec := by
  intro n
  simp only [A031381, Nat.add_sub_cancel]

end A031381

/-! ## A031381.P4365240931444153468

`A001749(A017041(n))/4`
-/

namespace A031381.P4365240931444153468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017041 n).toNat : ℚ) / 4

end

end A031381.P4365240931444153468

namespace A031381

/-- `A001749(A017041(n))/4` -/
def P4365240931444153468.Spec : Prop :=
  ∀ n, P4365240931444153468.a n = (A031381 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4365240931444153468.correct : P4365240931444153468.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031381] [A031381.P4365240931444153468.a, A031381.P8878317618231561466.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017041, A017041.P2403978402019689245.a]

end A031381

/-! ## A031381.P3117860562668869963

`A156037(A016969(n)+n)+1`
-/

namespace A031381.P3117860562668869963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A016969 n + (n : ℤ)).toNat + 1

end

end A031381.P3117860562668869963

namespace A031381

/-- `A156037(A016969(n)+n)+1` -/
def P3117860562668869963.Spec : Prop :=
  ∀ n, P3117860562668869963.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P9866891678523642942

`A004139(7*n+3)`
-/

namespace A031381.P9866891678523642942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (7 * n + 3)

end

end A031381.P9866891678523642942

namespace A031381

/-- `A004139(7*n+3)` -/
def P9866891678523642942.Spec : Prop :=
  ∀ n, P9866891678523642942.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P5672600059444907447

`A215848(7*n+3)`
-/

namespace A031381.P5672600059444907447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (7 * n + 3)

end

end A031381.P5672600059444907447

namespace A031381

/-- `A215848(7*n+3)` -/
def P5672600059444907447.Spec : Prop :=
  ∀ n, P5672600059444907447.a n = A031381 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5672600059444907447.correct : P5672600059444907447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031381] [A031381.P5672600059444907447.a, A031381.P8878317618231561466.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031381

/-! ## A031381.P2813754845930449279

`A065091(7*n+4)`
-/

namespace A031381.P2813754845930449279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (7 * n + 4)

end

end A031381.P2813754845930449279

namespace A031381

/-- `A065091(7*n+4)` -/
def P2813754845930449279.Spec : Prop :=
  ∀ n, P2813754845930449279.a n = A031381 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2813754845930449279.correct : P2813754845930449279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031381] [A031381.P2813754845930449279.a, A031381.P8878317618231561466.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031381

/-! ## A031381.P14565822389332936924

`A045319(A017029(n))`
-/

namespace A031381.P14565822389332936924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017029 n).toNat

end

end A031381.P14565822389332936924

namespace A031381

/-- `A045319(A017029(n))` -/
def P14565822389332936924.Spec : Prop :=
  ∀ n, P14565822389332936924.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P18032131546300898036

`A090417(A017005(n))`
-/

namespace A031381.P18032131546300898036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017005 n).toNat

end

end A031381.P18032131546300898036

namespace A031381

/-- `A090417(A017005(n))` -/
def P18032131546300898036.Spec : Prop :=
  ∀ n, P18032131546300898036.a n = A031381 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18032131546300898036.correct : P18032131546300898036.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031381] [A031381.P18032131546300898036.a, A031381.P8878317618231561466.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017005, A017005.P14585839201288811509.a, A090417, A090417.P16595927855475938041.a]

end A031381

/-! ## A031381.P5880966943876879662

`A157996(A022144(n)-n)`
-/

namespace A031381.P5880966943876879662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (A022144 n - (n : ℤ)).toNat

end

end A031381.P5880966943876879662

namespace A031381

/-- `A157996(A022144(n)-n)` -/
def P5880966943876879662.Spec : Prop :=
  ∀ n, P5880966943876879662.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P14162263574730588014

`A046022(7*(n+1))`
-/

namespace A031381.P14162263574730588014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (7 * (n + 1))

end

end A031381.P14162263574730588014

namespace A031381

/-- `A046022(7*(n+1))` -/
def P14162263574730588014.Spec : Prop :=
  ∀ n, P14162263574730588014.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P10001885340888307766

`A158611((1+n)*7)`
-/

namespace A031381.P10001885340888307766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 ((1 + n) * 7)

end

end A031381.P10001885340888307766

namespace A031381

/-- `A158611((1+n)*7)` -/
def P10001885340888307766.Spec : Prop :=
  ∀ n, P10001885340888307766.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P7838663252055173584

`A161346(7*(n+1))`
-/

namespace A031381.P7838663252055173584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (7 * (n + 1))

end

end A031381.P7838663252055173584

namespace A031381

/-- `A161346(7*(n+1))` -/
def P7838663252055173584.Spec : Prop :=
  ∀ n, P7838663252055173584.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P5028829861941287465

`A193339(7*(n+1))`
-/

namespace A031381.P5028829861941287465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (7 * (n + 1))

end

end A031381.P5028829861941287465

namespace A031381

/-- `A193339(7*(n+1))` -/
def P5028829861941287465.Spec : Prop :=
  ∀ n, P5028829861941287465.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P13655296512148854583

`A335402(7*(n+1))`
-/

namespace A031381.P13655296512148854583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (7 * (n + 1))

end

end A031381.P13655296512148854583

namespace A031381

/-- `A335402(7*(n+1))` -/
def P13655296512148854583.Spec : Prop :=
  ∀ n, P13655296512148854583.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P10755273751806686348

`A006005(7*n+5)`
-/

namespace A031381.P10755273751806686348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (7 * n + 5)

end

end A031381.P10755273751806686348

namespace A031381

/-- `A006005(7*n+5)` -/
def P10755273751806686348.Spec : Prop :=
  ∀ n, P10755273751806686348.a n = A031381 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10755273751806686348.correct : P10755273751806686348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031381] [A031381.P10755273751806686348.a, A031381.P8878317618231561466.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031381

/-! ## A031381.P10609539189037243125

`A008578(7*n+6)`
-/

namespace A031381.P10609539189037243125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 * n + 6)

end

end A031381.P10609539189037243125

namespace A031381

/-- `A008578(7*n+6)` -/
def P10609539189037243125.Spec : Prop :=
  ∀ n, P10609539189037243125.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P2549757288328428835

`A182986(7*n+6)`
-/

namespace A031381.P2549757288328428835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (7 * n + 6)

end

end A031381.P2549757288328428835

namespace A031381

/-- `A182986(7*n+6)` -/
def P2549757288328428835.Spec : Prop :=
  ∀ n, P2549757288328428835.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P18393308481177767147

`A066050(A017005(n+1))`
-/

namespace A031381.P18393308481177767147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (A017005 (n + 1)).toNat

end

end A031381.P18393308481177767147

namespace A031381

/-- `A066050(A017005(n+1))` -/
def P18393308481177767147.Spec : Prop :=
  ∀ n, P18393308481177767147.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P5757528853677209081

`A067126(A016993(n+1))`
-/

namespace A031381.P5757528853677209081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (A016993 (n + 1)).toNat

end

end A031381.P5757528853677209081

namespace A031381

/-- `A067126(A016993(n+1))` -/
def P5757528853677209081.Spec : Prop :=
  ∀ n, P5757528853677209081.a n = A031381 (n + 1)

end A031381

/-! ## A031381.P15217272954837888610

`A111688(7*(2*n+1))`
-/

namespace A031381.P15217272954837888610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111688 (7 * (2 * n + 1))

end

end A031381.P15217272954837888610

namespace A031381

/-- `A111688(7*(2*n+1))` -/
def P15217272954837888610.Spec : Prop :=
  ∀ n, P15217272954837888610.a n = A031381 (n + 1)

end A031381

/-!
# A031382: a(n) = prime(8*n - 2).

The programs for A031382, the canonical program `A031382.P15470646938025085887` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031382 has offset 1).

The definition of A031382 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-2)` (program `A031382.P15470646938025085887`, by `A031382.P15470646938025085887.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031382.P15470646938025085887

`A000040(8*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031382

/-- `A000040(8*(n+1)-2)` -/
def P15470646938025085887.Spec : Prop :=
  ∀ n, P15470646938025085887.a n = A031382 (n + 1)

theorem P15470646938025085887.correct : P15470646938025085887.Spec := by
  intro n
  simp only [A031382, Nat.add_sub_cancel]

end A031382

/-! ## A031382.P105292495758957666

`A031378(2*(1+n))`
-/

namespace A031382.P105292495758957666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031378 (2 * (1 + n))

end

end A031382.P105292495758957666

namespace A031382

/-- `A031378(2*(1+n))` -/
def P105292495758957666.Spec : Prop :=
  ∀ n, P105292495758957666.a n = A031382 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P105292495758957666.correct : P105292495758957666.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031382] [A031382.P105292495758957666.a, A031382.P15470646938025085887.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031378, A031378.P701728384603288061.a]

end A031382

/-! ## A031382.P11429617446977379059

`A060192(4*n+2)`
-/

namespace A031382.P11429617446977379059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060192 (4 * n + 2)

end

end A031382.P11429617446977379059

namespace A031382

/-- `A060192(4*n+2)` -/
def P11429617446977379059.Spec : Prop :=
  ∀ n, P11429617446977379059.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P14083998244360037561

`A031215(3+n*4)`
-/

namespace A031382.P14083998244360037561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (3 + n * 4)

end

end A031382.P14083998244360037561

namespace A031382

/-- `A031215(3+n*4)` -/
def P14083998244360037561.Spec : Prop :=
  ∀ n, P14083998244360037561.a n = A031382 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14083998244360037561.correct : P14083998244360037561.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031382] [A031382.P14083998244360037561.a, A031382.P15470646938025085887.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031382

/-! ## A031382.P7107021138708506629

`A001749(A017137(n))/4`
-/

namespace A031382.P7107021138708506629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A017137 n).toNat : ℚ) / 4

end

end A031382.P7107021138708506629

namespace A031382

/-- `A001749(A017137(n))/4` -/
def P7107021138708506629.Spec : Prop :=
  ∀ n, P7107021138708506629.a n = (A031382 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7107021138708506629.correct : P7107021138708506629.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031382] [A031382.P7107021138708506629.a, A031382.P15470646938025085887.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, A017137, A017137.P18352355205687682311.a]

end A031382

/-! ## A031382.P7984206544301106234

`A071621(A022144(n))`
-/

namespace A031382.P7984206544301106234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A022144 n).toNat

end

end A031382.P7984206544301106234

namespace A031382

/-- `A071621(A022144(n))` -/
def P7984206544301106234.Spec : Prop :=
  ∀ n, P7984206544301106234.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P15722993950777136582

`A078138(A133655(n))`
-/

namespace A031382.P15722993950777136582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (A133655 n).toNat

end

end A031382.P15722993950777136582

namespace A031382

/-- `A078138(A133655(n))` -/
def P15722993950777136582.Spec : Prop :=
  ∀ n, P15722993950777136582.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P7758400758596220472

`A008578(record[xor(7, n)])`
-/

namespace A031382.P7758400758596220472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031382.P7758400758596220472

namespace A031382

/-- `A008578(record[xor(7, n)])` -/
def P7758400758596220472.Spec : Prop :=
  ∀ n, P7758400758596220472.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P16784431663137535768

`A046022(8*(n+1))`
-/

namespace A031382.P16784431663137535768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (8 * (n + 1))

end

end A031382.P16784431663137535768

namespace A031382

/-- `A046022(8*(n+1))` -/
def P16784431663137535768.Spec : Prop :=
  ∀ n, P16784431663137535768.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P8108315941332596802

`A158611(8*(n+1))`
-/

namespace A031382.P8108315941332596802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (8 * (n + 1))

end

end A031382.P8108315941332596802

namespace A031382

/-- `A158611(8*(n+1))` -/
def P8108315941332596802.Spec : Prop :=
  ∀ n, P8108315941332596802.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P9011207614096197463

`A161346(8*(n+1))`
-/

namespace A031382.P9011207614096197463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (8 * (n + 1))

end

end A031382.P9011207614096197463

namespace A031382

/-- `A161346(8*(n+1))` -/
def P9011207614096197463.Spec : Prop :=
  ∀ n, P9011207614096197463.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P10889343661666780583

`A193339(8*(n+1))`
-/

namespace A031382.P10889343661666780583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (8 * (n + 1))

end

end A031382.P10889343661666780583

namespace A031382

/-- `A193339(8*(n+1))` -/
def P10889343661666780583.Spec : Prop :=
  ∀ n, P10889343661666780583.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P4277551636390970413

`A335402(8*(n+1))`
-/

namespace A031382.P4277551636390970413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (8 * (n + 1))

end

end A031382.P4277551636390970413

namespace A031382

/-- `A335402(8*(n+1))` -/
def P4277551636390970413.Spec : Prop :=
  ∀ n, P4277551636390970413.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P12457769401991952053

`A004139(8*n+4)`
-/

namespace A031382.P12457769401991952053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (8 * n + 4)

end

end A031382.P12457769401991952053

namespace A031382

/-- `A004139(8*n+4)` -/
def P12457769401991952053.Spec : Prop :=
  ∀ n, P12457769401991952053.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P11384238978514843865

`A173135(8*n+4)`
-/

namespace A031382.P11384238978514843865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (8 * n + 4)

end

end A031382.P11384238978514843865

namespace A031382

/-- `A173135(8*n+4)` -/
def P11384238978514843865.Spec : Prop :=
  ∀ n, P11384238978514843865.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P1964062819737503326

`A215848(8*n+4)`
-/

namespace A031382.P1964062819737503326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (8 * n + 4)

end

end A031382.P1964062819737503326

namespace A031382

/-- `A215848(8*n+4)` -/
def P1964062819737503326.Spec : Prop :=
  ∀ n, P1964062819737503326.a n = A031382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1964062819737503326.correct : P1964062819737503326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031382] [A031382.P1964062819737503326.a, A031382.P15470646938025085887.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031382

/-! ## A031382.P3429492956457979206

`record[A000040(xor(3, or(5, n)))]`
-/

namespace A031382.P3429492956457979206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.xor 3 (Nat.lor 5 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031382.P3429492956457979206

namespace A031382

/-- `record[A000040(xor(3, or(5, n)))]` -/
def P3429492956457979206.Spec : Prop :=
  ∀ n, P3429492956457979206.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P16306187262306195282

`record[A000040(lcm(4, n+1)+2)]`
-/

namespace A031382.P16306187262306195282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.lcm 4 (n + 1) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031382.P16306187262306195282

namespace A031382

/-- `record[A000040(lcm(4, n+1)+2)]` -/
def P16306187262306195282.Spec : Prop :=
  ∀ n, P16306187262306195282.a n = A031382 (n + 1)

end A031382

/-! ## A031382.P3941129822943692167

`A090417(A017101(n))`
-/

namespace A031382.P3941129822943692167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017101 n).toNat

end

end A031382.P3941129822943692167

namespace A031382

/-- `A090417(A017101(n))` -/
def P3941129822943692167.Spec : Prop :=
  ∀ n, P3941129822943692167.a n = A031382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3941129822943692167.correct : P3941129822943692167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031382] [A031382.P3941129822943692167.a, A031382.P15470646938025085887.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017101, A017101.P13562222580894225451.a, A090417, A090417.P16595927855475938041.a]

end A031382

/-! ## A031382.P13441590456556092311

`A045319(A004770(n+1))`
-/

namespace A031382.P13441590456556092311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A004770 (n + 1)).toNat

end

end A031382.P13441590456556092311

namespace A031382

/-- `A045319(A004770(n+1))` -/
def P13441590456556092311.Spec : Prop :=
  ∀ n, P13441590456556092311.a n = A031382 (n + 1)

end A031382

/-!
# A031383: a(n) = prime(9*n - 2).

The programs for A031383, the canonical program `A031383.P14648744335981175329` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031383 has offset 1).

The definition of A031383 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-2)` (program `A031383.P14648744335981175329`, by `A031383.P14648744335981175329.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031383.P14648744335981175329

`A000040(9*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031383

/-- `A000040(9*(n+1)-2)` -/
def P14648744335981175329.Spec : Prop :=
  ∀ n, P14648744335981175329.a n = A031383 (n + 1)

theorem P14648744335981175329.correct : P14648744335981175329.Spec := by
  intro n
  simp only [A031383, Nat.add_sub_cancel]

end A031383

/-! ## A031383.P6524979643640626513

`A031377((1+n)*3)`
-/

namespace A031383.P6524979643640626513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031377 ((1 + n) * 3)

end

end A031383.P6524979643640626513

namespace A031383

/-- `A031377((1+n)*3)` -/
def P6524979643640626513.Spec : Prop :=
  ∀ n, P6524979643640626513.a n = A031383 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6524979643640626513.correct : P6524979643640626513.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031383] [A031383.P6524979643640626513.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031377, A031377.P14585949674201147163.a]

end A031383

/-! ## A031383.P3054710707300455506

`A001748(A017245(n))/3`
-/

namespace A031383.P3054710707300455506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A017245 n).toNat : ℚ) / 3

end

end A031383.P3054710707300455506

namespace A031383

/-- `A001748(A017245(n))/3` -/
def P3054710707300455506.Spec : Prop :=
  ∀ n, P3054710707300455506.a n = (A031383 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3054710707300455506.correct : P3054710707300455506.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031383] [A031383.P3054710707300455506.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A017245, A017245.P13986592314876826789.a]

end A031383

/-! ## A031383.P11716700544147113599

`A156037(9*n+7)+1`
-/

namespace A031383.P11716700544147113599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (9 * n + 7) + 1

end

end A031383.P11716700544147113599

namespace A031383

/-- `A156037(9*n+7)+1` -/
def P11716700544147113599.Spec : Prop :=
  ∀ n, P11716700544147113599.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P18378793981595626229

`p?[dr(2*n)*p?[2*n+1]]`
-/

namespace A031383.P18378793981595626229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (2 * n : ℤ) * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A031383.P18378793981595626229

namespace A031383

/-- `p?[dr(2*n)*p?[2*n+1]]` -/
def P18378793981595626229.Spec : Prop :=
  ∀ n, (P18378793981595626229.a n : ℤ) = A031383 (n + 1)

end A031383

/-! ## A031383.P5751359269825947842

`A046022(9*(n+1))`
-/

namespace A031383.P5751359269825947842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (9 * (n + 1))

end

end A031383.P5751359269825947842

namespace A031383

/-- `A046022(9*(n+1))` -/
def P5751359269825947842.Spec : Prop :=
  ∀ n, P5751359269825947842.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P4610978663629287523

`A158611(9*(n+1))`
-/

namespace A031383.P4610978663629287523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (9 * (n + 1))

end

end A031383.P4610978663629287523

namespace A031383

/-- `A158611(9*(n+1))` -/
def P4610978663629287523.Spec : Prop :=
  ∀ n, P4610978663629287523.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P2297303604382884152

`A161346(9*(n+1))`
-/

namespace A031383.P2297303604382884152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (9 * (n + 1))

end

end A031383.P2297303604382884152

namespace A031383

/-- `A161346(9*(n+1))` -/
def P2297303604382884152.Spec : Prop :=
  ∀ n, P2297303604382884152.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P6879912748647294009

`A162788(9*(n+1))`
-/

namespace A031383.P6879912748647294009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (9 * (n + 1))

end

end A031383.P6879912748647294009

namespace A031383

/-- `A162788(9*(n+1))` -/
def P6879912748647294009.Spec : Prop :=
  ∀ n, P6879912748647294009.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P1316117697795978674

`A193339(9*(n+1))`
-/

namespace A031383.P1316117697795978674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193339 (9 * (n + 1))

end

end A031383.P1316117697795978674

namespace A031383

/-- `A193339(9*(n+1))` -/
def P1316117697795978674.Spec : Prop :=
  ∀ n, P1316117697795978674.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P5507014421207164987

`A335402(9*(n+1))`
-/

namespace A031383.P5507014421207164987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (9 * (n + 1))

end

end A031383.P5507014421207164987

namespace A031383

/-- `A335402(9*(n+1))` -/
def P5507014421207164987.Spec : Prop :=
  ∀ n, P5507014421207164987.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P18258274632884105699

`A004139(9*n+5)`
-/

namespace A031383.P18258274632884105699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (9 * n + 5)

end

end A031383.P18258274632884105699

namespace A031383

/-- `A004139(9*n+5)` -/
def P18258274632884105699.Spec : Prop :=
  ∀ n, P18258274632884105699.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P11348606740135417511

`A083249(9*n+7)`
-/

namespace A031383.P11348606740135417511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (9 * n + 7)

end

end A031383.P11348606740135417511

namespace A031383

/-- `A083249(9*n+7)` -/
def P11348606740135417511.Spec : Prop :=
  ∀ n, P11348606740135417511.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P14569812959896336613

`A008578(9*n+8)`
-/

namespace A031383.P14569812959896336613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (9 * n + 8)

end

end A031383.P14569812959896336613

namespace A031383

/-- `A008578(9*n+8)` -/
def P14569812959896336613.Spec : Prop :=
  ∀ n, P14569812959896336613.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P7916280726638672140

`A006093(9*n+7)+1`
-/

namespace A031383.P7916280726638672140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (9 * n + 7) + 1

end

end A031383.P7916280726638672140

namespace A031383

/-- `A006093(9*n+7)+1` -/
def P7916280726638672140.Spec : Prop :=
  ∀ n, P7916280726638672140.a n = A031383 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7916280726638672140.correct : P7916280726638672140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031383] [A031383.P7916280726638672140.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031383

/-! ## A031383.P9390942189876269253

`A040976(9*n+7)+2`
-/

namespace A031383.P9390942189876269253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (9 * n + 7) + 2

end

end A031383.P9390942189876269253

namespace A031383

/-- `A040976(9*n+7)+2` -/
def P9390942189876269253.Spec : Prop :=
  ∀ n, P9390942189876269253.a n = A031383 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9390942189876269253.correct : P9390942189876269253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031383] [A031383.P9390942189876269253.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031383

/-! ## A031383.P13157361169745415377

`A065091(8*n+6+n)`
-/

namespace A031383.P13157361169745415377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (8 * n + 6 + n)

end

end A031383.P13157361169745415377

namespace A031383

/-- `A065091(8*n+6+n)` -/
def P13157361169745415377.Spec : Prop :=
  ∀ n, P13157361169745415377.a n = A031383 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13157361169745415377.correct : P13157361169745415377.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031383] [A031383.P13157361169745415377.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031383

/-! ## A031383.P2897244005242780566

`abs(1-A008864(9*n+7))`
-/

namespace A031383.P2897244005242780566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A008864 (9 * n + 7)|

end

end A031383.P2897244005242780566

namespace A031383

/-- `abs(1-A008864(9*n+7))` -/
def P2897244005242780566.Spec : Prop :=
  ∀ n, P2897244005242780566.a n = A031383 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2897244005242780566.correct : P2897244005242780566.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031383] [A031383.P2897244005242780566.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031383

/-! ## A031383.P1624119275300761614

`A045319(A017233(n))`
-/

namespace A031383.P1624119275300761614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017233 n).toNat

end

end A031383.P1624119275300761614

namespace A031383

/-- `A045319(A017233(n))` -/
def P1624119275300761614.Spec : Prop :=
  ∀ n, P1624119275300761614.a n = A031383 (n + 1)

end A031383

/-! ## A031383.P9915858544429606879

`A090417(A017209(n))`
-/

namespace A031383.P9915858544429606879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017209 n).toNat

end

end A031383.P9915858544429606879

namespace A031383

/-- `A090417(A017209(n))` -/
def P9915858544429606879.Spec : Prop :=
  ∀ n, P9915858544429606879.a n = A031383 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9915858544429606879.correct : P9915858544429606879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031383] [A031383.P9915858544429606879.a, A031383.P14648744335981175329.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017209, A017209.P14094936957545695605.a, A090417, A090417.P16595927855475938041.a]

end A031383

/-!
# A031384: a(n) = prime(10*n - 2).

The programs for A031384, the canonical program `A031384.P1606058216891611286` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031384 has offset 1).

The definition of A031384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-2)` (program `A031384.P1606058216891611286`, by `A031384.P1606058216891611286.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031384.P1606058216891611286

`A000040(10*(n+1)-2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031384

/-- `A000040(10*(n+1)-2)` -/
def P1606058216891611286.Spec : Prop :=
  ∀ n, P1606058216891611286.a n = A031384 (n + 1)

theorem P1606058216891611286.correct : P1606058216891611286.Spec := by
  intro n
  simp only [A031384, Nat.add_sub_cancel]

end A031384

/-! ## A031384.P1005858737156749605

`A031379(2*(1+n))`
-/

namespace A031384.P1005858737156749605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (2 * (1 + n))

end

end A031384.P1005858737156749605

namespace A031384

/-- `A031379(2*(1+n))` -/
def P1005858737156749605.Spec : Prop :=
  ∀ n, P1005858737156749605.a n = A031384 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1005858737156749605.correct : P1005858737156749605.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031384] [A031384.P1005858737156749605.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031379, A031379.P15124732238001696136.a]

end A031384

/-! ## A031384.P1178590353934636708

`A031215(4+5*n)`
-/

namespace A031384.P1178590353934636708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (4 + 5 * n)

end

end A031384.P1178590353934636708

namespace A031384

/-- `A031215(4+5*n)` -/
def P1178590353934636708.Spec : Prop :=
  ∀ n, P1178590353934636708.a n = A031384 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1178590353934636708.correct : P1178590353934636708.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031384] [A031384.P1178590353934636708.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031384

/-! ## A031384.P6151925061074002513

`∩[A031215(n+1), A031379(n+1)]`
-/

namespace A031384.P6151925061074002513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031384.P6151925061074002513

namespace A031384

/-- `∩[A031215(n+1), A031379(n+1)]` -/
def P6151925061074002513.Spec : Prop :=
  ∀ n, (P6151925061074002513.a n : ℤ) = A031384 (n + 1)

end A031384

/-! ## A031384.P11563414381764182398

`∩[A031379(n+1), A066207(n+1)]`
-/

namespace A031384.P11563414381764182398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031384.P11563414381764182398

namespace A031384

/-- `∩[A031379(n+1), A066207(n+1)]` -/
def P11563414381764182398.Spec : Prop :=
  ∀ n, (P11563414381764182398.a n : ℤ) = A031384 (n + 1)

end A031384

/-! ## A031384.P8228469248905245199

`A156037(A017365(n))+1`
-/

namespace A031384.P8228469248905245199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A017365 n).toNat + 1

end

end A031384.P8228469248905245199

namespace A031384

/-- `A156037(A017365(n))+1` -/
def P8228469248905245199.Spec : Prop :=
  ∀ n, P8228469248905245199.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P17077169653028521767

`A046022(10*(n+1))`
-/

namespace A031384.P17077169653028521767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (10 * (n + 1))

end

end A031384.P17077169653028521767

namespace A031384

/-- `A046022(10*(n+1))` -/
def P17077169653028521767.Spec : Prop :=
  ∀ n, P17077169653028521767.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P6823847978185715860

`A158611(10*(n+1))`
-/

namespace A031384.P6823847978185715860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (10 * (n + 1))

end

end A031384.P6823847978185715860

namespace A031384

/-- `A158611(10*(n+1))` -/
def P6823847978185715860.Spec : Prop :=
  ∀ n, P6823847978185715860.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P15746554184367404318

`A162788(10*(n+1))`
-/

namespace A031384.P15746554184367404318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (10 * (n + 1))

end

end A031384.P15746554184367404318

namespace A031384

/-- `A162788(10*(n+1))` -/
def P15746554184367404318.Spec : Prop :=
  ∀ n, P15746554184367404318.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P2284464406833428551

`A004139(10*n+6)`
-/

namespace A031384.P2284464406833428551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (10 * n + 6)

end

end A031384.P2284464406833428551

namespace A031384

/-- `A004139(10*n+6)` -/
def P2284464406833428551.Spec : Prop :=
  ∀ n, P2284464406833428551.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P5929999342221592383

`A008578(10*n+9)`
-/

namespace A031384.P5929999342221592383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (10 * n + 9)

end

end A031384.P5929999342221592383

namespace A031384

/-- `A008578(10*n+9)` -/
def P5929999342221592383.Spec : Prop :=
  ∀ n, P5929999342221592383.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P5455250086474969629

`A090417(5*(2*n+1))`
-/

namespace A031384.P5455250086474969629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (5 * (2 * n + 1))

end

end A031384.P5455250086474969629

namespace A031384

/-- `A090417(5*(2*n+1))` -/
def P5455250086474969629.Spec : Prop :=
  ∀ n, P5455250086474969629.a n = A031384 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5455250086474969629.correct : P5455250086474969629.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031384] [A031384.P5455250086474969629.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A090417, A090417.P16595927855475938041.a]

end A031384

/-! ## A031384.P10037934316281935778

`A108719(5*(2*n+1))`
-/

namespace A031384.P10037934316281935778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (5 * (2 * n + 1))

end

end A031384.P10037934316281935778

namespace A031384

/-- `A108719(5*(2*n+1))` -/
def P10037934316281935778.Spec : Prop :=
  ∀ n, P10037934316281935778.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P3769127301429233094

`A140461((2*n+1)*5)`
-/

namespace A031384.P3769127301429233094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140461 ((2 * n + 1) * 5)

end

end A031384.P3769127301429233094

namespace A031384

/-- `A140461((2*n+1)*5)` -/
def P3769127301429233094.Spec : Prop :=
  ∀ n, P3769127301429233094.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P9758785110391478050

`A040976(10*n+8)+2`
-/

namespace A031384.P9758785110391478050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (10 * n + 8) + 2

end

end A031384.P9758785110391478050

namespace A031384

/-- `A040976(10*n+8)+2` -/
def P9758785110391478050.Spec : Prop :=
  ∀ n, P9758785110391478050.a n = A031384 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9758785110391478050.correct : P9758785110391478050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031384] [A031384.P9758785110391478050.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031384

/-! ## A031384.P17059217505783406036

`A065091(8*n+7+2*n)`
-/

namespace A031384.P17059217505783406036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (8 * n + 7 + 2 * n)

end

end A031384.P17059217505783406036

namespace A031384

/-- `A065091(8*n+7+2*n)` -/
def P17059217505783406036.Spec : Prop :=
  ∀ n, P17059217505783406036.a n = A031384 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17059217505783406036.correct : P17059217505783406036.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031384] [A031384.P17059217505783406036.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031384

/-! ## A031384.P7746112026586057878

`A215848(12*n+6-2*n)`
-/

namespace A031384.P7746112026586057878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (12 * n + 6 - 2 * n)

end

end A031384.P7746112026586057878

namespace A031384

/-- `A215848(12*n+6-2*n)` -/
def P7746112026586057878.Spec : Prop :=
  ∀ n, P7746112026586057878.a n = A031384 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7746112026586057878.correct : P7746112026586057878.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031384] [A031384.P7746112026586057878.a, A031384.P1606058216891611286.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031384

/-! ## A031384.P8068765084785359817

`A045319(A017353(n))`
-/

namespace A031384.P8068765084785359817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017353 n).toNat

end

end A031384.P8068765084785359817

namespace A031384

/-- `A045319(A017353(n))` -/
def P8068765084785359817.Spec : Prop :=
  ∀ n, P8068765084785359817.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P7020884806972025148

`A071621(A017293(n))`
-/

namespace A031384.P7020884806972025148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A017293 n).toNat

end

end A031384.P7020884806972025148

namespace A031384

/-- `A071621(A017293(n))` -/
def P7020884806972025148.Spec : Prop :=
  ∀ n, P7020884806972025148.a n = A031384 (n + 1)

end A031384

/-! ## A031384.P2506910851250103614

`A157996(A017305(n))`
-/

namespace A031384.P2506910851250103614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (A017305 n).toNat

end

end A031384.P2506910851250103614

namespace A031384

/-- `A157996(A017305(n))` -/
def P2506910851250103614.Spec : Prop :=
  ∀ n, P2506910851250103614.a n = A031384 (n + 1)

end A031384

/-!
# A031385: a(n) = prime(4*n-3).

The programs for A031385, the canonical program `A031385.P15452940551572154078` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031385 has offset 1).

The definition of A031385 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(4*n+1)` (program `A031385.P15452940551572154078`, by `A031385.P15452940551572154078.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031385.P15452940551572154078

`A000040(4*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031385

/-- `A000040(4*n+1)` -/
def P15452940551572154078.Spec : Prop :=
  ∀ n, P15452940551572154078.a n = A031385 (n + 1)

theorem P15452940551572154078.correct : P15452940551572154078.Spec := by
  intro n
  simp only [A031385, Nat.add_sub_cancel]

end A031385

/-! ## A031385.P10065478227339010683

`A000040(4*(n+1)-3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031385.P10065478227339010683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (4 * (n + 1) - 3)

end

end A031385.P10065478227339010683

namespace A031385

/-- `A000040(4*(n+1)-3)` -/
def P10065478227339010683.Spec : Prop :=
  ∀ n, P10065478227339010683.a n = A031385 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10065478227339010683.correct : P10065478227339010683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031385] [A031385.P10065478227339010683.a, A031385.P15452940551572154078.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031385

/-! ## A031385.P2760080087250320963

`∪[A031389(n+1), A031915(n+1)]`
-/

namespace A031385.P2760080087250320963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031389 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031385.P2760080087250320963

namespace A031385

/-- `∪[A031389(n+1), A031915(n+1)]` -/
def P2760080087250320963.Spec : Prop :=
  ∀ n, (P2760080087250320963.a n : ℤ) = A031385 (n + 1)

end A031385

/-! ## A031385.P6584243601657892197

`A109723(2*n)-A109722(2*n)`
-/

namespace A031385.P6584243601657892197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 (2 * n) - A109722 (2 * n)

end

end A031385.P6584243601657892197

namespace A031385

/-- `A109723(2*n)-A109722(2*n)` -/
def P6584243601657892197.Spec : Prop :=
  ∀ n, P6584243601657892197.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P2694428471869780582

`A060191(2*n)`
-/

namespace A031385.P2694428471869780582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (2 * n)

end

end A031385.P2694428471869780582

namespace A031385

/-- `A060191(2*n)` -/
def P2694428471869780582.Spec : Prop :=
  ∀ n, P2694428471869780582.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P11582634088175327717

`A031368(Δ[n²])`
-/

namespace A031385.P11582634088175327717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031385.P11582634088175327717

namespace A031385

/-- `A031368(Δ[n²])` -/
def P11582634088175327717.Spec : Prop :=
  ∀ n, P11582634088175327717.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P17010987493874135659

`A001748(4*n+1)/3`
-/

namespace A031385.P17010987493874135659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (4 * n + 1) : ℚ) / 3

end

end A031385.P17010987493874135659

namespace A031385

/-- `A001748(4*n+1)/3` -/
def P17010987493874135659.Spec : Prop :=
  ∀ n, P17010987493874135659.a n = (A031385 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17010987493874135659.correct : P17010987493874135659.Spec := by
  sequence_tactic Tactics.unfold_references [A031385] [A031385.P17010987493874135659.a, A031385.P15452940551572154078.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a] {features := []}

end A031385

/-! ## A031385.P7058494681178466968

`∩[A031368(n+1), A060191(n)]`
-/

namespace A031385.P7058494681178466968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031385.P7058494681178466968

namespace A031385

/-- `∩[A031368(n+1), A060191(n)]` -/
def P7058494681178466968.Spec : Prop :=
  ∀ n, (P7058494681178466968.a n : ℤ) = A031385 (n + 1)

end A031385

/-! ## A031385.P3603526810519826459

`∩[A324812(n+1), A060191(n)]`
-/

namespace A031385.P3603526810519826459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031385.P3603526810519826459

namespace A031385

/-- `∩[A324812(n+1), A060191(n)]` -/
def P3603526810519826459.Spec : Prop :=
  ∀ n, (P3603526810519826459.a n : ℤ) = A031385 (n + 1)

end A031385

/-! ## A031385.P1529604833397746145

`∩[A060191(n), A352143(n+1)]`
-/

namespace A031385.P1529604833397746145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031385.P1529604833397746145

namespace A031385

/-- `∩[A060191(n), A352143(n+1)]` -/
def P1529604833397746145.Spec : Prop :=
  ∀ n, (P1529604833397746145.a n : ℤ) = A031385 (n + 1)

end A031385

/-! ## A031385.P7480979610346748035

`A045319(A008574(n))`
-/

namespace A031385.P7480979610346748035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008574 n).toNat

end

end A031385.P7480979610346748035

namespace A031385

/-- `A045319(A008574(n))` -/
def P7480979610346748035.Spec : Prop :=
  ∀ n, P7480979610346748035.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P8111202988783949617

`A173135(A131098(n+1))`
-/

namespace A031385.P8111202988783949617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (A131098 (n + 1)).toNat

end

end A031385.P8111202988783949617

namespace A031385

/-- `A173135(A131098(n+1))` -/
def P8111202988783949617.Spec : Prop :=
  ∀ n, P8111202988783949617.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P2486325326500986859

`A158611(record[xor(3, n)])`
-/

namespace A031385.P2486325326500986859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031385.P2486325326500986859

namespace A031385

/-- `A158611(record[xor(3, n)])` -/
def P2486325326500986859.Spec : Prop :=
  ∀ n, P2486325326500986859.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P5223005607291081007

`A161847(1+4*n)`
-/

namespace A031385.P5223005607291081007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (1 + 4 * n)

end

end A031385.P5223005607291081007

namespace A031385

/-- `A161847(1+4*n)` -/
def P5223005607291081007.Spec : Prop :=
  ∀ n, P5223005607291081007.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P4771594583026889739

`A008578(2+4*n)`
-/

namespace A031385.P4771594583026889739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + 4 * n)

end

end A031385.P4771594583026889739

namespace A031385

/-- `A008578(2+4*n)` -/
def P4771594583026889739.Spec : Prop :=
  ∀ n, P4771594583026889739.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P7572319491538237325

`A182986(4*n+2)`
-/

namespace A031385.P7572319491538237325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (4 * n + 2)

end

end A031385.P7572319491538237325

namespace A031385

/-- `A182986(4*n+2)` -/
def P7572319491538237325.Spec : Prop :=
  ∀ n, P7572319491538237325.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P8662075917470586489

`A213642(3*n+n+1)`
-/

namespace A031385.P8662075917470586489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 (3 * n + (n + 1))

end

end A031385.P8662075917470586489

namespace A031385

/-- `A213642(3*n+n+1)` -/
def P8662075917470586489.Spec : Prop :=
  ∀ n, P8662075917470586489.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P2990047346232671092

`A335402(3*(n+1)+n)`
-/

namespace A031385.P2990047346232671092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (3 * (n + 1) + n)

end

end A031385.P2990047346232671092

namespace A031385

/-- `A335402(3*(n+1)+n)` -/
def P2990047346232671092.Spec : Prop :=
  ∀ n, P2990047346232671092.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P16539254557959903853

`A383578(3*n+n+1)`
-/

namespace A031385.P16539254557959903853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383578 (3 * n + (n + 1))

end

end A031385.P16539254557959903853

namespace A031385

/-- `A383578(3*n+n+1)` -/
def P16539254557959903853.Spec : Prop :=
  ∀ n, P16539254557959903853.a n = A031385 (n + 1)

end A031385

/-! ## A031385.P8516515770989524141

`record[A000040(lcm(2, n+1)-1)]`
-/

namespace A031385.P8516515770989524141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.lcm 2 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031385.P8516515770989524141

namespace A031385

/-- `record[A000040(lcm(2, n+1)-1)]` -/
def P8516515770989524141.Spec : Prop :=
  ∀ n, P8516515770989524141.a n = A031385 (n + 1)

end A031385

/-!
# A031386: a(n) = prime(5*n-3).

The programs for A031386, the canonical program `A031386.P1746595684013913662` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031386 has offset 1).

The definition of A031386 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(5*(n+1)-3)` (program `A031386.P1746595684013913662`, by `A031386.P1746595684013913662.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031386.P1746595684013913662

`A000040(5*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031386

/-- `A000040(5*(n+1)-3)` -/
def P1746595684013913662.Spec : Prop :=
  ∀ n, P1746595684013913662.a n = A031386 (n + 1)

theorem P1746595684013913662.correct : P1746595684013913662.Spec := by
  intro n
  simp only [A031386, Nat.add_sub_cancel]

end A031386

/-! ## A031386.P8092609003281424807

`∪[A031391(n+1), A031919(n+1)]`
-/

namespace A031386.P8092609003281424807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031386.P8092609003281424807

namespace A031386

/-- `∪[A031391(n+1), A031919(n+1)]` -/
def P8092609003281424807.Spec : Prop :=
  ∀ n, (P8092609003281424807.a n : ℤ) = A031386 (n + 1)

end A031386

/-! ## A031386.P16948085470898338272

`A001749(5*n+2)/4`
-/

namespace A031386.P16948085470898338272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (5 * n + 2) : ℚ) / 4

end

end A031386.P16948085470898338272

namespace A031386

/-- `A001749(5*n+2)/4` -/
def P16948085470898338272.Spec : Prop :=
  ∀ n, P16948085470898338272.a n = (A031386 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16948085470898338272.correct : P16948085470898338272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031386] [A031386.P16948085470898338272.a, A031386.P1746595684013913662.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a]

end A031386

/-! ## A031386.P6510525556796221493

`A004139(A008706(n))`
-/

namespace A031386.P6510525556796221493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008706 n).toNat

end

end A031386.P6510525556796221493

namespace A031386

/-- `A004139(A008706(n))` -/
def P6510525556796221493.Spec : Prop :=
  ∀ n, P6510525556796221493.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P14657724799481000590

`A065091(1+5*n)`
-/

namespace A031386.P14657724799481000590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 5 * n)

end

end A031386.P14657724799481000590

namespace A031386

/-- `A065091(1+5*n)` -/
def P14657724799481000590.Spec : Prop :=
  ∀ n, P14657724799481000590.a n = A031386 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14657724799481000590.correct : P14657724799481000590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031386] [A031386.P14657724799481000590.a, A031386.P1746595684013913662.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031386

/-! ## A031386.P16583185881847393524

`A006005(2+5*n)`
-/

namespace A031386.P16583185881847393524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (2 + 5 * n)

end

end A031386.P16583185881847393524

namespace A031386

/-- `A006005(2+5*n)` -/
def P16583185881847393524.Spec : Prop :=
  ∀ n, P16583185881847393524.a n = A031386 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16583185881847393524.correct : P16583185881847393524.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031386] [A031386.P16583185881847393524.a, A031386.P1746595684013913662.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031386

/-! ## A031386.P14094975344571270064

`A161847(2+5*n)`
-/

namespace A031386.P14094975344571270064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (2 + 5 * n)

end

end A031386.P14094975344571270064

namespace A031386

/-- `A161847(2+5*n)` -/
def P14094975344571270064.Spec : Prop :=
  ∀ n, P14094975344571270064.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P17530741452508809628

`A008578(3+5*n)`
-/

namespace A031386.P17530741452508809628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (3 + 5 * n)

end

end A031386.P17530741452508809628

namespace A031386

/-- `A008578(3+5*n)` -/
def P17530741452508809628.Spec : Prop :=
  ∀ n, P17530741452508809628.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P1749273210481214729

`A182986(3+5*n)`
-/

namespace A031386.P1749273210481214729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (3 + 5 * n)

end

end A031386.P1749273210481214729

namespace A031386

/-- `A182986(3+5*n)` -/
def P1749273210481214729.Spec : Prop :=
  ∀ n, P1749273210481214729.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P6563833361616861616

`sqrt(A001248(2+n*5))`
-/

namespace A031386.P6563833361616861616
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (2 + n * 5) : ℝ)

end

end A031386.P6563833361616861616

namespace A031386

/-- `sqrt(A001248(2+n*5))` -/
def P6563833361616861616.Spec : Prop :=
  ∀ n, P6563833361616861616.a n = (A031386 (n + 1) : ℝ)

end A031386

/-! ## A031386.P7130826271968631163

`A006093(2+5*n)+1`
-/

namespace A031386.P7130826271968631163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (2 + 5 * n) + 1

end

end A031386.P7130826271968631163

namespace A031386

/-- `A006093(2+5*n)+1` -/
def P7130826271968631163.Spec : Prop :=
  ∀ n, P7130826271968631163.a n = A031386 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7130826271968631163.correct : P7130826271968631163.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031386] [A031386.P7130826271968631163.a, A031386.P1746595684013913662.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031386

/-! ## A031386.P1564210882909506406

`1+A039915(5*n+2)`
-/

namespace A031386.P1564210882909506406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A039915 (5 * n + 2)

end

end A031386.P1564210882909506406

namespace A031386

/-- `1+A039915(5*n+2)` -/
def P1564210882909506406.Spec : Prop :=
  ∀ n, P1564210882909506406.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P1708355654061631757

`A040976(2*n+3*n+2)+2`
-/

namespace A031386.P1708355654061631757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (2 * n + (3 * n + 2)) + 2

end

end A031386.P1708355654061631757

namespace A031386

/-- `A040976(2*n+3*n+2)+2` -/
def P1708355654061631757.Spec : Prop :=
  ∀ n, P1708355654061631757.a n = A031386 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1708355654061631757.correct : P1708355654061631757.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031386] [A031386.P1708355654061631757.a, A031386.P1746595684013913662.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031386

/-! ## A031386.P1047892542443090352

`A158611(A016897(n))`
-/

namespace A031386.P1047892542443090352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A016897 n).toNat

end

end A031386.P1047892542443090352

namespace A031386

/-- `A158611(A016897(n))` -/
def P1047892542443090352.Spec : Prop :=
  ∀ n, P1047892542443090352.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P10210419834202081521

`A045319(A008706(n)+1)`
-/

namespace A031386.P10210419834202081521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008706 n + 1).toNat

end

end A031386.P10210419834202081521

namespace A031386

/-- `A045319(A008706(n)+1)` -/
def P10210419834202081521.Spec : Prop :=
  ∀ n, P10210419834202081521.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P10144027518390800200

`A130008(5*(2*n+1))`
-/

namespace A031386.P10144027518390800200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (5 * (2 * n + 1))

end

end A031386.P10144027518390800200

namespace A031386

/-- `A130008(5*(2*n+1))` -/
def P10144027518390800200.Spec : Prop :=
  ∀ n, P10144027518390800200.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P4515672369641623377

`A162753(5*(2*n+1))`
-/

namespace A031386.P4515672369641623377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 (5 * (2 * n + 1))

end

end A031386.P4515672369641623377

namespace A031386

/-- `A162753(5*(2*n+1))` -/
def P4515672369641623377.Spec : Prop :=
  ∀ n, P4515672369641623377.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P7482262522593199090

`A181363(5*(2*n+1))`
-/

namespace A031386.P7482262522593199090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181363 (5 * (2 * n + 1))

end

end A031386.P7482262522593199090

namespace A031386

/-- `A181363(5*(2*n+1))` -/
def P7482262522593199090.Spec : Prop :=
  ∀ n, P7482262522593199090.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P18308327242915571466

`A063934(A017293(n))`
-/

namespace A031386.P18308327242915571466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A017293 n).toNat

end

end A031386.P18308327242915571466

namespace A031386

/-- `A063934(A017293(n))` -/
def P18308327242915571466.Spec : Prop :=
  ∀ n, P18308327242915571466.a n = A031386 (n + 1)

end A031386

/-! ## A031386.P3473902785168223432

`A067747(A017305(n))`
-/

namespace A031386.P3473902785168223432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A017305 n).toNat

end

end A031386.P3473902785168223432

namespace A031386

/-- `A067747(A017305(n))` -/
def P3473902785168223432.Spec : Prop :=
  ∀ n, P3473902785168223432.a n = A031386 (n + 1)

end A031386

/-!
# A031387: a(n) = prime(6*n-3).

The programs for A031387, the canonical program `A031387.P14145394994562439819` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031387 has offset 1).

The definition of A031387 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*(n+1)-3)` (program `A031387.P14145394994562439819`, by `A031387.P14145394994562439819.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031387.P14145394994562439819

`A000040(6*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031387

/-- `A000040(6*(n+1)-3)` -/
def P14145394994562439819.Spec : Prop :=
  ∀ n, P14145394994562439819.a n = A031387 (n + 1)

theorem P14145394994562439819.correct : P14145394994562439819.Spec := by
  intro n
  simp only [A031387, Nat.add_sub_cancel]

end A031387

/-! ## A031387.P4049417690404258223

`A031336(Δ[n²])`
-/

namespace A031387.P4049417690404258223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031387.P4049417690404258223

namespace A031387

/-- `A031336(Δ[n²])` -/
def P4049417690404258223.Spec : Prop :=
  ∀ n, P4049417690404258223.a n = A031387 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P4049417690404258223.correct : P4049417690404258223.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031387] [A031387.P4049417690404258223.f1, A031387.P4049417690404258223.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A031387

/-! ## A031387.P2854094486014425614

`record[A031336(A060819(n+1))]`
-/

namespace A031387.P2854094486014425614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (A060819 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031387.P2854094486014425614

namespace A031387

/-- `record[A031336(A060819(n+1))]` -/
def P2854094486014425614.Spec : Prop :=
  ∀ n, P2854094486014425614.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P761722423627964956

`A275988(2*n+1)+A000040(2*n+1)`
-/

namespace A031387.P761722423627964956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275988 (2 * n + 1) + A000040 (2 * n + 1)

end

end A031387.P761722423627964956

namespace A031387

/-- `A275988(2*n+1)+A000040(2*n+1)` -/
def P761722423627964956.Spec : Prop :=
  ∀ n, P761722423627964956.a n = A031387 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P761722423627964956.correct : P761722423627964956.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031387] [A031387.P761722423627964956.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A275988, A275988.P10341730878342561824.a]

end A031387

/-! ## A031387.P8617600845866404514

`A255174(2*n+1)+A031215(2*n+1)`
-/

namespace A031387.P8617600845866404514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255174 (2 * n + 1) + A031215 (2 * n + 1)

end

end A031387.P8617600845866404514

namespace A031387

/-- `A255174(2*n+1)+A031215(2*n+1)` -/
def P8617600845866404514.Spec : Prop :=
  ∀ n, P8617600845866404514.a n = A031387 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8617600845866404514.correct : P8617600845866404514.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031387] [A031387.P8617600845866404514.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A255174, A255174.P18399948904925372527.a]

end A031387

/-! ## A031387.P15190739653982318328

`A031368(3*n+2)`
-/

namespace A031387.P15190739653982318328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (3 * n + 2)

end

end A031387.P15190739653982318328

namespace A031387

/-- `A031368(3*n+2)` -/
def P15190739653982318328.Spec : Prop :=
  ∀ n, P15190739653982318328.a n = A031387 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P15190739653982318328.correct : P15190739653982318328.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031387] [A031387.P15190739653982318328.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031387

/-! ## A031387.P15825294419758873100

`∩[A031336(n+1), A031368(n+1)]`
-/

namespace A031387.P15825294419758873100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031387.P15825294419758873100

namespace A031387

/-- `∩[A031336(n+1), A031368(n+1)]` -/
def P15825294419758873100.Spec : Prop :=
  ∀ n, (P15825294419758873100.a n : ℤ) = A031387 (n + 1)

end A031387

/-! ## A031387.P3334633758390334958

`∩[A031336(n+1), A324812(n+1)]`
-/

namespace A031387.P3334633758390334958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031387.P3334633758390334958

namespace A031387

/-- `∩[A031336(n+1), A324812(n+1)]` -/
def P3334633758390334958.Spec : Prop :=
  ∀ n, (P3334633758390334958.a n : ℤ) = A031387 (n + 1)

end A031387

/-! ## A031387.P7450298425260696275

`∩[A031336(n+1), A352143(n+1)]`
-/

namespace A031387.P7450298425260696275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031387.P7450298425260696275

namespace A031387

/-- `∩[A031336(n+1), A352143(n+1)]` -/
def P7450298425260696275.Spec : Prop :=
  ∀ n, (P7450298425260696275.a n : ℤ) = A031387 (n + 1)

end A031387

/-! ## A031387.P4143894774849569173

`A215848(1+6*n)`
-/

namespace A031387.P4143894774849569173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 6 * n)

end

end A031387.P4143894774849569173

namespace A031387

/-- `A215848(1+6*n)` -/
def P4143894774849569173.Spec : Prop :=
  ∀ n, P4143894774849569173.a n = A031387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4143894774849569173.correct : P4143894774849569173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031387] [A031387.P4143894774849569173.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031387

/-! ## A031387.P1726207255520000749

`A045344(2+6*n)`
-/

namespace A031387.P1726207255520000749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (2 + 6 * n)

end

end A031387.P1726207255520000749

namespace A031387

/-- `A045344(2+6*n)` -/
def P1726207255520000749.Spec : Prop :=
  ∀ n, P1726207255520000749.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P16713587647193416268

`A065091(2+6*n)`
-/

namespace A031387.P16713587647193416268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 + 6 * n)

end

end A031387.P16713587647193416268

namespace A031387

/-- `A065091(2+6*n)` -/
def P16713587647193416268.Spec : Prop :=
  ∀ n, P16713587647193416268.a n = A031387 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16713587647193416268.correct : P16713587647193416268.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031387] [A031387.P16713587647193416268.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031387

/-! ## A031387.P6144933020431396557

`A006005(6*n+3)`
-/

namespace A031387.P6144933020431396557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (6 * n + 3)

end

end A031387.P6144933020431396557

namespace A031387

/-- `A006005(6*n+3)` -/
def P6144933020431396557.Spec : Prop :=
  ∀ n, P6144933020431396557.a n = A031387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6144933020431396557.correct : P6144933020431396557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031387] [A031387.P6144933020431396557.a, A031387.P14145394994562439819.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031387

/-! ## A031387.P9328457600842177395

`A171577(6*n+3)`
-/

namespace A031387.P9328457600842177395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (6 * n + 3)

end

end A031387.P9328457600842177395

namespace A031387

/-- `A171577(6*n+3)` -/
def P9328457600842177395.Spec : Prop :=
  ∀ n, P9328457600842177395.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P1808426015816450157

`A213642(6*n+3)`
-/

namespace A031387.P1808426015816450157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213642 (6 * n + 3)

end

end A031387.P1808426015816450157

namespace A031387

/-- `A213642(6*n+3)` -/
def P1808426015816450157.Spec : Prop :=
  ∀ n, P1808426015816450157.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P15180901327545241568

`A318871(6*n+3)`
-/

namespace A031387.P15180901327545241568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318871 (6 * n + 3)

end

end A031387.P15180901327545241568

namespace A031387

/-- `A318871(6*n+3)` -/
def P15180901327545241568.Spec : Prop :=
  ∀ n, P15180901327545241568.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P8636555379122075439

`A330225(6*n+3)`
-/

namespace A031387.P8636555379122075439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330225 (6 * n + 3)

end

end A031387.P8636555379122075439

namespace A031387

/-- `A330225(6*n+3)` -/
def P8636555379122075439.Spec : Prop :=
  ∀ n, P8636555379122075439.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P16402533558498319519

`record[A000040(or(1, 3*xor(1, n)))]`
-/

namespace A031387.P16402533558498319519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Nat.lor 1 (3 * Nat.xor 1 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031387.P16402533558498319519

namespace A031387

/-- `record[A000040(or(1, 3*xor(1, n)))]` -/
def P16402533558498319519.Spec : Prop :=
  ∀ n, P16402533558498319519.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P8910469078462683591

`A008578(A016957(n))`
-/

namespace A031387.P8910469078462683591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A016957 n).toNat

end

end A031387.P8910469078462683591

namespace A031387

/-- `A008578(A016957(n))` -/
def P8910469078462683591.Spec : Prop :=
  ∀ n, P8910469078462683591.a n = A031387 (n + 1)

end A031387

/-! ## A031387.P1565481079899212447

`A108719(A008458(n))`
-/

namespace A031387.P1565481079899212447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008458 n).toNat

end

end A031387.P1565481079899212447

namespace A031387

/-- `A108719(A008458(n))` -/
def P1565481079899212447.Spec : Prop :=
  ∀ n, P1565481079899212447.a n = A031387 (n + 1)

end A031387

/-!
# A031388: a(n) = prime(7*n-3).

The programs for A031388, the canonical program `A031388.P4329240023431513664` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031388 has offset 1).

The definition of A031388 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1)-3)` (program `A031388.P4329240023431513664`, by `A031388.P4329240023431513664.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031388.P4329240023431513664

`A000040(7*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031388

/-- `A000040(7*(n+1)-3)` -/
def P4329240023431513664.Spec : Prop :=
  ∀ n, P4329240023431513664.a n = A031388 (n + 1)

theorem P4329240023431513664.correct : P4329240023431513664.Spec := by
  intro n
  simp only [A031388, Nat.add_sub_cancel]

end A031388

/-! ## A031388.P16628275193740442082

`A001748(A017029(n))/3`
-/

namespace A031388.P16628275193740442082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A017029 n).toNat : ℚ) / 3

end

end A031388.P16628275193740442082

namespace A031388

/-- `A001748(A017029(n))/3` -/
def P16628275193740442082.Spec : Prop :=
  ∀ n, P16628275193740442082.a n = (A031388 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P16628275193740442082.correct : P16628275193740442082.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031388] [A031388.P16628275193740442082.a, A031388.P4329240023431513664.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A017029, A017029.P18040034652068019793.a]

end A031388

/-! ## A031388.P1357711441124877411

`A004139(2+7*n)`
-/

namespace A031388.P1357711441124877411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (2 + 7 * n)

end

end A031388.P1357711441124877411

namespace A031388

/-- `A004139(2+7*n)` -/
def P1357711441124877411.Spec : Prop :=
  ∀ n, P1357711441124877411.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P6320286551146503693

`A215848(2+7*n)`
-/

namespace A031388.P6320286551146503693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (2 + 7 * n)

end

end A031388.P6320286551146503693

namespace A031388

/-- `A215848(2+7*n)` -/
def P6320286551146503693.Spec : Prop :=
  ∀ n, P6320286551146503693.a n = A031388 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6320286551146503693.correct : P6320286551146503693.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031388] [A031388.P6320286551146503693.a, A031388.P4329240023431513664.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031388

/-! ## A031388.P12465553649676906983

`A045319(3+7*n)`
-/

namespace A031388.P12465553649676906983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (3 + 7 * n)

end

end A031388.P12465553649676906983

namespace A031388

/-- `A045319(3+7*n)` -/
def P12465553649676906983.Spec : Prop :=
  ∀ n, P12465553649676906983.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P7935837338315216020

`A045344(3+7*n)`
-/

namespace A031388.P7935837338315216020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (3 + 7 * n)

end

end A031388.P7935837338315216020

namespace A031388

/-- `A045344(3+7*n)` -/
def P7935837338315216020.Spec : Prop :=
  ∀ n, P7935837338315216020.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P11630857266995901639

`A065091(7*n+3)`
-/

namespace A031388.P11630857266995901639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (7 * n + 3)

end

end A031388.P11630857266995901639

namespace A031388

/-- `A065091(7*n+3)` -/
def P11630857266995901639.Spec : Prop :=
  ∀ n, P11630857266995901639.a n = A031388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11630857266995901639.correct : P11630857266995901639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031388] [A031388.P11630857266995901639.a, A031388.P4329240023431513664.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031388

/-! ## A031388.P1251263593673939310

`A040976(7*n+4)+2`
-/

namespace A031388.P1251263593673939310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + 4) + 2

end

end A031388.P1251263593673939310

namespace A031388

/-- `A040976(7*n+4)+2` -/
def P1251263593673939310.Spec : Prop :=
  ∀ n, P1251263593673939310.a n = A031388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1251263593673939310.correct : P1251263593673939310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031388] [A031388.P1251263593673939310.a, A031388.P4329240023431513664.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031388

/-! ## A031388.P4876931732199116723

`A090417(A016993(n))`
-/

namespace A031388.P4876931732199116723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A016993 n).toNat

end

end A031388.P4876931732199116723

namespace A031388

/-- `A090417(A016993(n))` -/
def P4876931732199116723.Spec : Prop :=
  ∀ n, P4876931732199116723.a n = A031388 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4876931732199116723.correct : P4876931732199116723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031388] [A031388.P4876931732199116723.a, A031388.P4329240023431513664.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016993, A016993.P16783903167149097063.a, A090417, A090417.P16595927855475938041.a]

end A031388

/-! ## A031388.P6848449356931051164

`A108719(A271114(n)+n)`
-/

namespace A031388.P6848449356931051164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A271114 n + (n : ℤ)).toNat

end

end A031388.P6848449356931051164

namespace A031388

/-- `A108719(A271114(n)+n)` -/
def P6848449356931051164.Spec : Prop :=
  ∀ n, P6848449356931051164.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P11406057603990902022

`A140475(A007310(2*n+1)+n+2)`
-/

namespace A031388.P11406057603990902022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (A007310 (2 * n + 1) + (n + 2 : ℤ)).toNat

end

end A031388.P11406057603990902022

namespace A031388

/-- `A140475(A007310(2*n+1)+n+2)` -/
def P11406057603990902022.Spec : Prop :=
  ∀ n, P11406057603990902022.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P774841261561374789

`A008578(7*n+5)`
-/

namespace A031388.P774841261561374789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 * n + 5)

end

end A031388.P774841261561374789

namespace A031388

/-- `A008578(7*n+5)` -/
def P774841261561374789.Spec : Prop :=
  ∀ n, P774841261561374789.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P1126906101845308192

`A175787(7*n+5)`
-/

namespace A031388.P1126906101845308192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (7 * n + 5)

end

end A031388.P1126906101845308192

namespace A031388

/-- `A175787(7*n+5)` -/
def P1126906101845308192.Spec : Prop :=
  ∀ n, P1126906101845308192.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P11424848471182033825

`A182986(7*n+5)`
-/

namespace A031388.P11424848471182033825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (7 * n + 5)

end

end A031388.P11424848471182033825

namespace A031388

/-- `A182986(7*n+5)` -/
def P11424848471182033825.Spec : Prop :=
  ∀ n, P11424848471182033825.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P12838966290674394056

`A046022(7*n+6)`
-/

namespace A031388.P12838966290674394056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (7 * n + 6)

end

end A031388.P12838966290674394056

namespace A031388

/-- `A046022(7*n+6)` -/
def P12838966290674394056.Spec : Prop :=
  ∀ n, P12838966290674394056.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P15032018338423545980

`A151800(A031394(n+1))`
-/

namespace A031388.P15032018338423545980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A031394 (n + 1)).toNat

end

end A031388.P15032018338423545980

namespace A031388

/-- `A151800(A031394(n+1))` -/
def P15032018338423545980.Spec : Prop :=
  ∀ n, P15032018338423545980.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P15091346475866273377

`A067747(7*(2*n+1))`
-/

namespace A031388.P15091346475866273377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (7 * (2 * n + 1))

end

end A031388.P15091346475866273377

namespace A031388

/-- `A067747(7*(2*n+1))` -/
def P15091346475866273377.Spec : Prop :=
  ∀ n, P15091346475866273377.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P12437179618576331440

`A109763(7*(2*n+1))`
-/

namespace A031388.P12437179618576331440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (7 * (2 * n + 1))

end

end A031388.P12437179618576331440

namespace A031388

/-- `A109763(7*(2*n+1))` -/
def P12437179618576331440.Spec : Prop :=
  ∀ n, P12437179618576331440.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P1982227650436272440

`A129767(7*(2*n+1))`
-/

namespace A031388.P1982227650436272440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (7 * (2 * n + 1))

end

end A031388.P1982227650436272440

namespace A031388

/-- `A129767(7*(2*n+1))` -/
def P1982227650436272440.Spec : Prop :=
  ∀ n, P1982227650436272440.a n = A031388 (n + 1)

end A031388

/-! ## A031388.P792098849229869506

`A134735(7*(2*n+1))`
-/

namespace A031388.P792098849229869506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134735 (7 * (2 * n + 1))

end

end A031388.P792098849229869506

namespace A031388

/-- `A134735(7*(2*n+1))` -/
def P792098849229869506.Spec : Prop :=
  ∀ n, P792098849229869506.a n = A031388 (n + 1)

end A031388

/-!
# A031389: a(n) = prime(8*n-3).

The programs for A031389, the canonical program `A031389.P8000382350137612312` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031389 has offset 1).

The definition of A031389 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-3)` (program `A031389.P8000382350137612312`, by `A031389.P8000382350137612312.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031389.P8000382350137612312

`A000040(8*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031389

/-- `A000040(8*(n+1)-3)` -/
def P8000382350137612312.Spec : Prop :=
  ∀ n, P8000382350137612312.a n = A031389 (n + 1)

theorem P8000382350137612312.correct : P8000382350137612312.Spec := by
  intro n
  simp only [A031389, Nat.add_sub_cancel]

end A031389

/-! ## A031389.P8318100543051636544

`A031385(2*(n+1))`
-/

namespace A031389.P8318100543051636544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031385 (2 * (n + 1))

end

end A031389.P8318100543051636544

namespace A031389

/-- `A031385(2*(n+1))` -/
def P8318100543051636544.Spec : Prop :=
  ∀ n, P8318100543051636544.a n = A031389 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P8318100543051636544.correct : P8318100543051636544.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031389] [A031389.P8318100543051636544.a, A031389.P8000382350137612312.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031385, A031385.P15452940551572154078.a]

end A031389

/-! ## A031389.P8823824921249068971

`A060191(4*n+2)`
-/

namespace A031389.P8823824921249068971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (4 * n + 2)

end

end A031389.P8823824921249068971

namespace A031389

/-- `A060191(4*n+2)` -/
def P8823824921249068971.Spec : Prop :=
  ∀ n, P8823824921249068971.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P3263072897256107897

`A031368(4*n+3)`
-/

namespace A031389.P3263072897256107897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (4 * n + 3)

end

end A031389.P3263072897256107897

namespace A031389

/-- `A031368(4*n+3)` -/
def P3263072897256107897.Spec : Prop :=
  ∀ n, P3263072897256107897.a n = A031389 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3263072897256107897.correct : P3263072897256107897.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031389] [A031389.P3263072897256107897.a, A031389.P8000382350137612312.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031389

/-! ## A031389.P17498986470050002077

`A332806(A080147(2*(2*n+1)))`
-/

namespace A031389.P17498986470050002077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A080147 (2 * (2 * n + 1))).toNat

end

end A031389.P17498986470050002077

namespace A031389

/-- `A332806(A080147(2*(2*n+1)))` -/
def P17498986470050002077.Spec : Prop :=
  ∀ n, P17498986470050002077.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P4092350220611863628

`A157996(A022144(n))`
-/

namespace A031389.P4092350220611863628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (A022144 n).toNat

end

end A031389.P4092350220611863628

namespace A031389

/-- `A157996(A022144(n))` -/
def P4092350220611863628.Spec : Prop :=
  ∀ n, P4092350220611863628.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P8404274215245763220

`A046022(record[xor(7, n)])`
-/

namespace A031389.P8404274215245763220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A031389.P8404274215245763220

namespace A031389

/-- `A046022(record[xor(7, n)])` -/
def P8404274215245763220.Spec : Prop :=
  ∀ n, P8404274215245763220.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P10024906577739932583

`A067126(8*(n+1))`
-/

namespace A031389.P10024906577739932583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (8 * (n + 1))

end

end A031389.P10024906577739932583

namespace A031389

/-- `A067126(8*(n+1))` -/
def P10024906577739932583.Spec : Prop :=
  ∀ n, P10024906577739932583.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P8516787522699494186

`A004139(3+8*n)`
-/

namespace A031389.P8516787522699494186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (3 + 8 * n)

end

end A031389.P8516787522699494186

namespace A031389

/-- `A004139(3+8*n)` -/
def P8516787522699494186.Spec : Prop :=
  ∀ n, P8516787522699494186.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P7707907263077911168

`A045319(8*n+4)`
-/

namespace A031389.P7707907263077911168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (8 * n + 4)

end

end A031389.P7707907263077911168

namespace A031389

/-- `A045319(8*n+4)` -/
def P7707907263077911168.Spec : Prop :=
  ∀ n, P7707907263077911168.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P3987890120897110495

`A045344(8*n+4)`
-/

namespace A031389.P3987890120897110495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (8 * n + 4)

end

end A031389.P3987890120897110495

namespace A031389

/-- `A045344(8*n+4)` -/
def P3987890120897110495.Spec : Prop :=
  ∀ n, P3987890120897110495.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P5411059163332234859

`A065091(8*n+4)`
-/

namespace A031389.P5411059163332234859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (8 * n + 4)

end

end A031389.P5411059163332234859

namespace A031389

/-- `A065091(8*n+4)` -/
def P5411059163332234859.Spec : Prop :=
  ∀ n, P5411059163332234859.a n = A031389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5411059163332234859.correct : P5411059163332234859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031389] [A031389.P5411059163332234859.a, A031389.P8000382350137612312.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031389

/-! ## A031389.P1126504333195573584

`A140475(8*n+4)`
-/

namespace A031389.P1126504333195573584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (8 * n + 4)

end

end A031389.P1126504333195573584

namespace A031389

/-- `A140475(8*n+4)` -/
def P1126504333195573584.Spec : Prop :=
  ∀ n, P1126504333195573584.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P14011750974175168097

`A093515(8*(2*n+1))`
-/

namespace A031389.P14011750974175168097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (8 * (2 * n + 1))

end

end A031389.P14011750974175168097

namespace A031389

/-- `A093515(8*(2*n+1))` -/
def P14011750974175168097.Spec : Prop :=
  ∀ n, P14011750974175168097.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P2583422307549818126

`A008578(A017137(n))`
-/

namespace A031389.P2583422307549818126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A017137 n).toNat

end

end A031389.P2583422307549818126

namespace A031389

/-- `A008578(A017137(n))` -/
def P2583422307549818126.Spec : Prop :=
  ∀ n, P2583422307549818126.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P5208913893855362403

`A090417(A017089(n))`
-/

namespace A031389.P5208913893855362403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017089 n).toNat

end

end A031389.P5208913893855362403

namespace A031389

/-- `A090417(A017089(n))` -/
def P5208913893855362403.Spec : Prop :=
  ∀ n, P5208913893855362403.a n = A031389 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5208913893855362403.correct : P5208913893855362403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031389] [A031389.P5208913893855362403.a, A031389.P8000382350137612312.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017089, A017089.P13709942329986306669.a, A090417, A090417.P16595927855475938041.a]

end A031389

/-! ## A031389.P2292194483926751627

`A182986(A008588(n+1)+2*n)`
-/

namespace A031389.P2292194483926751627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A008588 (n + 1) + (2 * n : ℤ)).toNat

end

end A031389.P2292194483926751627

namespace A031389

/-- `A182986(A008588(n+1)+2*n)` -/
def P2292194483926751627.Spec : Prop :=
  ∀ n, P2292194483926751627.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P7970714409847497155

`A066050(A004768(n))`
-/

namespace A031389.P7970714409847497155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (A004768 n).toNat

end

end A031389.P7970714409847497155

namespace A031389

/-- `A066050(A004768(n))` -/
def P7970714409847497155.Spec : Prop :=
  ∀ n, P7970714409847497155.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P10866939558660141709

`A151799(A079424(2*(2*n+1)))`
-/

namespace A031389.P10866939558660141709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A079424 (2 * (2 * n + 1))).toNat

end

end A031389.P10866939558660141709

namespace A031389

/-- `A151799(A079424(2*(2*n+1)))` -/
def P10866939558660141709.Spec : Prop :=
  ∀ n, P10866939558660141709.a n = A031389 (n + 1)

end A031389

/-! ## A031389.P8861698590645682019

`A063934(8*(2*n+1))`
-/

namespace A031389.P8861698590645682019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (8 * (2 * n + 1))

end

end A031389.P8861698590645682019

namespace A031389

/-- `A063934(8*(2*n+1))` -/
def P8861698590645682019.Spec : Prop :=
  ∀ n, P8861698590645682019.a n = A031389 (n + 1)

end A031389

/-!
# A031390: a(n) = prime(9*n - 3).

The programs for A031390, the canonical program `A031390.P13605795463338479853` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031390 has offset 1).

The definition of A031390 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(9*(n+1)-3)` (program `A031390.P13605795463338479853`, by `A031390.P13605795463338479853.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031390.P13605795463338479853

`A000040(9*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031390

/-- `A000040(9*(n+1)-3)` -/
def P13605795463338479853.Spec : Prop :=
  ∀ n, P13605795463338479853.a n = A031390 (n + 1)

theorem P13605795463338479853.correct : P13605795463338479853.Spec := by
  intro n
  simp only [A031390, Nat.add_sub_cancel]

end A031390

/-! ## A031390.P17164844594435791956

`A031336(2+3*n)`
-/

namespace A031390.P17164844594435791956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (2 + 3 * n)

end

end A031390.P17164844594435791956

namespace A031390

/-- `A031336(2+3*n)` -/
def P17164844594435791956.Spec : Prop :=
  ∀ n, P17164844594435791956.a n = A031390 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17164844594435791956.correct : P17164844594435791956.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031390] [A031390.P17164844594435791956.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A031390

/-! ## A031390.P3450748192204658904

`A071621(A022144(n)+n)`
-/

namespace A031390.P3450748192204658904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (A022144 n + (n : ℤ)).toNat

end

end A031390.P3450748192204658904

namespace A031390

/-- `A071621(A022144(n)+n)` -/
def P3450748192204658904.Spec : Prop :=
  ∀ n, P3450748192204658904.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P12115728855475797150

`A067126(9*(n+1))`
-/

namespace A031390.P12115728855475797150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (9 * (n + 1))

end

end A031390.P12115728855475797150

namespace A031390

/-- `A067126(9*(n+1))` -/
def P12115728855475797150.Spec : Prop :=
  ∀ n, P12115728855475797150.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P12203125021090785852

`A108719(3+9*n)`
-/

namespace A031390.P12203125021090785852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (3 + 9 * n)

end

end A031390.P12203125021090785852

namespace A031390

/-- `A108719(3+9*n)` -/
def P12203125021090785852.Spec : Prop :=
  ∀ n, P12203125021090785852.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P12222355084143427056

`A004139(4+9*n)`
-/

namespace A031390.P12222355084143427056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (4 + 9 * n)

end

end A031390.P12222355084143427056

namespace A031390

/-- `A004139(4+9*n)` -/
def P12222355084143427056.Spec : Prop :=
  ∀ n, P12222355084143427056.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P13403063374415116114

`A215848(4+9*n)`
-/

namespace A031390.P13403063374415116114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (4 + 9 * n)

end

end A031390.P13403063374415116114

namespace A031390

/-- `A215848(4+9*n)` -/
def P13403063374415116114.Spec : Prop :=
  ∀ n, P13403063374415116114.a n = A031390 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13403063374415116114.correct : P13403063374415116114.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031390] [A031390.P13403063374415116114.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031390

/-! ## A031390.P7339492393719655429

`A065091(5+9*n)`
-/

namespace A031390.P7339492393719655429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (5 + 9 * n)

end

end A031390.P7339492393719655429

namespace A031390

/-- `A065091(5+9*n)` -/
def P7339492393719655429.Spec : Prop :=
  ∀ n, P7339492393719655429.a n = A031390 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7339492393719655429.correct : P7339492393719655429.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031390] [A031390.P7339492393719655429.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031390

/-! ## A031390.P7671828228551930231

`A006005(6+9*n)`
-/

namespace A031390.P7671828228551930231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (6 + 9 * n)

end

end A031390.P7671828228551930231

namespace A031390

/-- `A006005(6+9*n)` -/
def P7671828228551930231.Spec : Prop :=
  ∀ n, P7671828228551930231.a n = A031390 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7671828228551930231.correct : P7671828228551930231.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031390] [A031390.P7671828228551930231.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031390

/-! ## A031390.P15711496525677025411

`A008578(7+9*n)`
-/

namespace A031390.P15711496525677025411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 + 9 * n)

end

end A031390.P15711496525677025411

namespace A031390

/-- `A008578(7+9*n)` -/
def P15711496525677025411.Spec : Prop :=
  ∀ n, P15711496525677025411.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P12193864019051089605

`A046022(9*n+8)`
-/

namespace A031390.P12193864019051089605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (9 * n + 8)

end

end A031390.P12193864019051089605

namespace A031390

/-- `A046022(9*n+8)` -/
def P12193864019051089605.Spec : Prop :=
  ∀ n, P12193864019051089605.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P4097134862626858823

`A008864(9*n+6)-1`
-/

namespace A031390.P4097134862626858823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (9 * n + 6) - 1

end

end A031390.P4097134862626858823

namespace A031390

/-- `A008864(9*n+6)-1` -/
def P4097134862626858823.Spec : Prop :=
  ∀ n, P4097134862626858823.a n = A031390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4097134862626858823.correct : P4097134862626858823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031390] [A031390.P4097134862626858823.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A031390

/-! ## A031390.P2197441849137950621

`A040976(2*n+7*n+6)+2`
-/

namespace A031390.P2197441849137950621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (2 * n + (7 * n + 6)) + 2

end

end A031390.P2197441849137950621

namespace A031390

/-- `A040976(2*n+7*n+6)+2` -/
def P2197441849137950621.Spec : Prop :=
  ∀ n, P2197441849137950621.a n = A031390 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2197441849137950621.correct : P2197441849137950621.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031390] [A031390.P2197441849137950621.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031390

/-! ## A031390.P5532610814314001337

`A045319(A017221(n))`
-/

namespace A031390.P5532610814314001337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A017221 n).toNat

end

end A031390.P5532610814314001337

namespace A031390

/-- `A045319(A017221(n))` -/
def P5532610814314001337.Spec : Prop :=
  ∀ n, P5532610814314001337.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P14614726813005523667

`A090417(A017197(n))`
-/

namespace A031390.P14614726813005523667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090417 (A017197 n).toNat

end

end A031390.P14614726813005523667

namespace A031390

/-- `A090417(A017197(n))` -/
def P14614726813005523667.Spec : Prop :=
  ∀ n, P14614726813005523667.a n = A031390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14614726813005523667.correct : P14614726813005523667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031390] [A031390.P14614726813005523667.a, A031390.P13605795463338479853.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017197, A017197.P8201470797211874866.a, A090417, A090417.P16595927855475938041.a]

end A031390

/-! ## A031390.P10748934739723470343

`A066050(A017173(n+1))`
-/

namespace A031390.P10748934739723470343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (A017173 (n + 1)).toNat

end

end A031390.P10748934739723470343

namespace A031390

/-- `A066050(A017173(n+1))` -/
def P10748934739723470343.Spec : Prop :=
  ∀ n, P10748934739723470343.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P13894091952259670704

`A111688(Δ[(3*n)²])`
-/

namespace A031390.P13894091952259670704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111688 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031390.P13894091952259670704

namespace A031390

/-- `A111688(Δ[(3*n)²])` -/
def P13894091952259670704.Spec : Prop :=
  ∀ n, P13894091952259670704.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P6168324149770931976

`A116570(Δ[(3*n)²])`
-/

namespace A031390.P6168324149770931976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031390.P6168324149770931976

namespace A031390

/-- `A116570(Δ[(3*n)²])` -/
def P6168324149770931976.Spec : Prop :=
  ∀ n, P6168324149770931976.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P6629174404797570503

`A063934(A082286(n))`
-/

namespace A031390.P6629174404797570503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063934 (A082286 n).toNat

end

end A031390.P6629174404797570503

namespace A031390

/-- `A063934(A082286(n))` -/
def P6629174404797570503.Spec : Prop :=
  ∀ n, P6629174404797570503.a n = A031390 (n + 1)

end A031390

/-! ## A031390.P13509659768220209756

`A073846(A019557(n+1))`
-/

namespace A031390.P13509659768220209756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A019557 (n + 1)).toNat

end

end A031390.P13509659768220209756

namespace A031390

/-- `A073846(A019557(n+1))` -/
def P13509659768220209756.Spec : Prop :=
  ∀ n, P13509659768220209756.a n = A031390 (n + 1)

end A031390

/-!
# A031391: a(n) = prime(10*n-3).

The programs for A031391, the canonical program `A031391.P8323579328111306800` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031391 has offset 1).

The definition of A031391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(10*(n+1)-3)` (program `A031391.P8323579328111306800`, by `A031391.P8323579328111306800.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031391.P8323579328111306800

`A000040(10*(n+1)-3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031391

/-- `A000040(10*(n+1)-3)` -/
def P8323579328111306800.Spec : Prop :=
  ∀ n, P8323579328111306800.a n = A031391 (n + 1)

theorem P8323579328111306800.correct : P8323579328111306800.Spec := by
  intro n
  simp only [A031391, Nat.add_sub_cancel]

end A031391

/-! ## A031391.P12192976626594186949

`A031386(2*(n+1))`
-/

namespace A031391.P12192976626594186949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (2 * (n + 1))

end

end A031391.P12192976626594186949

namespace A031391

/-- `A031386(2*(n+1))` -/
def P12192976626594186949.Spec : Prop :=
  ∀ n, P12192976626594186949.a n = A031391 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12192976626594186949.correct : P12192976626594186949.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031391] [A031391.P12192976626594186949.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031386, A031386.P1746595684013913662.a]

end A031391

/-! ## A031391.P1291655670962215572

`A031368(5*n+4)`
-/

namespace A031391.P1291655670962215572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (5 * n + 4)

end

end A031391.P1291655670962215572

namespace A031391

/-- `A031368(5*n+4)` -/
def P1291655670962215572.Spec : Prop :=
  ∀ n, P1291655670962215572.a n = A031391 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1291655670962215572.correct : P1291655670962215572.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031391] [A031391.P1291655670962215572.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031368, A031368.P13740709942306963407.a]

end A031391

/-! ## A031391.P5936055736149293622

`A001748(10*n+7)/3`
-/

namespace A031391.P5936055736149293622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (10 * n + 7) : ℚ) / 3

end

end A031391.P5936055736149293622

namespace A031391

/-- `A001748(10*n+7)/3` -/
def P5936055736149293622.Spec : Prop :=
  ∀ n, P5936055736149293622.a n = (A031391 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5936055736149293622.correct : P5936055736149293622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031391] [A031391.P5936055736149293622.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031391

/-! ## A031391.P6778623655164025266

`∩[A031368(n+1), A031386(n+1)]`
-/

namespace A031391.P6778623655164025266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031391.P6778623655164025266

namespace A031391

/-- `∩[A031368(n+1), A031386(n+1)]` -/
def P6778623655164025266.Spec : Prop :=
  ∀ n, (P6778623655164025266.a n : ℤ) = A031391 (n + 1)

end A031391

/-! ## A031391.P3831890435083818213

`∩[A031386(n+1), A324812(n+1)]`
-/

namespace A031391.P3831890435083818213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031391.P3831890435083818213

namespace A031391

/-- `∩[A031386(n+1), A324812(n+1)]` -/
def P3831890435083818213.Spec : Prop :=
  ∀ n, (P3831890435083818213.a n : ℤ) = A031391 (n + 1)

end A031391

/-! ## A031391.P13436967758648096220

`∩[A031386(n+1), A352143(n+1)]`
-/

namespace A031391.P13436967758648096220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031391.P13436967758648096220

namespace A031391

/-- `∩[A031386(n+1), A352143(n+1)]` -/
def P13436967758648096220.Spec : Prop :=
  ∀ n, (P13436967758648096220.a n : ℤ) = A031391 (n + 1)

end A031391

/-! ## A031391.P7951354848529615101

`A067126(10*(n+1))`
-/

namespace A031391.P7951354848529615101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (10 * (n + 1))

end

end A031391.P7951354848529615101

namespace A031391

/-- `A067126(10*(n+1))` -/
def P7951354848529615101.Spec : Prop :=
  ∀ n, P7951354848529615101.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P10399495717839986582

`A157996(2+n*10)`
-/

namespace A031391.P10399495717839986582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (2 + n * 10)

end

end A031391.P10399495717839986582

namespace A031391

/-- `A157996(2+n*10)` -/
def P10399495717839986582.Spec : Prop :=
  ∀ n, P10399495717839986582.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P9242613361832523985

`A215848(5+10*n)`
-/

namespace A031391.P9242613361832523985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (5 + 10 * n)

end

end A031391.P9242613361832523985

namespace A031391

/-- `A215848(5+10*n)` -/
def P9242613361832523985.Spec : Prop :=
  ∀ n, P9242613361832523985.a n = A031391 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9242613361832523985.correct : P9242613361832523985.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031391] [A031391.P9242613361832523985.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031391

/-! ## A031391.P16056446480791665525

`A045319(6+10*n)`
-/

namespace A031391.P16056446480791665525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (6 + 10 * n)

end

end A031391.P16056446480791665525

namespace A031391

/-- `A045319(6+10*n)` -/
def P16056446480791665525.Spec : Prop :=
  ∀ n, P16056446480791665525.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P16669363566558447022

`A045344(10*n+6)`
-/

namespace A031391.P16669363566558447022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (10 * n + 6)

end

end A031391.P16669363566558447022

namespace A031391

/-- `A045344(10*n+6)` -/
def P16669363566558447022.Spec : Prop :=
  ∀ n, P16669363566558447022.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P13246750746755271288

`A065091(6+10*n)`
-/

namespace A031391.P13246750746755271288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (6 + 10 * n)

end

end A031391.P13246750746755271288

namespace A031391

/-- `A065091(6+10*n)` -/
def P13246750746755271288.Spec : Prop :=
  ∀ n, P13246750746755271288.a n = A031391 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13246750746755271288.correct : P13246750746755271288.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031391] [A031391.P13246750746755271288.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031391

/-! ## A031391.P8030638585164840809

`A008578(8+10*n)`
-/

namespace A031391.P8030638585164840809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (8 + 10 * n)

end

end A031391.P8030638585164840809

namespace A031391

/-- `A008578(8+10*n)` -/
def P8030638585164840809.Spec : Prop :=
  ∀ n, P8030638585164840809.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P2031511350733269259

`A158611(10*n+9)`
-/

namespace A031391.P2031511350733269259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (10 * n + 9)

end

end A031391.P2031511350733269259

namespace A031391

/-- `A158611(10*n+9)` -/
def P2031511350733269259.Spec : Prop :=
  ∀ n, P2031511350733269259.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P9561227941377881446

`A162788(10*n+9)`
-/

namespace A031391.P9561227941377881446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (10 * n + 9)

end

end A031391.P9561227941377881446

namespace A031391

/-- `A162788(10*n+9)` -/
def P9561227941377881446.Spec : Prop :=
  ∀ n, P9561227941377881446.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P534125293127900148

`A004139(5*(2*n+1))`
-/

namespace A031391.P534125293127900148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (5 * (2 * n + 1))

end

end A031391.P534125293127900148

namespace A031391

/-- `A004139(5*(2*n+1))` -/
def P534125293127900148.Spec : Prop :=
  ∀ n, P534125293127900148.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P4015282851271098831

`A173135(5*(2*n+1))`
-/

namespace A031391.P4015282851271098831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173135 (5 * (2 * n + 1))

end

end A031391.P4015282851271098831

namespace A031391

/-- `A173135(5*(2*n+1))` -/
def P4015282851271098831.Spec : Prop :=
  ∀ n, P4015282851271098831.a n = A031391 (n + 1)

end A031391

/-! ## A031391.P10016836313337244481

`A040976(10*n+7)+2`
-/

namespace A031391.P10016836313337244481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (10 * n + 7) + 2

end

end A031391.P10016836313337244481

namespace A031391

/-- `A040976(10*n+7)+2` -/
def P10016836313337244481.Spec : Prop :=
  ∀ n, P10016836313337244481.a n = A031391 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10016836313337244481.correct : P10016836313337244481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031391] [A031391.P10016836313337244481.a, A031391.P8323579328111306800.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031391

/-! ## A031391.P7244193997678965303

`A046022(A017377(n))`
-/

namespace A031391.P7244193997678965303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017377 n).toNat

end

end A031391.P7244193997678965303

namespace A031391

/-- `A046022(A017377(n))` -/
def P7244193997678965303.Spec : Prop :=
  ∀ n, P7244193997678965303.a n = A031391 (n + 1)

end A031391

/-!
# A031392: a(n) = prime(5*n-4).

The programs for A031392, the canonical program `A031392.P3082985098239291939` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031392 has offset 1).

The definition of A031392 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(5*n+1)` (program `A031392.P3082985098239291939`, by `A031392.P3082985098239291939.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031392.P3082985098239291939

`A000040(5*n+1)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031392

/-- `A000040(5*n+1)` -/
def P3082985098239291939.Spec : Prop :=
  ∀ n, P3082985098239291939.a n = A031392 (n + 1)

theorem P3082985098239291939.correct : P3082985098239291939.Spec := by
  intro n
  simp only [A031392, Nat.add_sub_cancel]

end A031392

/-! ## A031392.P11446883608964018182

`A000040(5*(n+1)-4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A031392.P11446883608964018182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (5 * (n + 1) - 4)

end

end A031392.P11446883608964018182

namespace A031392

/-- `A000040(5*(n+1)-4)` -/
def P11446883608964018182.Spec : Prop :=
  ∀ n, P11446883608964018182.a n = A031392 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11446883608964018182.correct : P11446883608964018182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031392] [A031392.P11446883608964018182.a, A031392.P3082985098239291939.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A031392

/-! ## A031392.P3438714273273006799

`∪[A031905(n+1), A031920(n+1)]`
-/

namespace A031392.P3438714273273006799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031920 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031392.P3438714273273006799

namespace A031392

/-- `∪[A031905(n+1), A031920(n+1)]` -/
def P3438714273273006799.Spec : Prop :=
  ∀ n, (P3438714273273006799.a n : ℤ) = A031392 (n + 1)

end A031392

/-! ## A031392.P10263445269471890967

`A001749(A016861(n))/4`
-/

namespace A031392.P10263445269471890967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (A016861 n).toNat : ℚ) / 4

end

end A031392.P10263445269471890967

namespace A031392

/-- `A001749(A016861(n))/4` -/
def P10263445269471890967.Spec : Prop :=
  ∀ n, P10263445269471890967.a n = (A031392 (n + 1) : ℚ)

end A031392

/-! ## A031392.P771628715133906126

`A156037(A008706(n)+1)+1`
-/

namespace A031392.P771628715133906126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A008706 n + 1).toNat + 1

end

end A031392.P771628715133906126

namespace A031392

/-- `A156037(A008706(n)+1)+1` -/
def P771628715133906126.Spec : Prop :=
  ∀ n, P771628715133906126.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P5950861500436371480

`A045319(A008706(n))`
-/

namespace A031392.P5950861500436371480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A008706 n).toNat

end

end A031392.P5950861500436371480

namespace A031392

/-- `A045319(A008706(n))` -/
def P5950861500436371480.Spec : Prop :=
  ∀ n, P5950861500436371480.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P12502655249339972422

`A387959(A135042(n+1))`
-/

namespace A031392.P12502655249339972422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387959 (A135042 (n + 1)).toNat

end

end A031392.P12502655249339972422

namespace A031392

/-- `A387959(A135042(n+1))` -/
def P12502655249339972422.Spec : Prop :=
  ∀ n, P12502655249339972422.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P13568280352711061492

`A045344(A008574(n)+n)`
-/

namespace A031392.P13568280352711061492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A008574 n + (n : ℤ)).toNat

end

end A031392.P13568280352711061492

namespace A031392

/-- `A045344(A008574(n)+n)` -/
def P13568280352711061492.Spec : Prop :=
  ∀ n, P13568280352711061492.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P17528548940161884236

`A161847(1+5*n)`
-/

namespace A031392.P17528548940161884236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (1 + 5 * n)

end

end A031392.P17528548940161884236

namespace A031392

/-- `A161847(1+5*n)` -/
def P17528548940161884236.Spec : Prop :=
  ∀ n, P17528548940161884236.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P13751888008991895417

`A008578(2+5*n)`
-/

namespace A031392.P13751888008991895417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + 5 * n)

end

end A031392.P13751888008991895417

namespace A031392

/-- `A008578(2+5*n)` -/
def P13751888008991895417.Spec : Prop :=
  ∀ n, P13751888008991895417.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P17864500551335773937

`A182986(2+5*n)`
-/

namespace A031392.P17864500551335773937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (2 + 5 * n)

end

end A031392.P17864500551335773937

namespace A031392

/-- `A182986(2+5*n)` -/
def P17864500551335773937.Spec : Prop :=
  ∀ n, P17864500551335773937.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P10109069381377138938

`A158611(3+5*n)`
-/

namespace A031392.P10109069381377138938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (3 + 5 * n)

end

end A031392.P10109069381377138938

namespace A031392

/-- `A158611(3+5*n)` -/
def P10109069381377138938.Spec : Prop :=
  ∀ n, P10109069381377138938.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P17693234716711346805

`A040976(5*n+1)+2`
-/

namespace A031392.P17693234716711346805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (5 * n + 1) + 2

end

end A031392.P17693234716711346805

namespace A031392

/-- `A040976(5*n+1)+2` -/
def P17693234716711346805.Spec : Prop :=
  ∀ n, P17693234716711346805.a n = A031392 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17693234716711346805.correct : P17693234716711346805.Spec := by
  sequence_tactic Tactics.unfold_references [A031392] [A031392.P17693234716711346805.a, A031392.P3082985098239291939.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a] {features := []}

end A031392

/-! ## A031392.P8962265117851686516

`record[A000040(A241155(n+1))]`
-/

namespace A031392.P8962265117851686516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A241155 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031392.P8962265117851686516

namespace A031392

/-- `record[A000040(A241155(n+1))]` -/
def P8962265117851686516.Spec : Prop :=
  ∀ n, P8962265117851686516.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P17212035739769361164

`record[A000040(n+1)-(A109046(n)-n)]`
-/

namespace A031392.P17212035739769361164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A109046 n - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031392.P17212035739769361164

namespace A031392

/-- `record[A000040(n+1)-(A109046(n)-n)]` -/
def P17212035739769361164.Spec : Prop :=
  ∀ n, P17212035739769361164.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P14028724274108947878

`A063884(1+5*n)`
-/

namespace A031392.P14028724274108947878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063884 (1 + 5 * n)

end

end A031392.P14028724274108947878

namespace A031392

/-- `A063884(1+5*n)` -/
def P14028724274108947878.Spec : Prop :=
  ∀ n, P14028724274108947878.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P10000232442202747422

`A067747(A017281(n))`
-/

namespace A031392.P10000232442202747422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (A017281 n).toNat

end

end A031392.P10000232442202747422

namespace A031392

/-- `A067747(A017281(n))` -/
def P10000232442202747422.Spec : Prop :=
  ∀ n, P10000232442202747422.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P13116131884941266812

`A073846(A017293(n))`
-/

namespace A031392.P13116131884941266812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A017293 n).toNat

end

end A031392.P13116131884941266812

namespace A031392

/-- `A073846(A017293(n))` -/
def P13116131884941266812.Spec : Prop :=
  ∀ n, P13116131884941266812.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P15885308264764914294

`A130008(A017305(n))`
-/

namespace A031392.P15885308264764914294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (A017305 n).toNat

end

end A031392.P15885308264764914294

namespace A031392

/-- `A130008(A017305(n))` -/
def P15885308264764914294.Spec : Prop :=
  ∀ n, P15885308264764914294.a n = A031392 (n + 1)

end A031392

/-! ## A031392.P7539472515611018524

`A033302(A031379(n+1))`
-/

namespace A031392.P7539472515611018524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033302 (A031379 (n + 1)).toNat

end

end A031392.P7539472515611018524

namespace A031392

/-- `A033302(A031379(n+1))` -/
def P7539472515611018524.Spec : Prop :=
  ∀ n, P7539472515611018524.a n = A031392 (n + 1)

end A031392

/-!
# A031393: a(n) = prime(6*n - 4).

The programs for A031393, the canonical program `A031393.P7403356430821714563` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031393 has offset 1).

The definition of A031393 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(6*(n+1)-4)` (program `A031393.P7403356430821714563`, by `A031393.P7403356430821714563.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031393.P7403356430821714563

`A000040(6*(n+1)-4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031393

/-- `A000040(6*(n+1)-4)` -/
def P7403356430821714563.Spec : Prop :=
  ∀ n, P7403356430821714563.a n = A031393 (n + 1)

theorem P7403356430821714563.correct : P7403356430821714563.Spec := by
  intro n
  simp only [A031393, Nat.add_sub_cancel]

end A031393

/-! ## A031393.P2159843465191176975

`A031369(Δ[n²])`
-/

namespace A031393.P2159843465191176975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031393.P2159843465191176975

namespace A031393

/-- `A031369(Δ[n²])` -/
def P2159843465191176975.Spec : Prop :=
  ∀ n, P2159843465191176975.a n = A031393 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2159843465191176975.correct : P2159843465191176975.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031393] [A031393.P2159843465191176975.f1, A031393.P2159843465191176975.a, A031393.P7403356430821714563.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031369, A031369.P7838803522888195590.a]

end A031393

/-! ## A031393.P5118786751496874792

`A091738(Δ[n²])`
-/

namespace A031393.P5118786751496874792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091738 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031393.P5118786751496874792

namespace A031393

/-- `A091738(Δ[n²])` -/
def P5118786751496874792.Spec : Prop :=
  ∀ n, P5118786751496874792.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P13632770073763493348

`∩[A031369(n+1), A091738(n+1)]`
-/

namespace A031393.P13632770073763493348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031393.P13632770073763493348

namespace A031393

/-- `∩[A031369(n+1), A091738(n+1)]` -/
def P13632770073763493348.Spec : Prop :=
  ∀ n, (P13632770073763493348.a n : ℤ) = A031393 (n + 1)

end A031393

/-! ## A031393.P502624238612765117

`A031215(1+3*n)`
-/

namespace A031393.P502624238612765117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (1 + 3 * n)

end

end A031393.P502624238612765117

namespace A031393

/-- `A031215(1+3*n)` -/
def P502624238612765117.Spec : Prop :=
  ∀ n, P502624238612765117.a n = A031393 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P502624238612765117.correct : P502624238612765117.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031393] [A031393.P502624238612765117.a, A031393.P7403356430821714563.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031393

/-! ## A031393.P15532941867568619553

`A001748(6*n+2)/3`
-/

namespace A031393.P15532941867568619553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (6 * n + 2) : ℚ) / 3

end

end A031393.P15532941867568619553

namespace A031393

/-- `A001748(6*n+2)/3` -/
def P15532941867568619553.Spec : Prop :=
  ∀ n, P15532941867568619553.a n = (A031393 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15532941867568619553.correct : P15532941867568619553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031393] [A031393.P15532941867568619553.a, A031393.P7403356430821714563.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A031393

/-! ## A031393.P2278060267880076845

`A332806(A080148(2*n+1+n))`
-/

namespace A031393.P2278060267880076845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332806 (A080148 (2 * n + 1 + n)).toNat

end

end A031393.P2278060267880076845

namespace A031393

/-- `A332806(A080148(2*n+1+n))` -/
def P2278060267880076845.Spec : Prop :=
  ∀ n, P2278060267880076845.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P2539716410417496120

`∩[A031215(n+1), A031369(n+1)]`
-/

namespace A031393.P2539716410417496120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031393.P2539716410417496120

namespace A031393

/-- `∩[A031215(n+1), A031369(n+1)]` -/
def P2539716410417496120.Spec : Prop :=
  ∀ n, (P2539716410417496120.a n : ℤ) = A031393 (n + 1)

end A031393

/-! ## A031393.P11011054889492588679

`∩[A031369(n+1), A066207(n+1)]`
-/

namespace A031393.P11011054889492588679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031393.P11011054889492588679

namespace A031393

/-- `∩[A031369(n+1), A066207(n+1)]` -/
def P11011054889492588679.Spec : Prop :=
  ∀ n, (P11011054889492588679.a n : ℤ) = A031393 (n + 1)

end A031393

/-! ## A031393.P7997570844762831683

`A065091(1+6*n)`
-/

namespace A031393.P7997570844762831683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (1 + 6 * n)

end

end A031393.P7997570844762831683

namespace A031393

/-- `A065091(1+6*n)` -/
def P7997570844762831683.Spec : Prop :=
  ∀ n, P7997570844762831683.a n = A031393 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7997570844762831683.correct : P7997570844762831683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031393] [A031393.P7997570844762831683.a, A031393.P7403356430821714563.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031393

/-! ## A031393.P5820395491419434219

`A008578(6*n+3)`
-/

namespace A031393.P5820395491419434219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (6 * n + 3)

end

end A031393.P5820395491419434219

namespace A031393

/-- `A008578(6*n+3)` -/
def P5820395491419434219.Spec : Prop :=
  ∀ n, P5820395491419434219.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P10419879648113484583

`A182986(6*n+3)`
-/

namespace A031393.P10419879648113484583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (6 * n + 3)

end

end A031393.P10419879648113484583

namespace A031393

/-- `A182986(6*n+3)` -/
def P10419879648113484583.Spec : Prop :=
  ∀ n, P10419879648113484583.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P9367112832980399584

`A006093(6*n+2)+1`
-/

namespace A031393.P9367112832980399584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (6 * n + 2) + 1

end

end A031393.P9367112832980399584

namespace A031393

/-- `A006093(6*n+2)+1` -/
def P9367112832980399584.Spec : Prop :=
  ∀ n, P9367112832980399584.a n = A031393 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9367112832980399584.correct : P9367112832980399584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031393] [A031393.P9367112832980399584.a, A031393.P7403356430821714563.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031393

/-! ## A031393.P1937420021696844365

`A004139(A008458(n))`
-/

namespace A031393.P1937420021696844365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (A008458 n).toNat

end

end A031393.P1937420021696844365

namespace A031393

/-- `A004139(A008458(n))` -/
def P1937420021696844365.Spec : Prop :=
  ∀ n, P1937420021696844365.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P17858884815153799021

`A158611(A016957(n))`
-/

namespace A031393.P17858884815153799021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A016957 n).toNat

end

end A031393.P17858884815153799021

namespace A031393

/-- `A158611(A016957(n))` -/
def P17858884815153799021.Spec : Prop :=
  ∀ n, P17858884815153799021.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P9337012144930323125

`A045319(A271114(n))`
-/

namespace A031393.P9337012144930323125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (A271114 n).toNat

end

end A031393.P9337012144930323125

namespace A031393

/-- `A045319(A271114(n))` -/
def P9337012144930323125.Spec : Prop :=
  ∀ n, P9337012144930323125.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P14823778489177658214

`A040976(A047235(2*n+1))+2`
-/

namespace A031393.P14823778489177658214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A047235 (2 * n + 1)).toNat + 2

end

end A031393.P14823778489177658214

namespace A031393

/-- `A040976(A047235(2*n+1))+2` -/
def P14823778489177658214.Spec : Prop :=
  ∀ n, P14823778489177658214.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P6389446135303181294

`A006005(A005843(2*n+1+n))`
-/

namespace A031393.P6389446135303181294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A005843 (2 * n + 1 + n)).toNat

end

end A031393.P6389446135303181294

namespace A031393

/-- `A006005(A005843(2*n+1+n))` -/
def P6389446135303181294.Spec : Prop :=
  ∀ n, P6389446135303181294.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P15276982922045082373

`A062720(A062720(2*n+1)+2*n)`
-/

namespace A031393.P15276982922045082373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (A062720 (2 * n + 1) + (2 * n : ℤ)).toNat

end

end A031393.P15276982922045082373

namespace A031393

/-- `A062720(A062720(2*n+1)+2*n)` -/
def P15276982922045082373.Spec : Prop :=
  ∀ n, P15276982922045082373.a n = A031393 (n + 1)

end A031393

/-! ## A031393.P3386201434444660983

`∩[A031369(n+1), A258117(n+1)]`
-/

namespace A031393.P3386201434444660983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031369 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031393.P3386201434444660983

namespace A031393

/-- `∩[A031369(n+1), A258117(n+1)]` -/
def P3386201434444660983.Spec : Prop :=
  ∀ n, (P3386201434444660983.a n : ℤ) = A031393 (n + 1)

end A031393

/-!
# A031394: a(n) = prime(7*n - 4).

The programs for A031394, the canonical program `A031394.P6913451241276462976` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031394 has offset 1).

The definition of A031394 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(7*(n+1)-4)` (program `A031394.P6913451241276462976`, by `A031394.P6913451241276462976.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031394.P6913451241276462976

`A000040(7*(n+1)-4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031394

/-- `A000040(7*(n+1)-4)` -/
def P6913451241276462976.Spec : Prop :=
  ∀ n, P6913451241276462976.a n = A031394 (n + 1)

theorem P6913451241276462976.correct : P6913451241276462976.Spec := by
  intro n
  simp only [A031394, Nat.add_sub_cancel]

end A031394

/-! ## A031394.P12661154508968614153

`A001748(A017017(n))/3`
-/

namespace A031394.P12661154508968614153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (A017017 n).toNat : ℚ) / 3

end

end A031394.P12661154508968614153

namespace A031394

/-- `A001748(A017017(n))/3` -/
def P12661154508968614153.Spec : Prop :=
  ∀ n, P12661154508968614153.a n = (A031394 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12661154508968614153.correct : P12661154508968614153.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031394] [A031394.P12661154508968614153.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A017017, A017017.P16632027915442464889.a]

end A031394

/-! ## A031394.P3670073216023129724

`A215848(1+7*n)`
-/

namespace A031394.P3670073216023129724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + 7 * n)

end

end A031394.P3670073216023129724

namespace A031394

/-- `A215848(1+7*n)` -/
def P3670073216023129724.Spec : Prop :=
  ∀ n, P3670073216023129724.a n = A031394 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3670073216023129724.correct : P3670073216023129724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031394] [A031394.P3670073216023129724.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A215848, A215848.P17068717743202425727.a]

end A031394

/-! ## A031394.P5119156290270949091

`A045344(2+7*n)`
-/

namespace A031394.P5119156290270949091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (2 + 7 * n)

end

end A031394.P5119156290270949091

namespace A031394

/-- `A045344(2+7*n)` -/
def P5119156290270949091.Spec : Prop :=
  ∀ n, P5119156290270949091.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P13159757352649635796

`A065091(2+7*n)`
-/

namespace A031394.P13159757352649635796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 + 7 * n)

end

end A031394.P13159757352649635796

namespace A031394

/-- `A065091(2+7*n)` -/
def P13159757352649635796.Spec : Prop :=
  ∀ n, P13159757352649635796.a n = A031394 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13159757352649635796.correct : P13159757352649635796.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031394] [A031394.P13159757352649635796.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031394

/-! ## A031394.P17142772622194242526

`A140475(2+n*7)`
-/

namespace A031394.P17142772622194242526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140475 (2 + n * 7)

end

end A031394.P17142772622194242526

namespace A031394

/-- `A140475(2+n*7)` -/
def P17142772622194242526.Spec : Prop :=
  ∀ n, P17142772622194242526.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P5766637129812986259

`A006005(3+7*n)`
-/

namespace A031394.P5766637129812986259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (3 + 7 * n)

end

end A031394.P5766637129812986259

namespace A031394

/-- `A006005(3+7*n)` -/
def P5766637129812986259.Spec : Prop :=
  ∀ n, P5766637129812986259.a n = A031394 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5766637129812986259.correct : P5766637129812986259.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031394] [A031394.P5766637129812986259.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031394

/-! ## A031394.P1763987538010469687

`A008578(7*n+4)`
-/

namespace A031394.P1763987538010469687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (7 * n + 4)

end

end A031394.P1763987538010469687

namespace A031394

/-- `A008578(7*n+4)` -/
def P1763987538010469687.Spec : Prop :=
  ∀ n, P1763987538010469687.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P16020420795362653411

`A175787(7*n+4)`
-/

namespace A031394.P16020420795362653411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (7 * n + 4)

end

end A031394.P16020420795362653411

namespace A031394

/-- `A175787(7*n+4)` -/
def P16020420795362653411.Spec : Prop :=
  ∀ n, P16020420795362653411.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P14467643545715935190

`A006093(7*n+3)+1`
-/

namespace A031394.P14467643545715935190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (7 * n + 3) + 1

end

end A031394.P14467643545715935190

namespace A031394

/-- `A006093(7*n+3)+1` -/
def P14467643545715935190.Spec : Prop :=
  ∀ n, P14467643545715935190.a n = A031394 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14467643545715935190.correct : P14467643545715935190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031394] [A031394.P14467643545715935190.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A031394

/-! ## A031394.P12329029847693276213

`A040976(7*n+3)+2`
-/

namespace A031394.P12329029847693276213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (7 * n + 3) + 2

end

end A031394.P12329029847693276213

namespace A031394

/-- `A040976(7*n+3)+2` -/
def P12329029847693276213.Spec : Prop :=
  ∀ n, P12329029847693276213.a n = A031394 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12329029847693276213.correct : P12329029847693276213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031394] [A031394.P12329029847693276213.a, A031394.P6913451241276462976.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a]

end A031394

/-! ## A031394.P341361116178545192

`A108719(A008458(n)+n)`
-/

namespace A031394.P341361116178545192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (A008458 n + (n : ℤ)).toNat

end

end A031394.P341361116178545192

namespace A031394

/-- `A108719(A008458(n)+n)` -/
def P341361116178545192.Spec : Prop :=
  ∀ n, P341361116178545192.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P6716022852292646477

`A116974(A281813(n)-n)`
-/

namespace A031394.P6716022852292646477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (A281813 n - (n : ℤ)).toNat

end

end A031394.P6716022852292646477

namespace A031394

/-- `A116974(A281813(n)-n)` -/
def P6716022852292646477.Spec : Prop :=
  ∀ n, P6716022852292646477.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P15031405581712711302

`record[A000040(A074068(n+3))]`
-/

namespace A031394.P15031405581712711302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A074068 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031394.P15031405581712711302

namespace A031394

/-- `record[A000040(A074068(n+3))]` -/
def P15031405581712711302.Spec : Prop :=
  ∀ n, P15031405581712711302.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P6724083375975210306

`record[A000040(A185452(n+1)+n)]`
-/

namespace A031394.P6724083375975210306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A185452 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031394.P6724083375975210306

namespace A031394

/-- `record[A000040(A185452(n+1)+n)]` -/
def P6724083375975210306.Spec : Prop :=
  ∀ n, P6724083375975210306.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P3546738772022907740

`A171577(A007310(2*n+1)+n+2)`
-/

namespace A031394.P3546738772022907740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (A007310 (2 * n + 1) + (n + 2 : ℤ)).toNat

end

end A031394.P3546738772022907740

namespace A031394

/-- `A171577(A007310(2*n+1)+n+2)` -/
def P3546738772022907740.Spec : Prop :=
  ∀ n, P3546738772022907740.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P2319618999232800168

`A046022(A017041(n))`
-/

namespace A031394.P2319618999232800168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A017041 n).toNat

end

end A031394.P2319618999232800168

namespace A031394

/-- `A046022(A017041(n))` -/
def P2319618999232800168.Spec : Prop :=
  ∀ n, P2319618999232800168.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P14351760880792690968

`A130008(7*(2*n+1))`
-/

namespace A031394.P14351760880792690968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130008 (7 * (2 * n + 1))

end

end A031394.P14351760880792690968

namespace A031394

/-- `A130008(7*(2*n+1))` -/
def P14351760880792690968.Spec : Prop :=
  ∀ n, P14351760880792690968.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P4349855331174595864

`A162753(7*(2*n+1))`
-/

namespace A031394.P4349855331174595864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 (7 * (2 * n + 1))

end

end A031394.P4349855331174595864

namespace A031394

/-- `A162753(7*(2*n+1))` -/
def P4349855331174595864.Spec : Prop :=
  ∀ n, P4349855331174595864.a n = A031394 (n + 1)

end A031394

/-! ## A031394.P11019145781735244247

`A181363(7*(2*n+1))`
-/

namespace A031394.P11019145781735244247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181363 (7 * (2 * n + 1))

end

end A031394.P11019145781735244247

namespace A031394

/-- `A181363(7*(2*n+1))` -/
def P11019145781735244247.Spec : Prop :=
  ∀ n, P11019145781735244247.a n = A031394 (n + 1)

end A031394

/-!
# A031395: a(n) = prime(8*n - 4).

The programs for A031395, the canonical program `A031395.P15165276268661708509` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A031395 has offset 1).

The definition of A031395 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(8*(n+1)-4)` (program `A031395.P15165276268661708509`, by `A031395.P15165276268661708509.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A031395.P15165276268661708509

`A000040(8*(n+1)-4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A031395

/-- `A000040(8*(n+1)-4)` -/
def P15165276268661708509.Spec : Prop :=
  ∀ n, P15165276268661708509.a n = A031395 (n + 1)

theorem P15165276268661708509.correct : P15165276268661708509.Spec := by
  intro n
  simp only [A031395, Nat.add_sub_cancel]

end A031395

/-! ## A031395.P1569826038016177632

`A031337(Δ[n²])`
-/

namespace A031395.P1569826038016177632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031337 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A031395.P1569826038016177632

namespace A031395

/-- `A031337(Δ[n²])` -/
def P1569826038016177632.Spec : Prop :=
  ∀ n, P1569826038016177632.a n = A031395 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P1569826038016177632.correct : P1569826038016177632.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031395] [A031395.P1569826038016177632.f1, A031395.P1569826038016177632.a, A031395.P15165276268661708509.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031337, A031337.P9914527934000565798.a]

end A031395

/-! ## A031395.P2907619539759239990

`A060191(4*n+1)`
-/

namespace A031395.P2907619539759239990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060191 (4 * n + 1)

end

end A031395.P2907619539759239990

namespace A031395

/-- `A060191(4*n+1)` -/
def P2907619539759239990.Spec : Prop :=
  ∀ n, P2907619539759239990.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P5088099288485375195

`A031215(2+4*n)`
-/

namespace A031395.P5088099288485375195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (2 + 4 * n)

end

end A031395.P5088099288485375195

namespace A031395

/-- `A031215(2+4*n)` -/
def P5088099288485375195.Spec : Prop :=
  ∀ n, P5088099288485375195.a n = A031395 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P5088099288485375195.correct : P5088099288485375195.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A031395] [A031395.P5088099288485375195.a, A031395.P15165276268661708509.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a]

end A031395

/-! ## A031395.P4702861756368329860

`A055670(A017113(n))-1`
-/

namespace A031395.P4702861756368329860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A017113 n).toNat - 1

end

end A031395.P4702861756368329860

namespace A031395

/-- `A055670(A017113(n))-1` -/
def P4702861756368329860.Spec : Prop :=
  ∀ n, P4702861756368329860.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P10132705488582356188

`record[A031215(A124625(n+2)+A124625(n))]`
-/

namespace A031395.P10132705488582356188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (A124625 (n + 2) + A124625 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031395.P10132705488582356188

namespace A031395

/-- `record[A031215(A124625(n+2)+A124625(n))]` -/
def P10132705488582356188.Spec : Prop :=
  ∀ n, P10132705488582356188.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P4454168443052581901

`A004139(2+8*n)`
-/

namespace A031395.P4454168443052581901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (2 + 8 * n)

end

end A031395.P4454168443052581901

namespace A031395

/-- `A004139(2+8*n)` -/
def P4454168443052581901.Spec : Prop :=
  ∀ n, P4454168443052581901.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P11026655490598129135

`A065091(8*n+3)`
-/

namespace A031395.P11026655490598129135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (8 * n + 3)

end

end A031395.P11026655490598129135

namespace A031395

/-- `A065091(8*n+3)` -/
def P11026655490598129135.Spec : Prop :=
  ∀ n, P11026655490598129135.a n = A031395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11026655490598129135.correct : P11026655490598129135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031395] [A031395.P11026655490598129135.a, A031395.P15165276268661708509.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a]

end A031395

/-! ## A031395.P7066432205232303552

`A006005(8*n+4)`
-/

namespace A031395.P7066432205232303552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (8 * n + 4)

end

end A031395.P7066432205232303552

namespace A031395

/-- `A006005(8*n+4)` -/
def P7066432205232303552.Spec : Prop :=
  ∀ n, P7066432205232303552.a n = A031395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7066432205232303552.correct : P7066432205232303552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031395] [A031395.P7066432205232303552.a, A031395.P15165276268661708509.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A000007, A000007.P6599383543502402472.a]

end A031395

/-! ## A031395.P4407691910401332415

`A014193(8*n+4)`
-/

namespace A031395.P4407691910401332415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014193 (8 * n + 4)

end

end A031395.P4407691910401332415

namespace A031395

/-- `A014193(8*n+4)` -/
def P4407691910401332415.Spec : Prop :=
  ∀ n, P4407691910401332415.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P16330286480552171926

`A062720(8*n+4)`
-/

namespace A031395.P16330286480552171926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062720 (8 * n + 4)

end

end A031395.P16330286480552171926

namespace A031395

/-- `A062720(8*n+4)` -/
def P16330286480552171926.Spec : Prop :=
  ∀ n, P16330286480552171926.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P9276660543311244583

`A068519(8*n+4)`
-/

namespace A031395.P9276660543311244583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068519 (8 * n + 4)

end

end A031395.P9276660543311244583

namespace A031395

/-- `A068519(8*n+4)` -/
def P9276660543311244583.Spec : Prop :=
  ∀ n, P9276660543311244583.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P2877279730604361139

`A161847(8*n+4)`
-/

namespace A031395.P2877279730604361139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161847 (8 * n + 4)

end

end A031395.P2877279730604361139

namespace A031395

/-- `A161847(8*n+4)` -/
def P2877279730604361139.Spec : Prop :=
  ∀ n, P2877279730604361139.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P15869832211815921661

`A167480(8*n+4)`
-/

namespace A031395.P15869832211815921661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167480 (8 * n + 4)

end

end A031395.P15869832211815921661

namespace A031395

/-- `A167480(8*n+4)` -/
def P15869832211815921661.Spec : Prop :=
  ∀ n, P15869832211815921661.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P10337891631168711919

`A171577(8*n+4)`
-/

namespace A031395.P10337891631168711919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171577 (8 * n + 4)

end

end A031395.P10337891631168711919

namespace A031395

/-- `A171577(8*n+4)` -/
def P10337891631168711919.Spec : Prop :=
  ∀ n, P10337891631168711919.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P2448411291293154631

`A273960(8*n+4)`
-/

namespace A031395.P2448411291293154631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (8 * n + 4)

end

end A031395.P2448411291293154631

namespace A031395

/-- `A273960(8*n+4)` -/
def P2448411291293154631.Spec : Prop :=
  ∀ n, P2448411291293154631.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P6021529540380556603

`A346180(8*n+4)`
-/

namespace A031395.P6021529540380556603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346180 (8 * n + 4)

end

end A031395.P6021529540380556603

namespace A031395

/-- `A346180(8*n+4)` -/
def P6021529540380556603.Spec : Prop :=
  ∀ n, P6021529540380556603.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P4056290211354758323

`A350171(8*n+4)`
-/

namespace A031395.P4056290211354758323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350171 (8 * n + 4)

end

end A031395.P4056290211354758323

namespace A031395

/-- `A350171(8*n+4)` -/
def P4056290211354758323.Spec : Prop :=
  ∀ n, P4056290211354758323.a n = A031395 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4056290211354758323.correct : P4056290211354758323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A031395] [A031395.P4056290211354758323.a, A031395.P15165276268661708509.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A350171, A350171.P13869261041356617048.a]

end A031395

/-! ## A031395.P482254701215779116

`A350173(8*n+4)`
-/

namespace A031395.P482254701215779116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350173 (8 * n + 4)

end

end A031395.P482254701215779116

namespace A031395

/-- `A350173(8*n+4)` -/
def P482254701215779116.Spec : Prop :=
  ∀ n, P482254701215779116.a n = A031395 (n + 1)

end A031395

/-! ## A031395.P10764374250693455019

`A383578(8*n+4)`
-/

namespace A031395.P10764374250693455019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383578 (8 * n + 4)

end

end A031395.P10764374250693455019

namespace A031395

/-- `A383578(8*n+4)` -/
def P10764374250693455019.Spec : Prop :=
  ∀ n, P10764374250693455019.a n = A031395 (n + 1)

end A031395

/-!
# A031396: Numbers k such that Pell equation x^2 - k*y^2 = -1 is soluble.

The programs for A031396, there is no canonical definition to state claims against.
-/

/-! ## A031396.P12410742939212756393

`∪[A003814(n+1), n²+1]`
-/

namespace A031396.P12410742939212756393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A031396.P12410742939212756393

/-! ## A031396.P4826803067185064860

`A003814(n-a(val(n, n+1))+1)` with `a(0)=1`
-/

namespace A031396.P4826803067185064860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003814 ((n : ℤ) - a (SequenceMachineLib.valuation n (n + 1)) + 1).toNat

end

end A031396.P4826803067185064860

/-! ## A031396.P14883804344116886318

`∪[A002522(n), A003814(n+1)]`
-/

namespace A031396.P14883804344116886318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031396.P14883804344116886318

/-! ## A031396.P12025567180977039171

`∪[A002523(n), A003814(n+1)]`
-/

namespace A031396.P12025567180977039171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002523 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031396.P12025567180977039171

/-! ## A031396.P11376368456378306937

`∪[A002604(n), A003814(n+1)]`
-/

namespace A031396.P11376368456378306937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002604 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A031396.P11376368456378306937

/-! ## A031396.P17592040968255736387

`A003814(A028310(n))-A000007(n)`
-/

namespace A031396.P17592040968255736387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (A028310 n).toNat - A000007 n

end

end A031396.P17592040968255736387

/-! ## A031396.P12498148320467911349

`A003814(A000007(n)+n)-A000007(n)`
-/

namespace A031396.P12498148320467911349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (A000007 n + (n : ℤ)).toNat - A000007 n

end

end A031396.P12498148320467911349

/-! ## A031396.P3826171387091691182

`record[A003814(A008619(n))^A088705(n)]`
-/

namespace A031396.P3826171387091691182
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003814 (A008619 n).toNat : ℚ) ^ (A088705 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031396.P3826171387091691182

/-! ## A031396.P4749373958283001413

`record[A003814(A008620(n))^A088705(n)]`
-/

namespace A031396.P4749373958283001413
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003814 (A008620 n).toNat : ℚ) ^ (A088705 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031396.P4749373958283001413

/-! ## A031396.P3522204466188875195

`record[n*A068716(n+1)+1]`
-/

namespace A031396.P3522204466188875195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A068716 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031396.P3522204466188875195

/-! ## A031396.P7132279865479911267

`record[n*A003285(n+1)%2]+1`
-/

namespace A031396.P7132279865479911267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A003285 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A031396.P7132279865479911267

/-! ## A031396.P6164123449301447093

`A003814(A233583(n+1))%∑[A145064(n)]`
-/

namespace A031396.P6164123449301447093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003814 (A233583 (n + 1)).toNat) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A031396.P6164123449301447093

/-! ## A031396.P13764874101555169759

`record[A003814(A134478(n))-A000007(n)]`
-/

namespace A031396.P13764874101555169759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (A134478 n).toNat - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A031396.P13764874101555169759

/-!
# A031397: Nonsquarefree k such that Pell equation x^2 - k*y^2 = -1 is soluble.

The programs for A031397, there is no canonical definition to state claims against.
-/

/-! ## A031397.P16395340490718630335

`∩[A137351(n+1), A034025(n)]`
-/

namespace A031397.P16395340490718630335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034025 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P16395340490718630335

/-! ## A031397.P2914429849580116161

`filter[A137351(1+n), A359467(#)]`
-/

namespace A031397.P2914429849580116161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A031397.P2914429849580116161

/-! ## A031397.P1353307381594963992

`∩[A137351(n+1), A034023(n)]`
-/

namespace A031397.P1353307381594963992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034023 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P1353307381594963992

/-! ## A031397.P10156192309223534901

`∩[A137351(n+1), A400161(n+1)]`
-/

namespace A031397.P10156192309223534901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P10156192309223534901

/-! ## A031397.P16981300411207308159

`filter[A003814(n+1), A359467(#)]`
-/

namespace A031397.P16981300411207308159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A031397.P16981300411207308159

/-! ## A031397.P13485261828004340357

`filter[A031396(n+1), A359467(#)]`
-/

namespace A031397.P13485261828004340357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A031397.P13485261828004340357

/-! ## A031397.P14506427435260620711

`∩[A003814(n+1), A034023(n)]`
-/

namespace A031397.P14506427435260620711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034023 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P14506427435260620711

/-! ## A031397.P6993277004482452446

`∩[A003814(n+1), A034025(n)]`
-/

namespace A031397.P6993277004482452446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034025 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P6993277004482452446

/-! ## A031397.P11987389071703807215

`∩[A031396(n+1), A034023(n)]`
-/

namespace A031397.P11987389071703807215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034023 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P11987389071703807215

/-! ## A031397.P6121453447751776905

`∩[A031396(n+1), A034025(n)]`
-/

namespace A031397.P6121453447751776905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034025 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P6121453447751776905

/-! ## A031397.P16749313168444175051

`∩[A003814(n+1), A400161(n+1)]`
-/

namespace A031397.P16749313168444175051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P16749313168444175051

/-! ## A031397.P13589062919305435851

`∩[A031396(n+1), A400161(n+1)]`
-/

namespace A031397.P13589062919305435851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P13589062919305435851

/-! ## A031397.P11325612699808127572

`A003814(eq[0, A008683(A031396(n+1))])`
-/

namespace A031397.P11325612699808127572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A031396 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A031397.P11325612699808127572

/-! ## A031397.P4779732532300653216

`∩[A003814(n+1), A034046(n+1)]`
-/

namespace A031397.P4779732532300653216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P4779732532300653216

/-! ## A031397.P18025764257144803604

`∩[A031396(n+1), A034046(n+1)]`
-/

namespace A031397.P18025764257144803604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034046 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P18025764257144803604

/-! ## A031397.P7767623277548193240

`∩[A034046(n+1), A137351(n+1)]`
-/

namespace A031397.P7767623277548193240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P7767623277548193240

/-! ## A031397.P110360911568609094

`∩[A003814(n+1), A319927(n+1)]`
-/

namespace A031397.P110360911568609094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P110360911568609094

/-! ## A031397.P9742793074860070980

`∩[A031396(n+1), A319927(n+1)]`
-/

namespace A031397.P9742793074860070980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P9742793074860070980

/-! ## A031397.P10563330634918413466

`∩[A137351(n+1), A319927(n+1)]`
-/

namespace A031397.P10563330634918413466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031397.P10563330634918413466

/-! ## A031397.P13094456060562446742

`filter[A003814(n+1), A087049(#)]`
-/

namespace A031397.P13094456060562446742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A031397.P13094456060562446742

/-!
# A031398: Squarefree m with no 4k+3 factors such that Pell equation x^2 - m*y^2 = -1 is insoluble.

The programs for A031398, there is no canonical definition to state claims against.
-/

/-! ## A031398.P8732239939973951921

`filter[A031399(1+n), A008966(#)]`
-/

namespace A031398.P8732239939973951921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A031398.P8732239939973951921

/-! ## A031398.P11321791917524434528

`filter[A031399(1+n), A323154(#)]`
-/

namespace A031398.P11321791917524434528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A031398.P11321791917524434528

/-! ## A031398.P2384508773620115757

`filter[A031399(n+1), A353559(#)]`
-/

namespace A031398.P2384508773620115757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A031398.P2384508773620115757

/-! ## A031398.P6499536892272718422

`filter[A031399(n+1), A354819(#)]`
-/

namespace A031398.P6499536892272718422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A031398.P6499536892272718422

/-! ## A031398.P6382191711735043083

`filter[A031399(n+1), A359377(#)]`
-/

namespace A031398.P6382191711735043083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359377 (f1 j).toNat = 1) n)

end

end A031398.P6382191711735043083

/-! ## A031398.P4791475202327430023

`∩[A005117(n+1), A031399(n+1)]`
-/

namespace A031398.P4791475202327430023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P4791475202327430023

/-! ## A031398.P15035243565792066485

`∩[A020893(n+1), A031399(n+1)]`
-/

namespace A031398.P15035243565792066485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P15035243565792066485

/-! ## A031398.P4064620514068481070

`∩[A031399(n+1), A348499(n+1)]`
-/

namespace A031398.P4064620514068481070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P4064620514068481070

/-! ## A031398.P9965448543983481948

`∩[A031399(n+1), A348506(n+1)]`
-/

namespace A031398.P9965448543983481948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P9965448543983481948

/-! ## A031398.P8012492214683122545

`∩[A031399(n+1), A089269(n+1)]`
-/

namespace A031398.P8012492214683122545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089269 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P8012492214683122545

/-! ## A031398.P2666731446678129541

`∩[A031399(n+1), A087247(n+1)]`
-/

namespace A031398.P2666731446678129541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087247 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P2666731446678129541

/-! ## A031398.P3107196998067316597

`∩[A031399(n+1), A367018(n+1)]`
-/

namespace A031398.P3107196998067316597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367018 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P3107196998067316597

/-! ## A031398.P9924758903918736746

`∩[A031399(n+1), A261034(n+1)]`
-/

namespace A031398.P9924758903918736746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P9924758903918736746

/-! ## A031398.P4097496224874132551

`filter[A087642(n+3), A229062(#)]`
-/

namespace A031398.P4097496224874132551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A229062 (f1 j).toNat = 1) n)

end

end A031398.P4097496224874132551

/-! ## A031398.P14698333299884228667

`filter[A087642(n+3), A353814(#)]`
-/

namespace A031398.P14698333299884228667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353814 (f1 j).toNat = 1) n)

end

end A031398.P14698333299884228667

/-! ## A031398.P5626165935755608208

`∩[A000404(n+1), A087642(n+3)]`
-/

namespace A031398.P5626165935755608208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P5626165935755608208

/-! ## A031398.P7485126443821210092

`∩[A000415(n+1), A087642(n+3)]`
-/

namespace A031398.P7485126443821210092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P7485126443821210092

/-! ## A031398.P16411435402963592820

`∩[A001481(n+1), A087642(n+3)]`
-/

namespace A031398.P16411435402963592820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P16411435402963592820

/-! ## A031398.P8904003731101564436

`∩[A001983(n+1), A087642(n+3)]`
-/

namespace A031398.P8904003731101564436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P8904003731101564436

/-! ## A031398.P17719309414995638290

`∩[A004431(n+1), A087642(n+3)]`
-/

namespace A031398.P17719309414995638290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087642 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A031398.P17719309414995638290

/-!
# A031399: Numbers n with no 4k+3 factors such that the Pell equation x^2 - n y^2 = -1 is insoluble.

The programs for A031399, there is no canonical definition to state claims against.
-/

/-! ## A031399.P7734613352793541531

`∩[comp[A031396(n+1)], A072437(n+1)]`
-/

namespace A031399.P7734613352793541531
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031396 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A031399.P7734613352793541531

/-! ## A031399.P16351963484392053766

`∩[comp[A003814(n+1)], A072437(n+3)]`
-/

namespace A031399.P16351963484392053766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003814 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072437 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A031399.P16351963484392053766

