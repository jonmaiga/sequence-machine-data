import SequenceMachineLib.Basic
import Seq.B000.C044
import Seq.B000.C052
import Seq.B001.C011
import Seq.B002.C001
import Seq.B003.C006
import Seq.B007.C001
import Seq.Opaque.C002
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C022
import Seq.Opaque.C024

/-!
# A403953: a(n) = numerator((1/n^2)*Sum_{k=1..n, gcd(k,n)=1} k^2).

The programs for A403953, there is no canonical definition to state claims against.
-/

/-! ## A403953.P6286005172028144241

`A053818(n+1)*A403954(n+1)/(n+1)²`
-/

namespace A403953.P6286005172028144241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053818 (n + 1) * A403954 (n + 1) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A403953.P6286005172028144241

/-!
# A403954: a(n) = denominator((1/n^2)*Sum_{k=1..n, gcd(k,n)=1} k^2).

The programs for A403954, there is no canonical definition to state claims against.
-/

/-! ## A403954.P2257320160959708442

`(n+1)²*A403953(n+1)/A053818(n+1)`
-/

namespace A403954.P2257320160959708442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) * A403953 (n + 1) : ℚ) / (A053818 (n + 1) : ℚ)

end

end A403954.P2257320160959708442

/-! ## A403954.P121012725661542058

`A295126(A385555(n+1))`
-/

namespace A403954.P121012725661542058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 (A385555 (n + 1)).toNat

end

end A403954.P121012725661542058

/-! ## A403954.P11119781993702696187

`gcd(A134341(n+1), A373319(n+1))`
-/

namespace A403954.P11119781993702696187
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A134341 (n + 1)) (A373319 (n + 1))

end

end A403954.P11119781993702696187

/-!
# A403969: Numbers k such that (51^k + 50^k)/101 is prime.

The programs for A403969, there is no canonical definition to state claims against.
-/

/-! ## A403969.P15726952443366598275

`A092195(A052130(n))`
-/

namespace A403969.P15726952443366598275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092195 (A052130 n).toNat

end

end A403969.P15726952443366598275

/-!
# A403991: Number of integer partitions of n in which each part exceeds its multiplicity by the same positive integer.

The programs for A403991, there is no canonical definition to state claims against.
-/

/-! ## A403991.P1590426364595303495

`A368774(A261543(n+1))`
-/

namespace A403991.P1590426364595303495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368774 (A261543 (n + 1)).toNat

end

end A403991.P1590426364595303495

/-!
# A403992: Number T(n,k) of Dyck paths of semilength n whose internal returns to the x-axis are encoded by the binary representation of k; triangle T(n,k), n>=0, k=0..A011782(n)-1, read by rows.

The programs for A403992, the canonical program `A403992.P8087479167187416547` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403992 has offset 0).

The definition of A403992 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403992.P8087479167187416547

`A246596(A035327(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A403992

/-- `A246596(A035327(n))` -/
def P8087479167187416547.Spec : Prop :=
  ∀ n, P8087479167187416547.a n = A403992 n

theorem P8087479167187416547.correct : P8087479167187416547.Spec := by
  intro n
  simp only [A403992]

end A403992

