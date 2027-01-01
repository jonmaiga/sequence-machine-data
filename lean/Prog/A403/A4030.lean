import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C006
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C001
import Seq.B005.C003
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C011
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403002: Sum of the numbers k < n not dividing n such that n/gcd(n,k) is divisible by a square > 1.

The programs for A403002, the canonical program `A403002.P11464180034969698010` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403002 has offset 1).

The definition of A403002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403002.P11464180034969698010

`A399586(n+1)-A244963(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403002

/-- `A399586(n+1)-A244963(n+1)` -/
def P11464180034969698010.Spec : Prop :=
  ∀ n, P11464180034969698010.a n = A403002 (n + 1)

theorem P11464180034969698010.correct : P11464180034969698010.Spec := by
  intro n
  simp only [A403002, Nat.add_sub_cancel]

end A403002

/-! ## A403002.P2663497230267248141

`A024816(n+1)-A402998(n+1)`
-/

namespace A403002.P2663497230267248141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 1) - A402998 (n + 1)

end

end A403002.P2663497230267248141

namespace A403002

/-- `A024816(n+1)-A402998(n+1)` -/
def P2663497230267248141.Spec : Prop :=
  ∀ n, P2663497230267248141.a n = A403002 (n + 1)

end A403002

/-! ## A403002.P17625094163317892829

`A399586(n+1)+A001615(n+1)-A000203(n+1)`
-/

namespace A403002.P17625094163317892829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399586 (n + 1) + A001615 (n + 1) - A000203 (n + 1)

end

end A403002.P17625094163317892829

namespace A403002

/-- `A399586(n+1)+A001615(n+1)-A000203(n+1)` -/
def P17625094163317892829.Spec : Prop :=
  ∀ n, P17625094163317892829.a n = A403002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17625094163317892829.correct : P17625094163317892829.Spec := by
  sequence_tactic Tactics.unfold_references [A403002] [A403002.P17625094163317892829.a, A403002.P11464180034969698010.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001615, A001615.P12078511981713404634.a, A244963, A244963.P8812478636684031312.a, A399586, A399586.P10655215898364190289.f1, A399586.P10655215898364190289.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a] {features := []}

end A403002

/-! ## A403002.P8197169643477154082

`A000217(n+1)-(A402997(n+1)+A244963(n+1))`
-/

namespace A403002.P8197169643477154082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - (A402997 (n + 1) + A244963 (n + 1))

end

end A403002.P8197169643477154082

namespace A403002

/-- `A000217(n+1)-(A402997(n+1)+A244963(n+1))` -/
def P8197169643477154082.Spec : Prop :=
  ∀ n, P8197169643477154082.a n = A403002 (n + 1)

end A403002

/-!
# A403005: Coordination sequence for the atoms of the hexagonal layers of the 4H (ABAC) stacking of the tetrahedral (diamond-type) network.

The programs for A403005, the canonical program `A403005.P17212593995755284818` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403005 has offset 0).

The definition of A403005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 798 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403005.P17212593995755284818

`A033440(n)+A009866(n)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403005

/-- `A033440(n)+A009866(n)` -/
def P17212593995755284818.Spec : Prop :=
  ∀ n, P17212593995755284818.a n = A403005 n

theorem P17212593995755284818.correct : P17212593995755284818.Spec := by
  intro n
  simp only [A403005]

end A403005

/-!
# A403008: Numbers k such that lambda_k is divisible by a^2 + a^(-2), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403008, there is no canonical definition to state claims against.
-/

/-! ## A403008.P8641216218810382807

`eq[0, A089385(n)]`
-/

namespace A403008.P8641216218810382807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089385 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A403008.P8641216218810382807

/-!
# A403012: Numbers k such that lambda_k == a - 1 + a^(-1) (mod a^2 + a^(-2)), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403012, there is no canonical definition to state claims against.
-/

/-! ## A403012.P8747912616506345028

`eq[A009531(n), A089385(n)]`
-/

namespace A403012.P8747912616506345028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089385 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403012.P8747912616506345028

/-! ## A403012.P18350962490824292829

`∩[A067567(n+1), A370267(n+1)]`
-/

namespace A403012.P18350962490824292829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067567 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370267 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403012.P18350962490824292829

/-!
# A403013: Numbers k such that lambda_k == -(a - 1 + a^(-1)) (mod a^2 + a^(-2)), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403013, there is no canonical definition to state claims against.
-/

/-! ## A403013.P11669244542775128173

`eq[A010148(n), A040051(n)]`
-/

namespace A403013.P11669244542775128173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010148 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403013.P11669244542775128173

/-! ## A403013.P17065591743840348481

`eq[A010150(n), A040051(n)]`
-/

namespace A403013.P17065591743840348481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010150 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403013.P17065591743840348481

/-! ## A403013.P8211968416911897168

`eq[A040051(n), A040190(n)]`
-/

namespace A403013.P8211968416911897168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040190 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403013.P8211968416911897168

/-! ## A403013.P17950097613723565132

`eq[A040051(n), A040218(n)]`
-/

namespace A403013.P17950097613723565132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040218 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403013.P17950097613723565132

/-! ## A403013.P14589452815693990204

`eq[A040051(n), A040222(n)]`
-/

namespace A403013.P14589452815693990204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403013.P14589452815693990204

/-!
# A403014: Numbers k such that lambda_k is divisible by a - 1 + a^(-1), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403014, there is no canonical definition to state claims against.
-/

/-! ## A403014.P17021120605826849070

`eq[0, A403094(n)]`
-/

namespace A403014.P17021120605826849070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A403014.P17021120605826849070

/-!
# A403015: Number of 10-regular labeled graphs on n vertices.

The programs for A403015, there is no canonical definition to state claims against.
-/

/-! ## A403015.P1985299041639160931

`A324163(A025733(n))`
-/

namespace A403015.P1985299041639160931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324163 (A025733 n).toNat

end

end A403015.P1985299041639160931

/-!
# A403017: Number of compositions (ordered partitions) of n into distinct parts such that (greatest part) - (least part) >= number of parts.

The programs for A403017, there is no canonical definition to state claims against.
-/

/-! ## A403017.P13994938035060678884

`A032020(n+1)-A107461(n+1)`
-/

namespace A403017.P13994938035060678884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 (n + 1) - A107461 (n + 1)

end

end A403017.P13994938035060678884

/-!
# A403018: a(n) = max_{i=0..n} S_10(i) + S_10(n-i) where S_10(x) = A007953(x) is the decimal digit sum of x.

The programs for A403018, the canonical program `A403018.P530363369311742576` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403018 has offset 0).

The definition of A403018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403018.P530363369311742576

`∑{digits}[n+1, #+9]-10`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403018

/-- `∑{digits}[n+1, #+9]-10` -/
def P530363369311742576.Spec : Prop :=
  ∀ n, P530363369311742576.a n = A403018 n

theorem P530363369311742576.correct : P530363369311742576.Spec := by
  intro n
  simp only [A403018]

end A403018

/-!
# A403020: Sum, over all unlabeled unrooted trees on n vertices, of the minimum distance between a center and a centroid of the tree.

The programs for A403020, there is no canonical definition to state claims against.
-/

/-! ## A403020.P11865868182277019204

`A399899(A322297(n+1))`
-/

namespace A403020.P11865868182277019204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399899 (A322297 (n + 1)).toNat

end

end A403020.P11865868182277019204

/-!
# A403029: a(n) = largest value of |x - y| over all pairs of integers 1 <= x,y <= n-1 with x*y == 1 (mod n); equivalently, the maximal absolute difference between the two coordinates of a point of the modular hyperbola x*y == 1 (mod n).

The programs for A403029, there is no canonical definition to state claims against.
-/

/-! ## A403029.P9395019725205505215

`n+2-A403030(n+2)`
-/

namespace A403029.P9395019725205505215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A403030 (n + 2)

end

end A403029.P9395019725205505215

/-!
# A403030: a(n) = n - A403029(n).

The programs for A403030, there is no canonical definition to state claims against.
-/

/-! ## A403030.P883117473103671719

`n+2-A403029(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403030.P883117473103671719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A403029 (n + 2)

end

end A403030.P883117473103671719

/-!
# A403031: a(n) = number of vertices of the convex hull of the points (x,y) with 1 <= x,y <= n-1 and x*y == 1 (mod n).

The programs for A403031, there is no canonical definition to state claims against.
-/

/-! ## A403031.P3703287251183933311

`A403033(n+2)+A319410(n+1)`
-/

namespace A403031.P3703287251183933311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403033 (n + 2) + A319410 (n + 1)

end

end A403031.P3703287251183933311

/-! ## A403031.P9337228827857118049

`A322794(A116453(n+1))`
-/

namespace A403031.P9337228827857118049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322794 (A116453 (n + 1)).toNat

end

end A403031.P9337228827857118049

/-! ## A403031.P11905837130155117788

`A371285(A350150(A000005(A000005(A089707(n+1)))))`
-/

namespace A403031.P11905837130155117788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371285 (A350150 (A000005 (A000005 (A089707 (n + 1)).toNat).toNat).toNat).toNat

end

end A403031.P11905837130155117788

/-! ## A403031.P3428775979059280899

`A000005(A359083(A000005(A246600(A359081(n+1)))))`
-/

namespace A403031.P3428775979059280899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A359083 (A000005 (A246600 (A359081 (n + 1)).toNat).toNat).toNat).toNat

end

end A403031.P3428775979059280899

/-!
# A403033: a(n) = excess of the number of vertices of the convex hull of the points (x,y) with 1 <= x,y <= n-1 and x*y == 1 (mod n) over the lower bound 2*(tau(n-1) - 1), where tau = A000005.

The programs for A403033, there is no canonical definition to state claims against.
-/

/-! ## A403033.P11503167278131453001

`A403031(n+2)-A319410(n+1)`
-/

namespace A403033.P11503167278131453001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403031 (n + 2) - A319410 (n + 1)

end

end A403033.P11503167278131453001

/-! ## A403033.P18211964592951631844

`and(A138702(n), A200267(n+1))`
-/

namespace A403033.P18211964592951631844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138702 n) (A200267 (n + 1))

end

end A403033.P18211964592951631844

/-! ## A403033.P553581182826281449

`and(A124511(n+1), A182718(n+1))`
-/

namespace A403033.P553581182826281449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A124511 (n + 1)) (A182718 (n + 1))

end

end A403033.P553581182826281449

/-! ## A403033.P13628447633477834142

`and(A165825(n+1), A182718(n+1))`
-/

namespace A403033.P13628447633477834142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165825 (n + 1)) (A182718 (n + 1))

end

end A403033.P13628447633477834142

/-! ## A403033.P10558143165287675734

`and(A165841(n+1), A182718(n+1))`
-/

namespace A403033.P10558143165287675734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165841 (n + 1)) (A182718 (n + 1))

end

end A403033.P10558143165287675734

/-!
# A403049: Number of permutations of 1,...,n with an even number of nonempty contiguous blocks (singletons included) whose smallest element is at one end of the block.

The programs for A403049, there is no canonical definition to state claims against.
-/

/-! ## A403049.P956207109509423891

`(n!+A098777(n))/2`
-/

namespace A403049.P956207109509423891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) + A098777 n : ℚ) / 2

end

end A403049.P956207109509423891

/-!
# A403054: Number of numbers k < n not dividing n such that n/gcd(n,k) is prime.

The programs for A403054, the canonical program `A403054.P485686130861067641` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403054 has offset 1).

The definition of A403054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403054.P485686130861067641

`A055631(n+1)-A001221(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403054

/-- `A055631(n+1)-A001221(n+1)` -/
def P485686130861067641.Spec : Prop :=
  ∀ n, P485686130861067641.a n = A403054 (n + 1)

theorem P485686130861067641.correct : P485686130861067641.Spec := by
  intro n
  simp only [A403054, Nat.add_sub_cancel]

end A403054

/-! ## A403054.P1828196223112434759

`A008472(n+1)-2*A001221(n+1)`
-/

namespace A403054.P1828196223112434759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) - 2 * A001221 (n + 1)

end

end A403054.P1828196223112434759

namespace A403054

/-- `A008472(n+1)-2*A001221(n+1)` -/
def P1828196223112434759.Spec : Prop :=
  ∀ n, P1828196223112434759.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1828196223112434759.correct : P1828196223112434759.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P1828196223112434759.a, A403054.P485686130861067641.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A055631, A055631.P8885936990558110793.a] {features := []}

end A403054

/-! ## A403054.P8506079484079995791

`∑{p}[n+1, #-2]`
-/

namespace A403054.P8506079484079995791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 2)

end

end A403054.P8506079484079995791

namespace A403054

/-- `∑{p}[n+1, #-2]` -/
def P8506079484079995791.Spec : Prop :=
  ∀ n, P8506079484079995791.a n = A403054 (n + 1)

end A403054

/-! ## A403054.P18218922805661617375

`∑{p}[n+1, #+n]%(n+2)`
-/

namespace A403054.P18218922805661617375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), (p + n)) % (n + 2)

end

end A403054.P18218922805661617375

namespace A403054

/-- `∑{p}[n+1, #+n]%(n+2)` -/
def P18218922805661617375.Spec : Prop :=
  ∀ n, (P18218922805661617375.a n : ℤ) = A403054 (n + 1)

end A403054

/-! ## A403054.P10496845324585232169

`abs(∑{p}[2*n-(n-1), 2-#])`
-/

namespace A403054.P10496845324585232169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ p ∈ Nat.primeFactors (f1 n).natAbs, (2 - (p : ℤ))|

end

end A403054.P10496845324585232169

namespace A403054

/-- `abs(∑{p}[2*n-(n-1), 2-#])` -/
def P10496845324585232169.Spec : Prop :=
  ∀ n, P10496845324585232169.a n = A403054 (n + 1)

end A403054

/-! ## A403054.P15538107116195109373

`-∑{p}[2*n-(n-1), 2-#]`
-/

namespace A403054.P15538107116195109373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n).natAbs, (2 - (p : ℤ)))

end

end A403054.P15538107116195109373

namespace A403054

/-- `-∑{p}[2*n-(n-1), 2-#]` -/
def P15538107116195109373.Spec : Prop :=
  ∀ n, P15538107116195109373.a n = A403054 (n + 1)

end A403054

/-! ## A403054.P8303815726977851772

`A349215(n+1)-A163523(n+1)`
-/

namespace A403054.P8303815726977851772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349215 (n + 1) - A163523 (n + 1)

end

end A403054.P8303815726977851772

namespace A403054

/-- `A349215(n+1)-A163523(n+1)` -/
def P8303815726977851772.Spec : Prop :=
  ∀ n, P8303815726977851772.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8303815726977851772.correct : P8303815726977851772.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P8303815726977851772.a, A403054.P485686130861067641.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055631, A055631.P8885936990558110793.a, A163523, A163523.P17500706477665394313.a, A349215, A349215.P7117496428552855771.a, A000005, A000005.P16091521709108585461.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a] {features := ["choose"]}

end A403054

/-! ## A403054.P18057652139674839618

`A332775(n+1)-A229109(n+1)`
-/

namespace A403054.P18057652139674839618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332775 (n + 1) - A229109 (n + 1)

end

end A403054.P18057652139674839618

namespace A403054

/-- `A332775(n+1)-A229109(n+1)` -/
def P18057652139674839618.Spec : Prop :=
  ∀ n, P18057652139674839618.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18057652139674839618.correct : P18057652139674839618.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P18057652139674839618.a, A403054.P485686130861067641.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055631, A055631.P8885936990558110793.a, A229109, A229109.P7396241872602068631.a, A332775, A332775.P17459528584474244674.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a] {features := []}

end A403054

/-! ## A403054.P15847798278022020666

`A005069(n+1)-(A005087(n+1)+A005087(n+1))`
-/

namespace A403054.P15847798278022020666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005069 (n + 1) - (A005087 (n + 1) + A005087 (n + 1))

end

end A403054.P15847798278022020666

namespace A403054

/-- `A005069(n+1)-(A005087(n+1)+A005087(n+1))` -/
def P15847798278022020666.Spec : Prop :=
  ∀ n, P15847798278022020666.a n = A403054 (n + 1)

end A403054

/-! ## A403054.P15796262523127185464

`A055631(n+1)+A055631(n+1)-A008472(n+1)`
-/

namespace A403054.P15796262523127185464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055631 (n + 1) + A055631 (n + 1) - A008472 (n + 1)

end

end A403054.P15796262523127185464

namespace A403054

/-- `A055631(n+1)+A055631(n+1)-A008472(n+1)` -/
def P15796262523127185464.Spec : Prop :=
  ∀ n, P15796262523127185464.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15796262523127185464.correct : P15796262523127185464.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P15796262523127185464.a, A403054.P485686130861067641.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A055631, A055631.P8885936990558110793.a] {features := []}

end A403054

/-! ## A403054.P13912705655496166096

`A349215(n+1)-(A001221(n+1)+A000005(n+1))`
-/

namespace A403054.P13912705655496166096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349215 (n + 1) - (A001221 (n + 1) + A000005 (n + 1))

end

end A403054.P13912705655496166096

namespace A403054

/-- `A349215(n+1)-(A001221(n+1)+A000005(n+1))` -/
def P13912705655496166096.Spec : Prop :=
  ∀ n, P13912705655496166096.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13912705655496166096.correct : P13912705655496166096.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P13912705655496166096.a, A403054.P485686130861067641.a] [A000005, A000005.P16091521709108585461.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055631, A055631.P8885936990558110793.a, A349215, A349215.P7117496428552855771.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a] {features := ["choose"]}

end A403054

/-! ## A403054.P6244081425100629804

`A000203(n+1)-(A380441(n+1)+A001221(n+1))`
-/

namespace A403054.P6244081425100629804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A380441 (n + 1) + A001221 (n + 1))

end

end A403054.P6244081425100629804

namespace A403054

/-- `A000203(n+1)-(A380441(n+1)+A001221(n+1))` -/
def P6244081425100629804.Spec : Prop :=
  ∀ n, P6244081425100629804.a n = A403054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6244081425100629804.correct : P6244081425100629804.Spec := by
  sequence_tactic Tactics.unfold_references [A403054] [A403054.P6244081425100629804.a, A403054.P485686130861067641.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055631, A055631.P8885936990558110793.a, A380441, A380441.P1716721751457761727.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A023890, A023890.P4514850295399263827.a] {features := []}

end A403054

/-! ## A403054.P5445343648289186215

`-∑{p}[record[(n-1)²], 2-#]`
-/

namespace A403054.P5445343648289186215
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n).natAbs, (2 - (p : ℤ)))

end

end A403054.P5445343648289186215

namespace A403054

/-- `-∑{p}[record[(n-1)²], 2-#]` -/
def P5445343648289186215.Spec : Prop :=
  ∀ n, P5445343648289186215.a n = A403054 (n + 1)

end A403054

/-! ## A403054.P9935974491184211938

`log2(∏{p}[n+1, 2^(#-2)])`
-/

namespace A403054.P9935974491184211938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ p ∈ Nat.primeFactors (f1 n), (2 : ℚ) ^ ((p : ℤ) - 2 : ℤ) : ℚ) : ℝ)

end

end A403054.P9935974491184211938

namespace A403054

/-- `log2(∏{p}[n+1, 2^(#-2)])` -/
def P9935974491184211938.Spec : Prop :=
  ∀ n, P9935974491184211938.a n = (A403054 (n + 1) : ℝ)

end A403054

/-! ## A403054.P11042097879919574305

`A343923(A078615(n+1))`
-/

namespace A403054.P11042097879919574305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343923 (A078615 (n + 1)).toNat

end

end A403054.P11042097879919574305

namespace A403054

/-- `A343923(A078615(n+1))` -/
def P11042097879919574305.Spec : Prop :=
  ∀ n, P11042097879919574305.a n = A403054 (n + 1)

end A403054

/-!
# A403055: Sum of the numbers k in [1..n] such that n/gcd(n,k) is prime.

The programs for A403055, the canonical program `A403055.P13040644879802291520` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403055 has offset 1).

The definition of A403055 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403055.P6034978489149554614

`A069359(n+1)+A403056(n+1)`
-/

namespace A403055.P6034978489149554614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069359 (n + 1) + A403056 (n + 1)

end

end A403055.P6034978489149554614

namespace A403055

/-- `A069359(n+1)+A403056(n+1)` -/
def P6034978489149554614.Spec : Prop :=
  ∀ n, P6034978489149554614.a n = A403055 (n + 1)

end A403055

/-! ## A403055.P13040644879802291520

`(n+1)*(A008472(n+1)-A001221(n+1))/2`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403055

/-- `(n+1)*(A008472(n+1)-A001221(n+1))/2` -/
def P13040644879802291520.Spec : Prop :=
  ∀ n, P13040644879802291520.a n = (A403055 (n + 1) : ℚ)

end A403055

/-! ## A403055.P18489181998398584

`(n+1)*A055631(n+1)/2`
-/

namespace A403055.P18489181998398584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A055631 (n + 1) : ℚ) / 2

end

end A403055.P18489181998398584

namespace A403055

/-- `(n+1)*A055631(n+1)/2` -/
def P18489181998398584.Spec : Prop :=
  ∀ n, P18489181998398584.a n = (A403055 (n + 1) : ℚ)

end A403055

/-! ## A403055.P18253788401321768592

`A128488(n+1)/A003557(n+1)`
-/

namespace A403055.P18253788401321768592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128488 (n + 1) : ℚ) / (A003557 (n + 1) : ℚ)

end

end A403055.P18253788401321768592

namespace A403055

/-- `A128488(n+1)/A003557(n+1)` -/
def P18253788401321768592.Spec : Prop :=
  ∀ n, P18253788401321768592.a n = (A403055 (n + 1) : ℚ)

end A403055

/-!
# A403056: Sum of the numbers k < n not dividing n such that n/gcd(n,k) is prime.

The programs for A403056, the canonical program `A403056.P2883474986611148962` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403056 has offset 1).

The definition of A403056 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403056.P2883474986611148962

`A403055(n+1)-A069359(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403056

/-- `A403055(n+1)-A069359(n+1)` -/
def P2883474986611148962.Spec : Prop :=
  ∀ n, P2883474986611148962.a n = A403056 (n + 1)

theorem P2883474986611148962.correct : P2883474986611148962.Spec := by
  intro n
  simp only [A403056, Nat.add_sub_cancel]

end A403056

/-!
# A403059: Number of numbers k < n not dividing n such that n/gcd(n,k) is a square.

The programs for A403059, the canonical program `A403059.P3617546809795762685` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403059 has offset 1).

The definition of A403059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403059.P3617546809795762685

`A055210(n+1)-A046951(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A403059

/-- `A055210(n+1)-A046951(n+1)` -/
def P3617546809795762685.Spec : Prop :=
  ∀ n, P3617546809795762685.a n = A403059 (n + 1)

theorem P3617546809795762685.correct : P3617546809795762685.Spec := by
  intro n
  simp only [A403059, Nat.add_sub_cancel]

end A403059

/-! ## A403059.P2644284677078439555

`A401557(A008833(n+1))`
-/

namespace A403059.P2644284677078439555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401557 (A008833 (n + 1)).toNat

end

end A403059.P2644284677078439555

namespace A403059

/-- `A401557(A008833(n+1))` -/
def P2644284677078439555.Spec : Prop :=
  ∀ n, P2644284677078439555.a n = A403059 (n + 1)

end A403059

/-! ## A403059.P6238755070036155545

`A108202(A351308(n+1))`
-/

namespace A403059.P6238755070036155545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108202 (A351308 (n + 1)).toNat

end

end A403059.P6238755070036155545

namespace A403059

/-- `A108202(A351308(n+1))` -/
def P6238755070036155545.Spec : Prop :=
  ∀ n, P6238755070036155545.a n = A403059 (n + 1)

end A403059

/-!
# A403060: Sum of the numbers k in [1..n] such that n/gcd(n,k) is a square.

The programs for A403060, there is no canonical definition to state claims against.
-/

/-! ## A403060.P7917868348314093993

`A076752(n+1)+A403061(n+1)`
-/

namespace A403060.P7917868348314093993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076752 (n + 1) + A403061 (n + 1)

end

end A403060.P7917868348314093993

/-! ## A403060.P1651595965005443476

`(n+1)*A091050(A001597(A183104(n+1)))`
-/

namespace A403060.P1651595965005443476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A091050 (A001597 (A183104 (n + 1)).toNat).toNat

end

end A403060.P1651595965005443476

/-! ## A403060.P8507725656699099984

`(n+1)*A307277(A306300(A008833(n+1)))`
-/

namespace A403060.P8507725656699099984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A307277 (A306300 (A008833 (n + 1)).toNat).toNat

end

end A403060.P8507725656699099984

/-! ## A403060.P5820426293290584390

`(n+1)*A057856(3*(n+1))`
-/

namespace A403060.P5820426293290584390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A057856 (3 * (n + 1))

end

end A403060.P5820426293290584390

/-! ## A403060.P2941233949290441694

`(n+1)*A335261(A002110(A308121(n+1)))`
-/

namespace A403060.P2941233949290441694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A335261 (A002110 (A308121 (n + 1)).toNat).toNat

end

end A403060.P2941233949290441694

/-!
# A403061: Sum of the numbers k < n not dividing n such that n/gcd(n,k) is a square.

The programs for A403061, there is no canonical definition to state claims against.
-/

/-! ## A403061.P15554325251669383904

`A403060(n+1)-A076752(n+1)`
-/

namespace A403061.P15554325251669383904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403060 (n + 1) - A076752 (n + 1)

end

end A403061.P15554325251669383904

/-!
# A403065: Square array A(n,k) = binomial(n+1,2) + k*binomial(n+3,4), n >= 1, k >= 0, read by antidiagonals: A(n,k) is the sum of the internal entries in rows 2 through n+1 of the generalized Rascal triangle with entries 1 + k*m*(r-m).

The programs for A403065, the canonical program `A403065.P12412747933583483111` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403065 has offset 1).

The definition of A403065 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)` (program `A403065.P12412747933583483111`, by `A403065.P12412747933583483111.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A403065.P12412747933583483111

`C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403065

/-- `C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)` -/
def P12412747933583483111.Spec : Prop :=
  ∀ n, P12412747933583483111.a n = A403065 (n + 1)

theorem P12412747933583483111.correct : P12412747933583483111.Spec := by
  intro n
  simp only [A403065, Nat.add_sub_cancel]

end A403065

/-! ## A403065.P7909119367415406805

`(col(n)+1)*(col(n)+2)*((row(n)-col(n))*(col(n)+3)*(col(n)+4)+12)/24`
-/

namespace A403065.P7909119367415406805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triCol n + 2) : ℤ) * (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n + 3 : ℤ) * (SequenceMachineLib.triCol n + 4 : ℤ) + 12) : ℚ) / 24

end

end A403065.P7909119367415406805

namespace A403065

/-- `(col(n)+1)*(col(n)+2)*((row(n)-col(n))*(col(n)+3)*(col(n)+4)+12)/24` -/
def P7909119367415406805.Spec : Prop :=
  ∀ n, P7909119367415406805.a n = (A403065 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7909119367415406805.correct : P7909119367415406805.Spec := by
  sequence_tactic Tactics.unfold_references [A403065] [A403065.P7909119367415406805.a, A403065.P12412747933583483111.a] [] {features := ["choose"]}

end A403065

/-!
# A403068: Number of length n words over the alphabet [4] such that any prefix satisfies c(1) >= c(2), c(1) >= c(3), c(2) >= c(4), c(3) >= c(4), and c(1) != c(4), where c(i) is the number of occurrences of the letter i.

The programs for A403068, there is no canonical definition to state claims against.
-/

/-! ## A403068.P5305414108195480256

`A126352(A003446(n+1))`
-/

namespace A403068.P5305414108195480256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126352 (A003446 (n + 1)).toNat

end

end A403068.P5305414108195480256

/-! ## A403068.P4261209509236428986

`A109680(A375016(n+1))`
-/

namespace A403068.P4261209509236428986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109680 (A375016 (n + 1)).toNat

end

end A403068.P4261209509236428986

/-!
# A403075: Maximum number of edges in a simple graph on n vertices with no 3-regular subgraph.

The programs for A403075, there is no canonical definition to state claims against.
-/

/-! ## A403075.P16777724930660990497

`floor(∑[atan(n+1)^e])`
-/

namespace A403075.P16777724930660990497
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 1 : ℝ) ^ (Real.exp 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A403075.P16777724930660990497

/-! ## A403075.P2166676924437859456

`ceil(n/(acot(n)+acot(3)))`
-/

namespace A403075.P2166676924437859456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / (SequenceMachineLib.acot (n : ℝ) + SequenceMachineLib.acot (3 : ℝ))⌉

end

end A403075.P2166676924437859456

/-! ## A403075.P1506296479006905128

`round(2*n*atan((n+3)/5))`
-/

namespace A403075.P1506296479006905128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n : ℝ) * Real.arctan ((n + 3 : ℚ) / 5 : ℝ))

end

end A403075.P1506296479006905128

/-! ## A403075.P11432227200676566484

`round(2*n*acot(5/(n+3)))`
-/

namespace A403075.P11432227200676566484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n : ℝ) * SequenceMachineLib.acot (5 / (n + 3 : ℚ) : ℝ))

end

end A403075.P11432227200676566484

/-! ## A403075.P16299406003180347245

`floor(∑[3/2^(4/∑[n+1])])`
-/

namespace A403075.P16299406003180347245
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 / (2 : ℝ) ^ (4 / ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A403075.P16299406003180347245

/-!
# A403082: Positive numbers k such that lambda_k == 1 (mod a - 1 + a^(-1)), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403082, there is no canonical definition to state claims against.
-/

/-! ## A403082.P3740041434572769978

`eq[A054977(n), A403094(n)]`
-/

namespace A403082.P3740041434572769978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403082.P3740041434572769978

/-! ## A403082.P11868793967217952728

`eq[A057427(n), A403094(n)]`
-/

namespace A403082.P11868793967217952728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403082.P11868793967217952728

/-! ## A403082.P8857070253300393411

`eq[A141044(n), A403094(n)]`
-/

namespace A403082.P8857070253300393411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141044 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403082.P8857070253300393411

/-! ## A403082.P11896328827376177555

`eq[A158388(n), A403094(n)]`
-/

namespace A403082.P11896328827376177555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403082.P11896328827376177555

/-! ## A403082.P16390065867967448188

`eq[A178334(n), A403094(n)]`
-/

namespace A403082.P16390065867967448188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403082.P16390065867967448188

/-!
# A403083: Numbers k such that lambda_k == -1 (mod a - 1 + a^(-1)), where Sum_{k>=0} lambda_k*q^k = Product_{j>=1} (1 - q^j)/((1 - a*q^j)*(1 - q^j/a)) is the crank generating function.

The programs for A403083, there is no canonical definition to state claims against.
-/

/-! ## A403083.P13233049225466845759

`eq[A057428(n), A403094(n)]`
-/

namespace A403083.P13233049225466845759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403083.P13233049225466845759

/-! ## A403083.P17366757868339074980

`eq[A134824(n), A403094(n)]`
-/

namespace A403083.P17366757868339074980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403094 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403083.P17366757868339074980

/-!
# A403085: Expansion of Product_{k>=1} (1 - q^(11*k))/((1 - q^(11*k-9))*(1 - q^(11*k-2))).

The programs for A403085, there is no canonical definition to state claims against.
-/

/-! ## A403085.P14810861680691428507

`and(A036478(n), A127014(n+1))`
-/

namespace A403085.P14810861680691428507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A036478 n) (A127014 (n + 1))

end

end A403085.P14810861680691428507

/-! ## A403085.P8084904386469198395

`A327899(n+3)%2`
-/

namespace A403085.P8084904386469198395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327899 (n + 3)) 2

end

end A403085.P8084904386469198395

/-! ## A403085.P14506883986544175803

`A359343(n+3)%2`
-/

namespace A403085.P14506883986544175803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A359343 (n + 3 + 10)) 2

end

end A403085.P14506883986544175803

/-! ## A403085.P12644504022423112721

`A005171(A294420(n))`
-/

namespace A403085.P12644504022423112721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A294420 n).toNat

end

end A403085.P12644504022423112721

/-! ## A403085.P12716928565550517042

`A245656(A131328(n))`
-/

namespace A403085.P12716928565550517042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245656 (A131328 n).toNat

end

end A403085.P12716928565550517042

/-!
# A403086: a(1) = 1; for n > 1, a(n) = a(n-1) + 3 if n is not already in the sequence, a(n) = a(n-1) + 2 if n is in the sequence but n-3 is not, and a(n) = a(n-1) + 1 if both n and n-3 are in the sequence.

The programs for A403086, there is no canonical definition to state claims against.
-/

/-! ## A403086.P15525258152774800808

`A286060(A065475(n+1))`
-/

namespace A403086.P15525258152774800808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286060 (A065475 (n + 1)).toNat

end

end A403086.P15525258152774800808

/-! ## A403086.P5031478425881687054

`A171526(A286060(n+2))`
-/

namespace A403086.P5031478425881687054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171526 (A286060 (n + 2)).toNat

end

end A403086.P5031478425881687054

/-! ## A403086.P5171190502704004656

`∩[A110882(n), A286060(n+1)]`
-/

namespace A403086.P5171190502704004656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110882 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286060 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403086.P5171190502704004656

/-!
# A403098: Nonprime numbers k such that PrimePi(k) divides Sum_{d|k} PrimePi(d), where PrimePi = A000720.

The programs for A403098, there is no canonical definition to state claims against.
-/

/-! ## A403098.P4629957499568482463

`filter[A402832(n+1), A005171(#)]`
-/

namespace A403098.P4629957499568482463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402832 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A403098.P4629957499568482463

/-! ## A403098.P6733401827061422642

`filter[A402832(n+1), A066247(#)]`
-/

namespace A403098.P6733401827061422642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402832 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A403098.P6733401827061422642

/-! ## A403098.P11759797030250479581

`filter[A402832(n+1), A202238(#)]`
-/

namespace A403098.P11759797030250479581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402832 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A403098.P11759797030250479581

/-! ## A403098.P7852293193089314440

`∩[A353537(n+1), A402832(n+1)]`
-/

namespace A403098.P7852293193089314440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403098.P7852293193089314440

/-! ## A403098.P16721665037069524189

`∩[A056868(n+1), A402832(n+1)]`
-/

namespace A403098.P16721665037069524189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403098.P16721665037069524189

