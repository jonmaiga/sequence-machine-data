import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A003701: Expansion of e.g.f. exp(x)/cos(x).

The programs for A003701, there is no canonical definition to state claims against.
-/

/-! ## A003701.P9228877444379959687

`A000667(n)-A009739(n)`
-/

namespace A003701.P9228877444379959687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000667 n - A009739 n

end

end A003701.P9228877444379959687

/-! ## A003701.P16201944531943269697

`A009739(n)+Δ[A009334(n)]`
-/

namespace A003701.P16201944531943269697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009739 n + (f1 (n + 1) - f1 n)

end

end A003701.P16201944531943269697

/-! ## A003701.P10894455319376420599

`A399332(∑[n])-A009739(n)`
-/

namespace A003701.P10894455319376420599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399332 (∑ j ∈ Finset.range (n + 1), f1 j) - A009739 n

end

end A003701.P10894455319376420599

/-! ## A003701.P5993693343267932917

`record[A399332(n)]-A009739(n)`
-/

namespace A003701.P5993693343267932917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399332 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A009739 n

end

end A003701.P5993693343267932917

/-! ## A003701.P169208556298320898

`Δ[abs(A009337(n))]-A009739(n)`
-/

namespace A003701.P169208556298320898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A009337 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A009739 n

end

end A003701.P169208556298320898

/-! ## A003701.P9776274977879256840

`∑{#}[n, C(n, #)*A000111(n-#)]-A009739(n)`
-/

namespace A003701.P9776274977879256840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000111 (n - k) - A009739 n

end

end A003701.P9776274977879256840

/-! ## A003701.P15343658976174105248

`A292975(A034856(n+1))-A009739(n)`
-/

namespace A003701.P15343658976174105248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292975 (A034856 (n + 1)).toNat - A009739 n

end

end A003701.P15343658976174105248

/-! ## A003701.P8619268485793381977

`A062161(n)+A062272(n)-A009739(n)`
-/

namespace A003701.P8619268485793381977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062161 n + (A062272 n - A009739 n)

end

end A003701.P8619268485793381977

/-! ## A003701.P5347088599147793612

`A230950(n)+A230951(n)-A009739(n)`
-/

namespace A003701.P5347088599147793612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230950 n + (A230951 n - A009739 n)

end

end A003701.P5347088599147793612

/-! ## A003701.P2528564848042459220

`A062272(n)-A000035(n)*A062162(n)`
-/

namespace A003701.P2528564848042459220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062272 n - A000035 n * A062162 n

end

end A003701.P2528564848042459220

/-!
# A003703: Expansion of e.g.f. cos(log(1+x)).

The programs for A003703, there is no canonical definition to state claims against.
-/

/-! ## A003703.P2501413630106262360

`A357720(∑[2+n]-1)`
-/

namespace A003703.P2501413630106262360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357720 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A003703.P2501413630106262360

/-! ## A003703.P8841601788144360809

`∑{#}[n, C(n, #)*A009027(#)]`
-/

namespace A003703.P8841601788144360809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A009027 k

end

end A003703.P8841601788144360809

/-! ## A003703.P14351237725166929618

`∑{#}[n, (-1)^(n-#)*C(n, #)*A009280(#)]`
-/

namespace A003703.P14351237725166929618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A009280 k : ℚ)

end

end A003703.P14351237725166929618

/-! ## A003703.P8392220079216629907

`A242652(n)+n*A009454(n)`
-/

namespace A003703.P8392220079216629907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242652 n + (n : ℤ) * A009454 n

end

end A003703.P8392220079216629907

/-! ## A003703.P12803560885582017455

`A009454(n+1)+n*A009454(n)`
-/

namespace A003703.P12803560885582017455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009454 (n + 1) + (n : ℤ) * A009454 n

end

end A003703.P12803560885582017455

/-! ## A003703.P6088647970534167050

`A242652(n)+n*A242652(abs(2-n)+1)`
-/

namespace A003703.P6088647970534167050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242652 n + (n : ℤ) * A242652 (|2 - (n : ℤ)| + 1).toNat

end

end A003703.P6088647970534167050

/-! ## A003703.P1839995560132429350

`A009024(n+1)/(n+1)`
-/

namespace A003703.P1839995560132429350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009024 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003703.P1839995560132429350

/-!
# A003705: E.g.f. tan(sin(x)) (odd powers only).

The programs for A003705, there is no canonical definition to state claims against.
-/

/-! ## A003705.P4634601646709971295

`A024225(n+1)/(n+1)`
-/

namespace A003705.P4634601646709971295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024225 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003705.P4634601646709971295

/-! ## A003705.P3297757490623280770

`A009667(n+1)/(2*(n+1))`
-/

namespace A003705.P3297757490623280770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009667 (n + 1) : ℚ) / (2 * (n + 1) : ℚ)

end

end A003705.P3297757490623280770

/-!
# A003706: Expansion of e.g.f. sin(tan(x)), zeros omitted.

The programs for A003706, there is no canonical definition to state claims against.
-/

/-! ## A003706.P14168651041783671108

`A024226(n+1)/(n+1)`
-/

namespace A003706.P14168651041783671108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024226 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003706.P14168651041783671108

/-! ## A003706.P6978085842792392763

`(-1)^n*A003723(Δ[n²])`
-/

namespace A003706.P6978085842792392763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A003723 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003706.P6978085842792392763

/-! ## A003706.P14637497082982428058

`A003723(2*n+1)*A033999(n)`
-/

namespace A003706.P14637497082982428058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003723 (2 * n + 1) * A033999 n

end

end A003706.P14637497082982428058

/-! ## A003706.P15361740330457320247

`A003723(A005408(n))/A033999(n)`
-/

namespace A003706.P15361740330457320247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003723 (A005408 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A003706.P15361740330457320247

/-! ## A003706.P12148949695658570640

`A003723(A317107(n+1))/A033999(n)`
-/

namespace A003706.P12148949695658570640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003723 (A317107 (n + 1)).toNat : ℚ) / (A033999 n : ℚ)

end

end A003706.P12148949695658570640

/-!
# A003708: Expansion of tan(log(1+x)).

The programs for A003708, there is no canonical definition to state claims against.
-/

/-! ## A003708.P8178369771767383948

`A306336(n)-A009007(n)`
-/

namespace A003708.P8178369771767383948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306336 n - A009007 n

end

end A003708.P8178369771767383948

/-! ## A003708.P14329387602318979344

`A175424(A009616(n))+A009597(n)`
-/

namespace A003708.P14329387602318979344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175424 (A009616 n).toNat + A009597 n

end

end A003708.P14329387602318979344

/-!
# A003709: E.g.f. cos(sin(x)) (even powers only).

The programs for A003709, there is no canonical definition to state claims against.
-/

/-! ## A003709.P14518901466086011213

`(-1)^n*A003724(2*n)`
-/

namespace A003709.P14518901466086011213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A003724 (2 * n)

end

end A003709.P14518901466086011213

/-! ## A003709.P16166110985019429256

`A003724(2*n)*A033999(n)`
-/

namespace A003709.P16166110985019429256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003724 (2 * n) * A033999 n

end

end A003709.P16166110985019429256

/-! ## A003709.P13036505588958871022

`A003724(A005843(n))/(-1)^n`
-/

namespace A003709.P13036505588958871022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003724 (A005843 n).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A003709.P13036505588958871022

/-! ## A003709.P971861041104567981

`A009042(n)/(2*n+1)`
-/

namespace A003709.P971861041104567981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009042 n : ℚ) / (2 * n + 1 : ℚ)

end

end A003709.P971861041104567981

/-! ## A003709.P17624927629613437152

`(-1)^n*A124322(A076921(2*n+1))`
-/

namespace A003709.P17624927629613437152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A124322 (A076921 (2 * n + 1)).toNat

end

end A003709.P17624927629613437152

/-!
# A003710: Expansion of e.g.f. cos(tan(x)) (even powers only).

The programs for A003710, there is no canonical definition to state claims against.
-/

/-! ## A003710.P17591007387126428466

`A003723(2*n)*A033999(n)`
-/

namespace A003710.P17591007387126428466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003723 (2 * n) * A033999 n

end

end A003710.P17591007387126428466

/-! ## A003710.P965261289588839808

`A009071(n)/Δ[n²]`
-/

namespace A003710.P965261289588839808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009071 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A003710.P965261289588839808

/-!
# A003711: Expansion of e.g.f. cos(tanh(x)) (even powers only).

The programs for A003711, there is no canonical definition to state claims against.
-/

/-! ## A003711.P8708090857002556194

`A009088(n)/(2*n+1)`
-/

namespace A003711.P8708090857002556194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009088 n : ℚ) / (2 * n + 1 : ℚ)

end

end A003711.P8708090857002556194

/-! ## A003711.P8519515325883763902

`A006229(2*n)*A033999(n)`
-/

namespace A003711.P8519515325883763902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006229 (2 * n) * A033999 n

end

end A003711.P8519515325883763902

/-! ## A003711.P9039224926545762500

`A006229(2*n)*A057077(2*n)`
-/

namespace A003711.P9039224926545762500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006229 (2 * n) * A057077 (2 * n)

end

end A003711.P9039224926545762500

/-!
# A003712: Expansion of e.g.f. sin(sin(x)) (odd powers only).

The programs for A003712, there is no canonical definition to state claims against.
-/

/-! ## A003712.P12849730958278620081

`A024253(n+1)/(n+1)`
-/

namespace A003712.P12849730958278620081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024253 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003712.P12849730958278620081

/-! ## A003712.P15044040799111370601

`(-1)^n*A003724(2*n+1)`
-/

namespace A003712.P15044040799111370601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A003724 (2 * n + 1)

end

end A003712.P15044040799111370601

/-! ## A003712.P17620529731052992571

`A033999(n)*A081443(2*n)`
-/

namespace A003712.P17620529731052992571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A081443 (2 * n)

end

end A003712.P17620529731052992571

/-! ## A003712.P11495071670635298462

`A003724(Δ[n²])*A033999(n)`
-/

namespace A003712.P11495071670635298462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003724 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A033999 n

end

end A003712.P11495071670635298462

/-! ## A003712.P17211119736753487789

`A062157(n+1)*A081443(2*n)`
-/

namespace A003712.P17211119736753487789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (n + 1) * A081443 (2 * n)

end

end A003712.P17211119736753487789

/-!
# A003713: Expansion of e.g.f. log(1/(1+log(1-x))).

The programs for A003713, there is no canonical definition to state claims against.
-/

/-! ## A003713.P5146779770314614878

`abs(A325872(∑[n]+1))`
-/

namespace A003713.P5146779770314614878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A325872 (∑ j ∈ Finset.range (n + 1), f1 j + 1)|

end

end A003713.P5146779770314614878

/-! ## A003713.P16088742201969918924

`A052809(n+1)/(n+1)`
-/

namespace A003713.P16088742201969918924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052809 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003713.P16088742201969918924

/-! ## A003713.P9202520934683404450

`A089064(n)+A052824(n)`
-/

namespace A003713.P9202520934683404450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089064 n + A052824 n

end

end A003713.P9202520934683404450

/-! ## A003713.P14627214964340598827

`lcm(A178334(n), A325872(∑[n]+1))`
-/

namespace A003713.P14627214964340598827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A178334 n) (A325872 (∑ j ∈ Finset.range (n + 1), f1 j + 1))

end

end A003713.P14627214964340598827

/-! ## A003713.P4900187339329094962

`record[gcd(A002262(n), A325872(n+1))]`
-/

namespace A003713.P4900187339329094962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A325872 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003713.P4900187339329094962

/-! ## A003713.P6794353086635961749

`lcm(A033999(n), A325872(A000124(n)))`
-/

namespace A003713.P6794353086635961749
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033999 n) (A325872 (A000124 n).toNat)

end

end A003713.P6794353086635961749

/-! ## A003713.P4893746412197634142

`A033999(n+1)*A325872(A000124(n))`
-/

namespace A003713.P4893746412197634142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) * A325872 (A000124 n).toNat

end

end A003713.P4893746412197634142

/-! ## A003713.P9615355889156419665

`A052828(n)-A104150(n)`
-/

namespace A003713.P9615355889156419665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052828 n - A104150 n

end

end A003713.P9615355889156419665

/-!
# A003714: Fibbinary numbers: if n = F(i1) + F(i2) + ... + F(ik) is the Zeckendorf representation of n (i.e., write n in Fibonacci number system) then a(n) = 2^(i1 - 2) + 2^(i2 - 2) + ... + 2^(ik - 2). Also numbers whose binary representation contains no two adjacent 1's.

The programs for A003714, the canonical program `A003714.P565032106299634425` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003714 has offset 0).

The definition of A003714 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A193564, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A003714.P565032106299634425

`a(A193564(n+1))*2^(A003849(n)+1)+A003849(n)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003714

/-- `a(A193564(n+1))*2^(A003849(n)+1)+A003849(n)` -/
def P565032106299634425.Spec : Prop :=
  ∀ n, P565032106299634425.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P4451103868378427044

`2^(A072649(n)-1)+a(n-A000045(1+A072649(n)))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A003714.P4451103868378427044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  (2 : ℚ) ^ (A072649 n - 1 : ℤ) + a ((n : ℤ) - A000045 (1 + A072649 n).toNat).toNat

end

end A003714.P4451103868378427044

namespace A003714

/-- `2^(A072649(n)-1)+a(n-A000045(1+A072649(n)))` -/
def P4451103868378427044.Spec : Prop :=
  ∀ n, P4451103868378427044.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P2494844010461851927

`A022340(n)/2`
-/

namespace A003714.P2494844010461851927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022340 n : ℚ) / 2

end

end A003714.P2494844010461851927

namespace A003714

/-- `A022340(n)/2` -/
def P2494844010461851927.Spec : Prop :=
  ∀ n, P2494844010461851927.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P375544807704934438

`A277335(n)/3`
-/

namespace A003714.P375544807704934438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277335 n : ℚ) / 3

end

end A003714.P375544807704934438

namespace A003714

/-- `A277335(n)/3` -/
def P375544807704934438.Spec : Prop :=
  ∀ n, P375544807704934438.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P14248885841804544166

`(A048297(n)-1)/3`
-/

namespace A003714.P14248885841804544166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048297 n - 1 : ℚ) / 3

end

end A003714.P14248885841804544166

namespace A003714

/-- `(A048297(n)-1)/3` -/
def P14248885841804544166.Spec : Prop :=
  ∀ n, P14248885841804544166.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P5865864194984922826

`(A022341(n)-1)/4`
-/

namespace A003714.P5865864194984922826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022341 n - 1 : ℚ) / 4

end

end A003714.P5865864194984922826

namespace A003714

/-- `(A022341(n)-1)/4` -/
def P5865864194984922826.Spec : Prop :=
  ∀ n, P5865864194984922826.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P8980738733344595360

`A022341(n)-A048297(n)`
-/

namespace A003714.P8980738733344595360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n - A048297 n

end

end A003714.P8980738733344595360

namespace A003714

/-- `A022341(n)-A048297(n)` -/
def P8980738733344595360.Spec : Prop :=
  ∀ n, P8980738733344595360.a n = A003714 n

end A003714

/-! ## A003714.P14112531568170883960

`A048297(n)-A118113(n)`
-/

namespace A003714.P14112531568170883960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048297 n - A118113 n

end

end A003714.P14112531568170883960

namespace A003714

/-- `A048297(n)-A118113(n)` -/
def P14112531568170883960.Spec : Prop :=
  ∀ n, P14112531568170883960.a n = A003714 n

end A003714

/-! ## A003714.P14610778351066126507

`A277335(n)-A022340(n)`
-/

namespace A003714.P14610778351066126507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277335 n - A022340 n

end

end A003714.P14610778351066126507

namespace A003714

/-- `A277335(n)-A022340(n)` -/
def P14610778351066126507.Spec : Prop :=
  ∀ n, P14610778351066126507.a n = A003714 n

end A003714

/-! ## A003714.P6017202245695147172

`∪[A022340(n), A022341(n)]`
-/

namespace A003714.P6017202245695147172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022340 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P6017202245695147172

namespace A003714

/-- `∪[A022340(n), A022341(n)]` -/
def P6017202245695147172.Spec : Prop :=
  ∀ n, (P6017202245695147172.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P2142352963316284590

`∪[A022341(n), A105425(n)]`
-/

namespace A003714.P2142352963316284590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022341 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105425 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P2142352963316284590

namespace A003714

/-- `∪[A022341(n), A105425(n)]` -/
def P2142352963316284590.Spec : Prop :=
  ∀ n, (P2142352963316284590.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P16307923024618537220

`∪[A000975(n), A153034(n+1)]`
-/

namespace A003714.P16307923024618537220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P16307923024618537220

namespace A003714

/-- `∪[A000975(n), A153034(n+1)]` -/
def P16307923024618537220.Spec : Prop :=
  ∀ n, (P16307923024618537220.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P13262148538647508743

`∪[A086638(n), A153034(n+1)]`
-/

namespace A003714.P13262148538647508743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086638 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P13262148538647508743

namespace A003714

/-- `∪[A086638(n), A153034(n+1)]` -/
def P13262148538647508743.Spec : Prop :=
  ∀ n, (P13262148538647508743.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P742251307678106590

`∪[A153034(n+1), A105425(n)]`
-/

namespace A003714.P742251307678106590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105425 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P742251307678106590

namespace A003714

/-- `∪[A153034(n+1), A105425(n)]` -/
def P742251307678106590.Spec : Prop :=
  ∀ n, (P742251307678106590.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P16886953197731509745

`∪[A126684(n+1), A153034(n+1)]`
-/

namespace A003714.P16886953197731509745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126684 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P16886953197731509745

namespace A003714

/-- `∪[A126684(n+1), A153034(n+1)]` -/
def P16886953197731509745.Spec : Prop :=
  ∀ n, (P16886953197731509745.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P15591375786803104950

`∪[A153034(n+1), A212591(n+1)]`
-/

namespace A003714.P15591375786803104950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003714.P15591375786803104950

namespace A003714

/-- `∪[A153034(n+1), A212591(n+1)]` -/
def P15591375786803104950.Spec : Prop :=
  ∀ n, (P15591375786803104950.a n : ℤ) = A003714 n

end A003714

/-! ## A003714.P10988892799820968819

`A004743(A219640(n)+1)`
-/

namespace A003714.P10988892799820968819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004743 (A219640 n + 1).toNat

end

end A003714.P10988892799820968819

namespace A003714

/-- `A004743(A219640(n)+1)` -/
def P10988892799820968819.Spec : Prop :=
  ∀ n, P10988892799820968819.a n = A003714 n

end A003714

/-! ## A003714.P13159381860710927529

`record[xor(2*n, n)/3]`
-/

namespace A003714.P13159381860710927529
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor (2 * n) n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003714.P13159381860710927529

namespace A003714

/-- `record[xor(2*n, n)/3]` -/
def P13159381860710927529.Spec : Prop :=
  ∀ n, P13159381860710927529.a n = (A003714 n : ℚ)

end A003714

/-! ## A003714.P18376727943034175385

`record[n-and(2*n, n)]`
-/

namespace A003714.P18376727943034175385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land (2 * n) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003714.P18376727943034175385

namespace A003714

/-- `record[n-and(2*n, n)]` -/
def P18376727943034175385.Spec : Prop :=
  ∀ n, P18376727943034175385.a n = A003714 n

end A003714

/-! ## A003714.P13451234434195987497

`record[xor(n, n+n)]/3`
-/

namespace A003714.P13451234434195987497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 3

end

end A003714.P13451234434195987497

namespace A003714

/-- `record[xor(n, n+n)]/3` -/
def P13451234434195987497.Spec : Prop :=
  ∀ n, P13451234434195987497.a n = (A003714 n : ℚ)

end A003714

/-!
# A003715: Expansion of e.g.f. sin(sin(sin(x))) (odd powers only).

The programs for A003715, there is no canonical definition to state claims against.
-/

/-! ## A003715.P8988682269220062280

`A212261(∑[n+3]+1)`
-/

namespace A003715.P8988682269220062280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212261 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A003715.P8988682269220062280

/-!
# A003716: Expansion of e.g.f. tan(sinh(x)) (odd powers only).

The programs for A003716, there is no canonical definition to state claims against.
-/

/-! ## A003716.P2464507807029127793

`A024274(n+1)/(n+1)`
-/

namespace A003716.P2464507807029127793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024274 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003716.P2464507807029127793

/-! ## A003716.P9779452052341371168

`A009683(n+1)/A004277(n+1)`
-/

namespace A003716.P9779452052341371168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009683 (n + 1) : ℚ) / (A004277 (n + 1) : ℚ)

end

end A003716.P9779452052341371168

/-! ## A003716.P5101396876445241040

`A009683(n+1)/A317440(n+1)`
-/

namespace A003716.P5101396876445241040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009683 (n + 1) : ℚ) / (A317440 (n + 1) : ℚ)

end

end A003716.P5101396876445241040

/-! ## A003716.P10418539036808130552

`A009683(n+1)/A000196((2*(n+1))²)`
-/

namespace A003716.P10418539036808130552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009683 (n + 1) : ℚ) / (A000196 ((2 * (n + 1)) ^ 2) : ℚ)

end

end A003716.P10418539036808130552

/-!
# A003717: Expansion of e.g.f. sin(tanh(x)) (odd powers only).

The programs for A003717, there is no canonical definition to state claims against.
-/

/-! ## A003717.P2777270639557897679

`(-1)^n*A006229(Δ[n²])`
-/

namespace A003717.P2777270639557897679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A006229 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003717.P2777270639557897679

/-! ## A003717.P7829648845183978709

`A006229(2*n+1)/(-1)^n`
-/

namespace A003717.P7829648845183978709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006229 (2 * n + 1) : ℚ) / ((-1) ^ n : ℚ)

end

end A003717.P7829648845183978709

/-! ## A003717.P7658770048403845691

`A006229(Δ[n²])*A033999(n)`
-/

namespace A003717.P7658770048403845691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006229 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A033999 n

end

end A003717.P7658770048403845691

/-! ## A003717.P9065829165298397157

`A006229(2*n+1)*A057077(2*n)`
-/

namespace A003717.P9065829165298397157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006229 (2 * n + 1) * A057077 (2 * n)

end

end A003717.P9065829165298397157

/-! ## A003717.P6978701717082249292

`A006229(2*n+1)*A092220(A155212(2*n+1))`
-/

namespace A003717.P6978701717082249292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006229 (2 * n + 1) * A092220 (A155212 (2 * n + 1)).toNat

end

end A003717.P6978701717082249292

/-!
# A003718: E.g.f. tan(tan(x)), zeros omitted.

The programs for A003718, there is no canonical definition to state claims against.
-/

/-! ## A003718.P12153737813765377415

`A024289(n+1)/(n+1)`
-/

namespace A003718.P12153737813765377415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024289 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003718.P12153737813765377415

/-! ## A003718.P10948700351536090368

`A009700(n+1)/(2*(n+1))`
-/

namespace A003718.P10948700351536090368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009700 (n + 1) : ℚ) / (2 * (n + 1) : ℚ)

end

end A003718.P10948700351536090368

/-! ## A003718.P12040780724298320050

`record[A024289(A059127(n))/A059127(n)]`
-/

namespace A003718.P12040780724298320050
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024289 (A059127 n).toNat : ℚ) / (A059127 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003718.P12040780724298320050

/-! ## A003718.P2032293148940085078

`record[A024289(A133310(n))/A133310(n)]`
-/

namespace A003718.P2032293148940085078
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024289 (A133310 n).toNat : ℚ) / (A133310 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003718.P2032293148940085078

/-!
# A003719: Expansion of tan(x)*cosh(x).

The programs for A003719, there is no canonical definition to state claims against.
-/

/-! ## A003719.P435648345522038069

`A009739(Δ[n²])`
-/

namespace A003719.P435648345522038069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009739 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003719.P435648345522038069

/-! ## A003719.P1382562308534066936

`A062272(Δ[n²])`
-/

namespace A003719.P1382562308534066936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062272 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003719.P1382562308534066936

/-! ## A003719.P14216262266973300786

`record[A062272(n*n%2)]`
-/

namespace A003719.P14216262266973300786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062272 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003719.P14216262266973300786

/-! ## A003719.P15630506396270178921

`record[A009739(lcm(4, n+1)/4)]`
-/

namespace A003719.P15630506396270178921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009739 (SequenceMachineLib.roundAway ((Nat.lcm 4 (n + 1) : ℚ) / 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003719.P15630506396270178921

/-! ## A003719.P14765758172236309161

`A062162(2*n+1)+A003701(2*n+1)`
-/

namespace A003719.P14765758172236309161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062162 (2 * n + 1) + A003701 (2 * n + 1)

end

end A003719.P14765758172236309161

/-!
# A003720: Expansion of e.g.f. tan(tan(tan(x))).

The programs for A003720, there is no canonical definition to state claims against.
-/

/-! ## A003720.P14151524159414873126

`A212267(∑[n+3]+1)`
-/

namespace A003720.P14151524159414873126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212267 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A003720.P14151524159414873126

/-! ## A003720.P13886703641599182402

`record[A212267(eq[2, A172281(n)])]`
-/

namespace A003720.P13886703641599182402
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172281 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212267 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003720.P13886703641599182402

/-! ## A003720.P14654899246807795104

`record[and(A049310(n), A212267(n+1))]`
-/

namespace A003720.P14654899246807795104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A049310 n) (A212267 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003720.P14654899246807795104

/-!
# A003721: Expansion of e.g.f. tan(tanh(x)) (odd powers only).

The programs for A003721, there is no canonical definition to state claims against.
-/

/-! ## A003721.P4778893569769213282

`A024303(n+1)/(n+1)`
-/

namespace A003721.P4778893569769213282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024303 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003721.P4778893569769213282

/-! ## A003721.P13176259440232343265

`A009718(n+1)/(2*(n+1))`
-/

namespace A003721.P13176259440232343265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009718 (n + 1) : ℚ) / (2 * (n + 1) : ℚ)

end

end A003721.P13176259440232343265

/-!
# A003722: Expansion of e.g.f. sin(sinh(x)) (odd powers only).

The programs for A003722, there is no canonical definition to state claims against.
-/

/-! ## A003722.P16800907072670887640

`A009059(2*n)`
-/

namespace A003722.P16800907072670887640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009059 (2 * n)

end

end A003722.P16800907072670887640

/-! ## A003722.P12910096789866261580

`(-1)^n*A002017(2*n+1)`
-/

namespace A003722.P12910096789866261580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A002017 (2 * n + 1)

end

end A003722.P12910096789866261580

/-! ## A003722.P1251055157334727953

`A002017(2*n+1)*A033999(n)`
-/

namespace A003722.P1251055157334727953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002017 (2 * n + 1) * A033999 n

end

end A003722.P1251055157334727953

/-! ## A003722.P18160196359160650249

`A002017(A005408(n))/A033999(n)`
-/

namespace A003722.P18160196359160650249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002017 (A005408 n).toNat : ℚ) / (A033999 n : ℚ)

end

end A003722.P18160196359160650249

/-! ## A003722.P12843560796814925092

`A024302(n+1)/(n+1)`
-/

namespace A003722.P12843560796814925092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024302 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003722.P12843560796814925092

/-!
# A003723: E.g.f. exp(tanh(x)).

The programs for A003723, there is no canonical definition to state claims against.
-/

/-! ## A003723.P4514442937238489410

`∑{#}[n, C(n, #)*A009266(#)]`
-/

namespace A003723.P4514442937238489410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A009266 k

end

end A003723.P4514442937238489410

/-! ## A003723.P7529153999586828571

`A009263(n+1)/(n+1)`
-/

namespace A003723.P7529153999586828571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009263 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003723.P7529153999586828571

/-! ## A003723.P6024331618062513829

`∑{#}[n, (-1)^(n-#)*C(n, #)*A009285(#)]`
-/

namespace A003723.P6024331618062513829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A009285 k : ℚ)

end

end A003723.P6024331618062513829

/-! ## A003723.P11827338464759081181

`A013123(n)+A013126(n)-A009263(n)`
-/

namespace A003723.P11827338464759081181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013123 n + (A013126 n - A009263 n)

end

end A003723.P11827338464759081181

/-! ## A003723.P17067672653226048784

`A013117(n)-n*a(n-1)` with `a(0)=1`
-/

namespace A003723.P17067672653226048784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A013117 n - (n : ℤ) * a (n - 1)

end

end A003723.P17067672653226048784

/-! ## A003723.P16582894058593967613

`A013117(n)-A009263(n)`
-/

namespace A003723.P16582894058593967613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013117 n - A009263 n

end

end A003723.P16582894058593967613

/-!
# A003724: Number of partitions of n-set into odd blocks.

The programs for A003724, there is no canonical definition to state claims against.
-/

/-! ## A003724.P15294870087521241943

`∑{#}[n, A136630(C(n+1, 2)+#)]`
-/

namespace A003724.P15294870087521241943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A136630 (Nat.choose (n + 1) 2 + k)

end

end A003724.P15294870087521241943

/-! ## A003724.P8432282796818139760

`A124322(A002620(n+1))`
-/

namespace A003724.P8432282796818139760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124322 (A002620 (n + 1)).toNat

end

end A003724.P8432282796818139760

/-! ## A003724.P15153832639576901012

`A009224(n+1)/(n+1)`
-/

namespace A003724.P15153832639576901012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009224 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A003724.P15153832639576901012

/-! ## A003724.P12875840247848940638

`∑{#}[n, (-1)^(n-#)*C(n, #)*A009283(#)]`
-/

namespace A003724.P12875840247848940638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A009283 k : ℚ)

end

end A003724.P12875840247848940638

/-! ## A003724.P5560199766098916017

`∑{#}[n, C(n, #)*A009227(#)]`
-/

namespace A003724.P5560199766098916017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A009227 k

end

end A003724.P5560199766098916017

/-! ## A003724.P3009027616416201649

`A013013(n)-A009224(n)`
-/

namespace A003724.P3009027616416201649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013013 n - A009224 n

end

end A003724.P3009027616416201649

/-!
# A003725: Expansion of e.g.f. exp( x * exp(-x) ).

The programs for A003725, the canonical program `A003725.P9136105309684254053` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003725 has offset 0).

The definition of A003725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003725.P9136105309684254053

`∑{#}[n, (-#)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003725

/-- `∑{#}[n, (-#)^(n-#)*C(n, #)]` -/
def P9136105309684254053.Spec : Prop :=
  ∀ n, P9136105309684254053.a n = (A003725 n : ℚ)

end A003725

/-! ## A003725.P14191307682183599683

`A215652(∑[n])`
-/

namespace A003725.P14191307682183599683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215652 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A003725.P14191307682183599683

namespace A003725

/-- `A215652(∑[n])` -/
def P14191307682183599683.Spec : Prop :=
  ∀ n, P14191307682183599683.a n = A003725 n

end A003725

/-! ## A003725.P1540950100500950963

`(-1)^n*A292952(n)`
-/

namespace A003725.P1540950100500950963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A292952 n

end

end A003725.P1540950100500950963

namespace A003725

/-- `(-1)^n*A292952(n)` -/
def P1540950100500950963.Spec : Prop :=
  ∀ n, P1540950100500950963.a n = A003725 n

end A003725

/-! ## A003725.P14565870174567925995

`A292952(n)/A062157((n+1)²/∏{p}[n+1, #])`
-/

namespace A003725.P14565870174567925995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292952 n : ℚ) / (A062157 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat : ℚ)

end

end A003725.P14565870174567925995

namespace A003725

/-- `A292952(n)/A062157((n+1)²/∏{p}[n+1, #])` -/
def P14565870174567925995.Spec : Prop :=
  ∀ n, P14565870174567925995.a n = (A003725 n : ℚ)

end A003725

/-! ## A003725.P12118674448650208684

`A033999(n)*A293015(A034856(n+1))`
-/

namespace A003725.P12118674448650208684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A293015 (A034856 (n + 1)).toNat

end

end A003725.P12118674448650208684

namespace A003725

/-- `A033999(n)*A293015(A034856(n+1))` -/
def P12118674448650208684.Spec : Prop :=
  ∀ n, P12118674448650208684.a n = A003725 n

end A003725

/-! ## A003725.P18147396125761491869

`A292948(∑[n+2]-1)`
-/

namespace A003725.P18147396125761491869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292948 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A003725.P18147396125761491869

namespace A003725

/-- `A292948(∑[n+2]-1)` -/
def P18147396125761491869.Spec : Prop :=
  ∀ n, P18147396125761491869.a n = A003725 n

end A003725

/-! ## A003725.P4313368887203126720

`A292973(∑[n+2]-1)`
-/

namespace A003725.P4313368887203126720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292973 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A003725.P4313368887203126720

namespace A003725

/-- `A292973(∑[n+2]-1)` -/
def P4313368887203126720.Spec : Prop :=
  ∀ n, P4313368887203126720.a n = A003725 n

end A003725

/-!
# A003726: Numbers with no 3 adjacent 1's in binary expansion.

The programs for A003726, the canonical program `A003726.P18272767649900120927` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003726 has offset 1).

The definition of A003726 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A003726.P18272767649900120927

`lt[a(and(2*n, n))+1, 5]` with `a(0)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003726

/-- `lt[a(and(2*n, n))+1, 5]` -/
def P18272767649900120927.Spec : Prop :=
  ∀ n, (P18272767649900120927.a n : ℤ) = A003726 (n + 1)

theorem P18272767649900120927.correct : P18272767649900120927.Spec := by
  intro n
  simp only [A003726, Nat.add_sub_cancel]

end A003726

/-! ## A003726.P13812770053617356018

`lt[2*a(and(n, 2*n)), 6]` with `a(0)=1`
-/

namespace A003726.P13812770053617356018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (Nat.land n (2 * n))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A003726.P13812770053617356018

namespace A003726

/-- `lt[2*a(and(n, 2*n)), 6]` -/
def P13812770053617356018.Spec : Prop :=
  ∀ n, (P13812770053617356018.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P6667285060239355795

`eq[0, and(n, 2*and(2*n, n))]`
-/

namespace A003726.P6667285060239355795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * Nat.land (2 * n) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P6667285060239355795

namespace A003726

/-- `eq[0, and(n, 2*and(2*n, n))]` -/
def P6667285060239355795.Spec : Prop :=
  ∀ n, (P6667285060239355795.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P8768747631896238522

`record[and(n, A269174(n))]`
-/

namespace A003726.P8768747631896238522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A269174 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003726.P8768747631896238522

namespace A003726

/-- `record[and(n, A269174(n))]` -/
def P8768747631896238522.Spec : Prop :=
  ∀ n, P8768747631896238522.a n = A003726 (n + 1)

end A003726

/-! ## A003726.P8563414748111792617

`∑[A319430(n)]-A319430(n)`
-/

namespace A003726.P8563414748111792617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319430 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A319430 n

end

end A003726.P8563414748111792617

namespace A003726

/-- `∑[A319430(n)]-A319430(n)` -/
def P8563414748111792617.Spec : Prop :=
  ∀ n, P8563414748111792617.a n = A003726 (n + 1)

end A003726

/-! ## A003726.P7406780605744550459

`record[n-A213370(A213370(n))]`
-/

namespace A003726.P7406780605744550459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A213370 (A213370 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003726.P7406780605744550459

namespace A003726

/-- `record[n-A213370(A213370(n))]` -/
def P7406780605744550459.Spec : Prop :=
  ∀ n, P7406780605744550459.a n = A003726 (n + 1)

end A003726

/-! ## A003726.P9763130511199366774

`comp[A004781(n+1)]`
-/

namespace A003726.P9763130511199366774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A003726.P9763130511199366774

namespace A003726

/-- `comp[A004781(n+1)]` -/
def P9763130511199366774.Spec : Prop :=
  ∀ n, (P9763130511199366774.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P15818657745761201737

`eq[0, A014081(and(n, 2*n))]`
-/

namespace A003726.P15818657745761201737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014081 (Nat.land n (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003726.P15818657745761201737

namespace A003726

/-- `eq[0, A014081(and(n, 2*n))]` -/
def P15818657745761201737.Spec : Prop :=
  ∀ n, (P15818657745761201737.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P4623480759467154077

`lt[A284569(n), 3]`
-/

namespace A003726.P4623480759467154077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284569 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A003726.P4623480759467154077

namespace A003726

/-- `lt[A284569(n), 3]` -/
def P4623480759467154077.Spec : Prop :=
  ∀ n, (P4623480759467154077.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P6934435520853465773

`eq[0, A014082(n)]`
-/

namespace A003726.P6934435520853465773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014082 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003726.P6934435520853465773

namespace A003726

/-- `eq[0, A014082(n)]` -/
def P6934435520853465773.Spec : Prop :=
  ∀ n, (P6934435520853465773.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P14108356948551904847

`eq[1, A329720(n)]`
-/

namespace A003726.P14108356948551904847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329720 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003726.P14108356948551904847

namespace A003726

/-- `eq[1, A329720(n)]` -/
def P14108356948551904847.Spec : Prop :=
  ∀ n, (P14108356948551904847.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P335061889523099568

`lt[A014081(A048735(n)), 1]`
-/

namespace A003726.P335061889523099568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014081 (A048735 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A003726.P335061889523099568

namespace A003726

/-- `lt[A014081(A048735(n)), 1]` -/
def P335061889523099568.Spec : Prop :=
  ∀ n, (P335061889523099568.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P2065069070476635819

`lt[A348710(A348710(n)), 1]`
-/

namespace A003726.P2065069070476635819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348710 (A348710 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A003726.P2065069070476635819

namespace A003726

/-- `lt[A348710(A348710(n)), 1]` -/
def P2065069070476635819.Spec : Prop :=
  ∀ n, (P2065069070476635819.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P16239202130019705377

`eq[A161903(n), A163617(n)]`
-/

namespace A003726.P16239202130019705377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163617 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P16239202130019705377

namespace A003726

/-- `eq[A161903(n), A163617(n)]` -/
def P16239202130019705377.Spec : Prop :=
  ∀ n, (P16239202130019705377.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P5131371663695874073

`eq[A106737(n), A245564(n)]`
-/

namespace A003726.P5131371663695874073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106737 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P5131371663695874073

namespace A003726

/-- `eq[A106737(n), A245564(n)]` -/
def P5131371663695874073.Spec : Prop :=
  ∀ n, (P5131371663695874073.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P8654097010065869550

`eq[A106737(n), A246029(n)]`
-/

namespace A003726.P8654097010065869550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106737 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246029 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P8654097010065869550

namespace A003726

/-- `eq[A106737(n), A246029(n)]` -/
def P8654097010065869550.Spec : Prop :=
  ∀ n, (P8654097010065869550.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P12693659047965695044

`eq[A102376(n), A255298(n)]`
-/

namespace A003726.P12693659047965695044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255298 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P12693659047965695044

namespace A003726

/-- `eq[A102376(n), A255298(n)]` -/
def P12693659047965695044.Spec : Prop :=
  ∀ n, (P12693659047965695044.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P10897584598008437304

`eq[A102376(n), A255300(n)]`
-/

namespace A003726.P10897584598008437304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255300 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P10897584598008437304

namespace A003726

/-- `eq[A102376(n), A255300(n)]` -/
def P10897584598008437304.Spec : Prop :=
  ∀ n, (P10897584598008437304.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P6878183923949788555

`eq[A102376(n), A255302(n)]`
-/

namespace A003726.P6878183923949788555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255302 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P6878183923949788555

namespace A003726

/-- `eq[A102376(n), A255302(n)]` -/
def P6878183923949788555.Spec : Prop :=
  ∀ n, (P6878183923949788555.a n : ℤ) = A003726 (n + 1)

end A003726

/-! ## A003726.P4434498289187967730

`eq[A161903(n), A269174(n)]`
-/

namespace A003726.P4434498289187967730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161903 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269174 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003726.P4434498289187967730

namespace A003726

/-- `eq[A161903(n), A269174(n)]` -/
def P4434498289187967730.Spec : Prop :=
  ∀ n, (P4434498289187967730.a n : ℤ) = A003726 (n + 1)

end A003726

/-!
# A003727: Expansion of e.g.f. exp(x * cosh(x)).

The programs for A003727, there is no canonical definition to state claims against.
-/

/-! ## A003727.P12093393578256097515

`A123541(∏[∑{digits}[A033995(n), #]])`
-/

namespace A003727.P12093393578256097515
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033995 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123541 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A003727.P12093393578256097515

/-! ## A003727.P16779398326253440828

`A064657(A046911(n)+A027555(n))`
-/

namespace A003727.P16779398326253440828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064657 (A046911 n + A027555 n).toNat

end

end A003727.P16779398326253440828

/-!
# A003728: Expansion of e.g.f. log(1+x*cos(x)).

The programs for A003728, there is no canonical definition to state claims against.
-/

/-! ## A003728.P11689380994084049743

`∑{#}[n, (-1)^(n-#)*C(n, #)*A296336(#)]`
-/

namespace A003728.P11689380994084049743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A296336 k : ℚ)

end

end A003728.P11689380994084049743

/-!
# A003729: Number of perfect matchings (or domino tilings) in graph C_{5} X P_{2n}.

The programs for A003729, there is no canonical definition to state claims against.
-/

/-! ## A003729.P17963764479800259534

`A028471(n+1)/A188899(n+1)`
-/

namespace A003729.P17963764479800259534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028471 (n + 1) : ℚ) / (A188899 (n + 1) : ℚ)

end

end A003729.P17963764479800259534

/-! ## A003729.P11401224195407254776

`A028471(n+1)/A005178(2*n+3)`
-/

namespace A003729.P11401224195407254776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028471 (n + 1) : ℚ) / (A005178 (2 * n + 3) : ℚ)

end

end A003729.P11401224195407254776

/-!
# A003730: Number of 2-factors in C_5 X P_n.

The programs for A003730, the canonical program `A003730.P5490994039736038576` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003730 has offset 1).

The definition of A003730 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003730.P3503663568094181803

`ogf((1+2x-14x^2+3x^3)/(1-9x+4x^2+22x^3-3x^4))`
-/

namespace A003730.P3503663568094181803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -14, 3] [1, -9, 4, 22, -3] n

end

end A003730.P3503663568094181803

namespace A003730

/-- `ogf((1+2x-14x^2+3x^3)/(1-9x+4x^2+22x^3-3x^4))` -/
def P3503663568094181803.Spec : Prop :=
  ∀ n, P3503663568094181803.a n = A003730 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3503663568094181803.correct : P3503663568094181803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003730, Nat.add_sub_cancel, A003730.P3503663568094181803.a, A003730.P5490994039736038576.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003730

/-! ## A003730.P5490994039736038576

`9*a(n-1)-4*a(n-2)-22*a(n-3)+3*a(n-4)` with `a(0)=1, a(1)=11, a(2)=81, a(3)=666`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003730

/-- `9*a(n-1)-4*a(n-2)-22*a(n-3)+3*a(n-4)` -/
def P5490994039736038576.Spec : Prop :=
  ∀ n, P5490994039736038576.a n = A003730 (n + 1)

theorem P5490994039736038576.correct : P5490994039736038576.Spec := by
  intro n
  simp only [A003730, Nat.add_sub_cancel]

end A003730

/-!
# A003731: Number of Hamiltonian cycles in C_5 X P_n.

The programs for A003731, the canonical program `A003731.P2152749325807349995` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003731 has offset 1).

The definition of A003731 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003731.P17420708603740085135

`ogf((1-x+4x^2-2x^3)/(1-6x+4x^2-2x^3))`
-/

namespace A003731.P17420708603740085135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 4, -2] [1, -6, 4, -2] n

end

end A003731.P17420708603740085135

namespace A003731

/-- `ogf((1-x+4x^2-2x^3)/(1-6x+4x^2-2x^3))` -/
def P17420708603740085135.Spec : Prop :=
  ∀ n, P17420708603740085135.a n = A003731 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17420708603740085135.correct : P17420708603740085135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003731, Nat.add_sub_cancel, A003731.P17420708603740085135.a, A003731.P2152749325807349995.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A003731

/-! ## A003731.P2152749325807349995

`6*a(n-1)-4*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=30, a(3)=160`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003731

/-- `6*a(n-1)-4*a(n-2)+2*a(n-3)` -/
def P2152749325807349995.Spec : Prop :=
  ∀ n, P2152749325807349995.a n = A003731 (n + 1)

theorem P2152749325807349995.correct : P2152749325807349995.Spec := by
  intro n
  simp only [A003731, Nat.add_sub_cancel]

end A003731

/-! ## A003731.P4041646697888593147

`A359855(A141214(n+1))`
-/

namespace A003731.P4041646697888593147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359855 (A141214 (n + 1)).toNat

end

end A003731.P4041646697888593147

namespace A003731

/-- `A359855(A141214(n+1))` -/
def P4041646697888593147.Spec : Prop :=
  ∀ n, P4041646697888593147.a n = A003731 (n + 1)

end A003731

/-!
# A003733: Number of spanning trees in C_5 X P_n.

The programs for A003733, the canonical program `A003733.P4419014243298460425` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003733 has offset 1).

The definition of A003733 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003733.P4419014243298460425

`5*A143699(n+1)²`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003733

/-- `5*A143699(n+1)²` -/
def P4419014243298460425.Spec : Prop :=
  ∀ n, P4419014243298460425.a n = A003733 (n + 1)

theorem P4419014243298460425.correct : P4419014243298460425.Spec := by
  intro n
  simp only [A003733, Nat.add_sub_cancel]

end A003733

/-! ## A003733.P10823613974934807446

`A173958(A056115(n)+11)`
-/

namespace A003733.P10823613974934807446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173958 (A056115 n + 11).toNat

end

end A003733.P10823613974934807446

namespace A003733

/-- `A173958(A056115(n)+11)` -/
def P10823613974934807446.Spec : Prop :=
  ∀ n, P10823613974934807446.a n = A003733 (n + 1)

end A003733

/-!
# A003735: Number of perfect matchings (or domino tilings) in W_5 X P_2n.

The programs for A003735, the canonical program `A003735.P17096264920570365029` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003735 has offset 1).

The definition of A003735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003735.P17096264920570365029

`ogf((29-87x+43x^2-x^3)/(1-44x+102x^2-44x^3+x^4))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003735

/-- `ogf((29-87x+43x^2-x^3)/(1-44x+102x^2-44x^3+x^4))` -/
def P17096264920570365029.Spec : Prop :=
  ∀ n, P17096264920570365029.a n = A003735 (n + 1)

theorem P17096264920570365029.correct : P17096264920570365029.Spec := by
  intro n
  simp only [A003735, Nat.add_sub_cancel]

end A003735

/-!
# A003737: Number of Hamiltonian cycles in W_5 X P_n.

The programs for A003737, the canonical program `A003737.P5989551735197770402` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003737 has offset 1).

The definition of A003737 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003737.P5989551735197770402

`ogf((4+40x+36x^2-264x^3-24x^4+624x^5-416x^6+64x^7)/(1-13x-50x^2+80x^3+120x^4-188x^5-32x^6+16x^7))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003737

/-- `ogf((4+40x+36x^2-264x^3-24x^4+624x^5-416x^6+64x^7)/(1-13x-50x^2+80x^3+120x^4-188x^5-32x^6+16x^7))` -/
def P5989551735197770402.Spec : Prop :=
  ∀ n, P5989551735197770402.a n = A003737 (n + 1)

theorem P5989551735197770402.correct : P5989551735197770402.Spec := by
  intro n
  simp only [A003737, Nat.add_sub_cancel]

end A003737

/-!
# A003739: Number of spanning trees in W_5 X P_n.

The programs for A003739, there is no canonical definition to state claims against.
-/

/-! ## A003739.P5349705517779754657

`A003745(n+1)/A003751(n+1)*A003745(n+1)`
-/

namespace A003739.P5349705517779754657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003745 (n + 1) : ℚ) / (A003751 (n + 1) : ℚ) * (A003745 (n + 1) : ℚ)

end

end A003739.P5349705517779754657

/-!
# A003741: Number of perfect matchings (or domino tilings) in O_5 X P_2n.

The programs for A003741, the canonical program `A003741.P498920840457330574` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003741 has offset 1).

The definition of A003741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003741.P498920840457330574

`ogf((40-403x+850x^2-523x^3+64x^4-x^5)/(1-65x+548x^2-995x^3+548x^4-65x^5+x^6))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003741

/-- `ogf((40-403x+850x^2-523x^3+64x^4-x^5)/(1-65x+548x^2-995x^3+548x^4-65x^5+x^6))` -/
def P498920840457330574.Spec : Prop :=
  ∀ n, P498920840457330574.a n = A003741 (n + 1)

theorem P498920840457330574.correct : P498920840457330574.Spec := by
  intro n
  simp only [A003741, Nat.add_sub_cancel]

end A003741

/-!
# A003745: Number of spanning trees in (K_5 - e) X P_n.

The programs for A003745, there is no canonical definition to state claims against.
-/

/-! ## A003745.P16112981877769534160

`sqrt(A003739(n+1))*sqrt(A003751(n+1))`
-/

namespace A003745.P16112981877769534160
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A003739 (n + 1) : ℝ) * Real.sqrt (A003751 (n + 1) : ℝ)

end

end A003745.P16112981877769534160

/-!
# A003747: Number of perfect matchings (or domino tilings) in K_5 X P_2n.

The programs for A003747, the canonical program `A003747.P8217283095631097986` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003747 has offset 1).

The definition of A003747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003747.P8217283095631097986

`ogf((56-75x+x^2)/(1-76x+76x^2-x^3))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003747

/-- `ogf((56-75x+x^2)/(1-76x+76x^2-x^3))` -/
def P8217283095631097986.Spec : Prop :=
  ∀ n, P8217283095631097986.a n = A003747 (n + 1)

theorem P8217283095631097986.correct : P8217283095631097986.Spec := by
  intro n
  simp only [A003747, Nat.add_sub_cancel]

end A003747

/-!
# A003748: Number of 2-factors in K_5 X P_n.

The programs for A003748, the canonical program `A003748.P8101432372811305035` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003748 has offset 1).

The definition of A003748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003748.P8101432372811305035

`ogf((12+250x-436x^2)/(1-47x-288x^2+436x^3))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003748

/-- `ogf((12+250x-436x^2)/(1-47x-288x^2+436x^3))` -/
def P8101432372811305035.Spec : Prop :=
  ∀ n, P8101432372811305035.a n = A003748 (n + 1)

theorem P8101432372811305035.correct : P8101432372811305035.Spec := by
  intro n
  simp only [A003748, Nat.add_sub_cancel]

end A003748

/-!
# A003749: Number of Hamiltonian cycles in K_5 X P_n.

The programs for A003749, the canonical program `A003749.P1810361851944825392` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003749 has offset 1).

The definition of A003749 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003749.P1810361851944825392

`ogf((12+144x-144x^2)/(1-28x-12x^2))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003749

/-- `ogf((12+144x-144x^2)/(1-28x-12x^2))` -/
def P1810361851944825392.Spec : Prop :=
  ∀ n, P1810361851944825392.a n = A003749 (n + 1)

theorem P1810361851944825392.correct : P1810361851944825392.Spec := by
  intro n
  simp only [A003749, Nat.add_sub_cancel]

end A003749

/-!
# A003751: Number of spanning trees in K_5 x P_n.

The programs for A003751, the canonical program `A003751.P9935531520569567770` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003751 has offset 1).

The definition of A003751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003751.P9935531520569567770

`125*A049682(n+1)²`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003751

/-- `125*A049682(n+1)²` -/
def P9935531520569567770.Spec : Prop :=
  ∀ n, P9935531520569567770.a n = A003751 (n + 1)

theorem P9935531520569567770.correct : P9935531520569567770.Spec := by
  intro n
  simp only [A003751, Nat.add_sub_cancel]

end A003751

/-! ## A003751.P4053046653194483763

`A003745(n+1)/A003739(n+1)*A003745(n+1)`
-/

namespace A003751.P4053046653194483763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003745 (n + 1) : ℚ) / (A003739 (n + 1) : ℚ) * (A003745 (n + 1) : ℚ)

end

end A003751.P4053046653194483763

namespace A003751

/-- `A003745(n+1)/A003739(n+1)*A003745(n+1)` -/
def P4053046653194483763.Spec : Prop :=
  ∀ n, P4053046653194483763.a n = (A003751 (n + 1) : ℚ)

end A003751

/-!
# A003752: Number of Hamiltonian paths in C_4 X P_n.

The programs for A003752, the canonical program `A003752.P7013025233175190745` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003752 has offset 1).

The definition of A003752 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003752.P7013025233175190745

`ogf((4+28x-64x^2+120x^3+84x^4-148x^5+16x^6+8x^7)/(1-11x+36x^2-16x^3-67x^4+9x^5+10x^6-2x^7))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003752

/-- `ogf((4+28x-64x^2+120x^3+84x^4-148x^5+16x^6+8x^7)/(1-11x+36x^2-16x^3-67x^4+9x^5+10x^6-2x^7))` -/
def P7013025233175190745.Spec : Prop :=
  ∀ n, P7013025233175190745.a n = A003752 (n + 1)

theorem P7013025233175190745.correct : P7013025233175190745.Spec := by
  intro n
  simp only [A003752, Nat.add_sub_cancel]

end A003752

/-! ## A003752.P11446594989313742208

`A173675(A110286(n))`
-/

namespace A003752.P11446594989313742208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173675 (A110286 n).toNat

end

end A003752.P11446594989313742208

namespace A003752

/-- `A173675(A110286(n))` -/
def P11446594989313742208.Spec : Prop :=
  ∀ n, P11446594989313742208.a n = A003752 (n + 1)

end A003752

/-!
# A003753: Number of spanning trees in C_4 X P_n.

The programs for A003753, the canonical program `A003753.P3837901775224364165` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003753 has offset 1).

The definition of A003753 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003753.P3837901775224364165

`4*A001109(n+1)*A098301(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003753

/-- `4*A001109(n+1)*A098301(n+1)` -/
def P3837901775224364165.Spec : Prop :=
  ∀ n, P3837901775224364165.a n = A003753 (n + 1)

theorem P3837901775224364165.correct : P3837901775224364165.Spec := by
  intro n
  simp only [A003753, Nat.add_sub_cancel]

end A003753

/-! ## A003753.P7209310187725304714

`A001353(n+1)²*A005319(n+1)`
-/

namespace A003753.P7209310187725304714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) ^ 2 * A005319 (n + 1)

end

end A003753.P7209310187725304714

namespace A003753

/-- `A001353(n+1)²*A005319(n+1)` -/
def P7209310187725304714.Spec : Prop :=
  ∀ n, P7209310187725304714.a n = A003753 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7209310187725304714.correct : P7209310187725304714.Spec := by
  sequence_tactic Tactics.window7_closers_references [A003753] [A003753.P7209310187725304714.a, A003753.P3837901775224364165.a] [A001109, A001109.P14455961844001046772.a, A001353, A001353.P13512861713370832559.a, A005319, A005319.P15449255435461724459.a, A098301, A098301.P15457888098146001279.a]

end A003753

/-! ## A003753.P1892709275547181801

`A052530(n+1)²*A001109(n+1)`
-/

namespace A003753.P1892709275547181801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) ^ 2 * A001109 (n + 1)

end

end A003753.P1892709275547181801

namespace A003753

/-- `A052530(n+1)²*A001109(n+1)` -/
def P1892709275547181801.Spec : Prop :=
  ∀ n, P1892709275547181801.a n = A003753 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1892709275547181801.correct : P1892709275547181801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003753] [A003753.P1892709275547181801.a, A003753.P3837901775224364165.a] [A001109, A001109.P14455961844001046772.a, A052530, A052530.P4486985900610601816.a, A098301, A098301.P15457888098146001279.a]

end A003753

/-! ## A003753.P17954518438995758479

`∑[A028230(n+1)]*Δ[A001653(n+1)]`
-/

namespace A003753.P17954518438995758479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A003753.P17954518438995758479

namespace A003753

/-- `∑[A028230(n+1)]*Δ[A001653(n+1)]` -/
def P17954518438995758479.Spec : Prop :=
  ∀ n, P17954518438995758479.a n = A003753 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17954518438995758479.correct : P17954518438995758479.Spec := by
  sequence_tactic Tactics.window7_closers_references [A003753] [A003753.P17954518438995758479.f1, A003753.P17954518438995758479.f2, A003753.P17954518438995758479.a, A003753.P3837901775224364165.a] [A001109, A001109.P14455961844001046772.a, A001653, A001653.P8010489916102110827.a, A028230, A028230.P9524290425764873719.a, A098301, A098301.P15457888098146001279.a]

end A003753

/-! ## A003753.P3294927285715913348

`A001109(n+1)*A001353(n+1)*A231896(n+1)`
-/

namespace A003753.P3294927285715913348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (n + 1) * A001353 (n + 1) * A231896 (n + 1)

end

end A003753.P3294927285715913348

namespace A003753

/-- `A001109(n+1)*A001353(n+1)*A231896(n+1)` -/
def P3294927285715913348.Spec : Prop :=
  ∀ n, P3294927285715913348.a n = A003753 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3294927285715913348.correct : P3294927285715913348.Spec := by
  sequence_tactic Tactics.window7_closers_references [A003753] [A003753.P3294927285715913348.a, A003753.P3837901775224364165.a] [A001109, A001109.P14455961844001046772.a, A001353, A001353.P13512861713370832559.a, A098301, A098301.P15457888098146001279.a, A231896, A231896.P4337462992292041080.a]

end A003753

/-!
# A003754: Numbers with no adjacent 0's in binary expansion.

The programs for A003754, the canonical program `A003754.P7281650019262553655` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003754 has offset 1).

The definition of A003754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A003754.P14296511445376724509

`A052499(n)-1`
-/

namespace A003754.P14296511445376724509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052499 n - 1

end

end A003754.P14296511445376724509

namespace A003754

/-- `A052499(n)-1` -/
def P14296511445376724509.Spec : Prop :=
  ∀ n, P14296511445376724509.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P8530958057535360676

`floor(A247648(n+1)/2)`
-/

namespace A003754.P8530958057535360676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A247648 (n + 1) : ℚ) / 2⌋

end

end A003754.P8530958057535360676

namespace A003754

/-- `floor(A247648(n+1)/2)` -/
def P8530958057535360676.Spec : Prop :=
  ∀ n, P8530958057535360676.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P350624388880962587

`(A380358(n+1)-3)/4`
-/

namespace A003754.P350624388880962587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A380358 (n + 1) - 3 : ℚ) / 4

end

end A003754.P350624388880962587

namespace A003754

/-- `(A380358(n+1)-3)/4` -/
def P350624388880962587.Spec : Prop :=
  ∀ n, P350624388880962587.a n = (A003754 (n + 1) : ℚ)

end A003754

/-! ## A003754.P5277796648233814363

`A247648(n+1)%A052499(n)`
-/

namespace A003754.P5277796648233814363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247648 (n + 1)) (A052499 n)

end

end A003754.P5277796648233814363

namespace A003754

/-- `A247648(n+1)%A052499(n)` -/
def P5277796648233814363.Spec : Prop :=
  ∀ n, P5277796648233814363.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P1883362830006541335

`A365809(n+1)%A052499(n)`
-/

namespace A003754.P1883362830006541335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365809 (n + 1)) (A052499 n)

end

end A003754.P1883362830006541335

namespace A003754

/-- `A365809(n+1)%A052499(n)` -/
def P1883362830006541335.Spec : Prop :=
  ∀ n, P1883362830006541335.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P14603692110064523154

`A380358(n+1)%A052499(n)`
-/

namespace A003754.P14603692110064523154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A380358 (n + 1)) (A052499 n)

end

end A003754.P14603692110064523154

namespace A003754

/-- `A380358(n+1)%A052499(n)` -/
def P14603692110064523154.Spec : Prop :=
  ∀ n, P14603692110064523154.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P8856643901091785494

`∪[A000975(n), A153033(n+1)]`
-/

namespace A003754.P8856643901091785494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153033 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003754.P8856643901091785494

namespace A003754

/-- `∪[A000975(n), A153033(n+1)]` -/
def P8856643901091785494.Spec : Prop :=
  ∀ n, (P8856643901091785494.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P1774379411611997330

`∪[A048329(n), A153033(n+1)]`
-/

namespace A003754.P1774379411611997330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048329 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153033 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003754.P1774379411611997330

namespace A003754

/-- `∪[A048329(n), A153033(n+1)]` -/
def P1774379411611997330.Spec : Prop :=
  ∀ n, (P1774379411611997330.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P8227906970104641180

`∪[A138587(n), A153033(n+1)]`
-/

namespace A003754.P8227906970104641180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138587 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153033 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003754.P8227906970104641180

namespace A003754

/-- `∪[A138587(n), A153033(n+1)]` -/
def P8227906970104641180.Spec : Prop :=
  ∀ n, (P8227906970104641180.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P6622776857274417338

`∪[A023746(n+1), A153033(n+1)]`
-/

namespace A003754.P6622776857274417338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153033 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A003754.P6622776857274417338

namespace A003754

/-- `∪[A023746(n+1), A153033(n+1)]` -/
def P6622776857274417338.Spec : Prop :=
  ∀ n, (P6622776857274417338.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P7281650019262553655

`(A365808(n+2)+1)/3-1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A003754

/-- `(A365808(n+2)+1)/3-1` -/
def P7281650019262553655.Spec : Prop :=
  ∀ n, P7281650019262553655.a n = (A003754 (n + 1) : ℚ)

end A003754

/-! ## A003754.P4454631642387256951

`A247648(n+1)+A247648(n+1)-A365808(n+2)`
-/

namespace A003754.P4454631642387256951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247648 (n + 1) + (A247648 (n + 1) - A365808 (n + 2))

end

end A003754.P4454631642387256951

namespace A003754

/-- `A247648(n+1)+A247648(n+1)-A365808(n+2)` -/
def P4454631642387256951.Spec : Prop :=
  ∀ n, P4454631642387256951.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P13061066065054817347

`A380358(n+1)+A365808(n+2)-A365809(n+1)`
-/

namespace A003754.P13061066065054817347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380358 (n + 1) + (A365808 (n + 2) - A365809 (n + 1))

end

end A003754.P13061066065054817347

namespace A003754

/-- `A380358(n+1)+A365808(n+2)-A365809(n+1)` -/
def P13061066065054817347.Spec : Prop :=
  ∀ n, P13061066065054817347.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P2631364544387900662

`lt[and(n, or(n, 2*n)+2), 2]`
-/

namespace A003754.P2631364544387900662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (Nat.lor n (2 * n) + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A003754.P2631364544387900662

namespace A003754

/-- `lt[and(n, or(n, 2*n)+2), 2]` -/
def P2631364544387900662.Spec : Prop :=
  ∀ n, (P2631364544387900662.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P13174290458071522316

`eq[and(n, 2*n+1), and(n, 3*n+2)]`
-/

namespace A003754.P13174290458071522316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003754.P13174290458071522316

namespace A003754

/-- `eq[and(n, 2*n+1), and(n, 3*n+2)]` -/
def P13174290458071522316.Spec : Prop :=
  ∀ n, (P13174290458071522316.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P17238127851837730864

`lt[A334076(n), 2]`
-/

namespace A003754.P17238127851837730864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334076 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A003754.P17238127851837730864

namespace A003754

/-- `lt[A334076(n), 2]` -/
def P17238127851837730864.Spec : Prop :=
  ∀ n, (P17238127851837730864.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P14783420757594821197

`∩[A004745(n+1), A367625(n+2)]`
-/

namespace A003754.P14783420757594821197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004745 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367625 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A003754.P14783420757594821197

namespace A003754

/-- `∩[A004745(n+1), A367625(n+2)]` -/
def P14783420757594821197.Spec : Prop :=
  ∀ n, (P14783420757594821197.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P7731847443313244586

`eq[0, A334076(2*n+1)]`
-/

namespace A003754.P7731847443313244586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334076 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003754.P7731847443313244586

namespace A003754

/-- `eq[0, A334076(2*n+1)]` -/
def P7731847443313244586.Spec : Prop :=
  ∀ n, (P7731847443313244586.a n : ℤ) = A003754 (n + 1)

end A003754

/-! ## A003754.P8013151452574872653

`record[A180200(n)]`
-/

namespace A003754.P8013151452574872653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180200 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003754.P8013151452574872653

namespace A003754

/-- `record[A180200(n)]` -/
def P8013151452574872653.Spec : Prop :=
  ∀ n, P8013151452574872653.a n = A003754 (n + 1)

end A003754

/-! ## A003754.P987830307388408826

`A180200(A336231(n+1))`
-/

namespace A003754.P987830307388408826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180200 (A336231 (n + 1)).toNat

end

end A003754.P987830307388408826

namespace A003754

/-- `A180200(A336231(n+1))` -/
def P987830307388408826.Spec : Prop :=
  ∀ n, P987830307388408826.a n = A003754 (n + 1)

end A003754

/-!
# A003755: Number of spanning trees in S_4 X P_n.

The programs for A003755, the canonical program `A003755.P15968671754711060225` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003755 has offset 1).

The definition of A003755 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003755.P3172311173491623404

`ogf((1+6x-16x^2+6x^3+x^4)/(1-48x+336x^2-582x^3+336x^4-48x^5+x^6))`
-/

namespace A003755.P3172311173491623404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -16, 6, 1] [1, -48, 336, -582, 336, -48, 1] n

end

end A003755.P3172311173491623404

namespace A003755

/-- `ogf((1+6x-16x^2+6x^3+x^4)/(1-48x+336x^2-582x^3+336x^4-48x^5+x^6))` -/
def P3172311173491623404.Spec : Prop :=
  ∀ n, P3172311173491623404.a n = A003755 (n + 1)

end A003755

/-! ## A003755.P15968671754711060225

`A001109(n+1)*A049684(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A003755

/-- `A001109(n+1)*A049684(n+1)` -/
def P15968671754711060225.Spec : Prop :=
  ∀ n, P15968671754711060225.a n = A003755 (n + 1)

theorem P15968671754711060225.correct : P15968671754711060225.Spec := by
  intro n
  simp only [A003755, Nat.add_sub_cancel]

end A003755

/-! ## A003755.P8531574372314853040

`A028477(1+2*n)/2`
-/

namespace A003755.P8531574372314853040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028477 (1 + 2 * n) : ℚ) / 2

end

end A003755.P8531574372314853040

namespace A003755

/-- `A028477(1+2*n)/2` -/
def P8531574372314853040.Spec : Prop :=
  ∀ n, P8531574372314853040.a n = (A003755 (n + 1) : ℚ)

end A003755

/-! ## A003755.P2755005376152652343

`A001906(n+1)²*A001109(n+1)`
-/

namespace A003755.P2755005376152652343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) ^ 2 * A001109 (n + 1)

end

end A003755.P2755005376152652343

namespace A003755

/-- `A001906(n+1)²*A001109(n+1)` -/
def P2755005376152652343.Spec : Prop :=
  ∀ n, P2755005376152652343.a n = A003755 (n + 1)

end A003755

/-! ## A003755.P16962358471716872779

`∑[A001653(n+1)]*A007598(2*(n+1))`
-/

namespace A003755.P16962358471716872779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A007598 (2 * (n + 1))

end

end A003755.P16962358471716872779

namespace A003755

/-- `∑[A001653(n+1)]*A007598(2*(n+1))` -/
def P16962358471716872779.Spec : Prop :=
  ∀ n, P16962358471716872779.a n = A003755 (n + 1)

end A003755

/-! ## A003755.P4773582112353527115

`A001109(n+1)*A001254(n+1)*A007598(n+1)`
-/

namespace A003755.P4773582112353527115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (n + 1) * A001254 (n + 1) * A007598 (n + 1)

end

end A003755.P4773582112353527115

namespace A003755

/-- `A001109(n+1)*A001254(n+1)*A007598(n+1)` -/
def P4773582112353527115.Spec : Prop :=
  ∀ n, P4773582112353527115.a n = A003755 (n + 1)

end A003755

/-!
# A003756: Number of spanning trees with degrees 1 and 3 in S_4 X P_{2n-1}.

The programs for A003756, the canonical program `A003756.P16593747742739327054` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003756 has offset 1).

The definition of A003756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003756.P9715097727524963545

`ogf((1-2x+8x^2+2x^3)/(1-2x-16x^2-4x^3))`
-/

namespace A003756.P9715097727524963545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 8, 2] [1, -2, -16, -4] n

end

end A003756.P9715097727524963545

namespace A003756

/-- `ogf((1-2x+8x^2+2x^3)/(1-2x-16x^2-4x^3))` -/
def P9715097727524963545.Spec : Prop :=
  ∀ n, P9715097727524963545.a n = A003756 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9715097727524963545.correct : P9715097727524963545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003756, Nat.add_sub_cancel, A003756.P9715097727524963545.a, A003756.P16593747742739327054.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A003756

/-! ## A003756.P16593747742739327054

`2*a(n-1)+16*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=0, a(2)=24, a(3)=54`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003756

/-- `2*a(n-1)+16*a(n-2)+4*a(n-3)` -/
def P16593747742739327054.Spec : Prop :=
  ∀ n, (P16593747742739327054.a n : ℤ) = A003756 (n + 1)

theorem P16593747742739327054.correct : P16593747742739327054.Spec := by
  intro n
  simp only [A003756, Nat.add_sub_cancel]

end A003756

/-!
# A003757: Number of perfect matchings (or domino tilings) in D_4 X P_(n-1).

The programs for A003757, the canonical program `A003757.P17535095117924034578` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003757 has offset 0).

The definition of A003757 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003757.P3431998625265039238

`ogf((x-x^3)/(1-x-6x^2-x^3+x^4))`
-/

namespace A003757.P3431998625265039238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -1, -6, -1, 1] n

end

end A003757.P3431998625265039238

namespace A003757

/-- `ogf((x-x^3)/(1-x-6x^2-x^3+x^4))` -/
def P3431998625265039238.Spec : Prop :=
  ∀ n, P3431998625265039238.a n = A003757 n

/-- Found by the tactic `generating_function`. -/
theorem P3431998625265039238.correct : P3431998625265039238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003757, Nat.add_sub_cancel, A003757.P3431998625265039238.a, A003757.P17535095117924034578.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003757

/-! ## A003757.P17535095117924034578

`a(n-1)+6*a(n-2)+a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=6`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003757

/-- `a(n-1)+6*a(n-2)+a(n-3)-a(n-4)` -/
def P17535095117924034578.Spec : Prop :=
  ∀ n, P17535095117924034578.a n = A003757 n

theorem P17535095117924034578.correct : P17535095117924034578.Spec := by
  intro n
  simp only [A003757]

end A003757

/-! ## A003757.P7832655494168941583

`A266003(A027302(n+1))+A186031(n+1)`
-/

namespace A003757.P7832655494168941583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266003 (A027302 (n + 1)).toNat + A186031 (n + 1)

end

end A003757.P7832655494168941583

namespace A003757

/-- `A266003(A027302(n+1))+A186031(n+1)` -/
def P7832655494168941583.Spec : Prop :=
  ∀ n, P7832655494168941583.a n = A003757 n

end A003757

/-!
# A003758: Number of 2-factors in D_4 X P_n.

The programs for A003758, the canonical program `A003758.P12553909493936070315` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003758 has offset 1).

The definition of A003758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003758.P8823299306951988470

`ogf((3x-2x^2-2x^3+x^4)/(1-3x-9x^2+3x^3+3x^4-x^5))`
-/

namespace A003758.P8823299306951988470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2, -2, 1] [1, -3, -9, 3, 3, -1] n

end

end A003758.P8823299306951988470

namespace A003758

/-- `ogf((3x-2x^2-2x^3+x^4)/(1-3x-9x^2+3x^3+3x^4-x^5))` -/
def P8823299306951988470.Spec : Prop :=
  ∀ n, P8823299306951988470.a n = A003758 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8823299306951988470.correct : P8823299306951988470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003758, Nat.add_sub_cancel, A003758.P8823299306951988470.a, A003758.P12553909493936070315.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003758

/-! ## A003758.P12553909493936070315

`3*a(n-1)+9*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=7, a(3)=46, a(4)=193`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003758

/-- `3*a(n-1)+9*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` -/
def P12553909493936070315.Spec : Prop :=
  ∀ n, P12553909493936070315.a n = A003758 (n + 1)

theorem P12553909493936070315.correct : P12553909493936070315.Spec := by
  intro n
  simp only [A003758, Nat.add_sub_cancel]

end A003758

/-!
# A003759: Number of Hamiltonian cycles in D_4 X P_n.

The programs for A003759, the canonical program `A003759.P3403202008220619426` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003759 has offset 1).

The definition of A003759 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003759.P6042155474575866878

`ogf(2x/(1-3x-3x^2+2x^3-x^4))`
-/

namespace A003759.P6042155474575866878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -3, -3, 2, -1] n

end

end A003759.P6042155474575866878

namespace A003759

/-- `ogf(2x/(1-3x-3x^2+2x^3-x^4))` -/
def P6042155474575866878.Spec : Prop :=
  ∀ n, P6042155474575866878.a n = A003759 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6042155474575866878.correct : P6042155474575866878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003759, Nat.add_sub_cancel, A003759.P6042155474575866878.a, A003759.P3403202008220619426.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003759

/-! ## A003759.P3403202008220619426

`3*a(n-1)+3*a(n-2)-2*a(n-3)+a(n-4)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=24`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003759

/-- `3*a(n-1)+3*a(n-2)-2*a(n-3)+a(n-4)` -/
def P3403202008220619426.Spec : Prop :=
  ∀ n, P3403202008220619426.a n = A003759 (n + 1)

theorem P3403202008220619426.correct : P3403202008220619426.Spec := by
  intro n
  simp only [A003759, Nat.add_sub_cancel]

end A003759

/-! ## A003759.P941443731136670119

`A296215(n)-A000035(A200731(n))`
-/

namespace A003759.P941443731136670119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296215 n - A000035 (A200731 n).toNat

end

end A003759.P941443731136670119

namespace A003759

/-- `A296215(n)-A000035(A200731(n))` -/
def P941443731136670119.Spec : Prop :=
  ∀ n, P941443731136670119.a n = A003759 (n + 1)

end A003759

/-!
# A003761: Number of spanning trees in D_4 X P_n.

The programs for A003761, the canonical program `A003761.P174387184741111402` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003761 has offset 1).

The definition of A003761 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003761.P174387184741111402

`3*A006238(n+1)*A001109(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A003761

/-- `3*A006238(n+1)*A001109(n+1)` -/
def P174387184741111402.Spec : Prop :=
  ∀ n, P174387184741111402.a n = A003761 (n + 1)

theorem P174387184741111402.correct : P174387184741111402.Spec := by
  intro n
  simp only [A003761, Nat.add_sub_cancel]

end A003761

/-! ## A003761.P108286589733892313

`A158880(n+1)/(2*A006238(n+1))`
-/

namespace A003761.P108286589733892313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158880 (n + 1) : ℚ) / (2 * A006238 (n + 1) : ℚ)

end

end A003761.P108286589733892313

namespace A003761

/-- `A158880(n+1)/(2*A006238(n+1))` -/
def P108286589733892313.Spec : Prop :=
  ∀ n, P108286589733892313.a n = (A003761 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P108286589733892313.correct : P108286589733892313.Spec := by
  intro n
  simp only [A003761, Nat.add_sub_cancel, A003761.P108286589733892313.a, A003761.P174387184741111402.a, A001109, A001109.P14455961844001046772.a, A006238, A006238.P18425104944193782718.a, A158880, A158880.P13135155835513871061.a, A001906, A001906.P15149022156944616941.a, A004254, A004254.P3368397127393006179.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A003761

/-!
# A003762: Number of spanning trees with degrees 1 and 3 in D_4 X P_n.

The programs for A003762, the canonical program `A003762.P1035396618645187055` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003762 has offset 1).

The definition of A003762 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003762.P1035396618645187055

`ogf((1+5x^2+18x^3+11x^4+48x^5+46x^6-20x^7+4x^8-4x^9-8x^10-12x^11-34x^12-16x^13-8x^14)/(1-4x+5x^2-30x^3-13x^4-36x^5-48x^6+76x^7+14x^8+36x^9-4x^10-8x^11+4x^12))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003762

/-- `ogf((1+5x^2+18x^3+11x^4+48x^5+46x^6-20x^7+4x^8-4x^9-8x^10-12x^11-34x^12-16x^13-8x^14)/(1-4x+5x^2-30x^3-13x^4-36x^5-48x^6+76x^7+14x^8+36x^9-4x^10-8x^11+4x^12))` -/
def P1035396618645187055.Spec : Prop :=
  ∀ n, P1035396618645187055.a n = A003762 (n + 1)

theorem P1035396618645187055.correct : P1035396618645187055.Spec := by
  intro n
  simp only [A003762, Nat.add_sub_cancel]

end A003762

/-! ## A003762.P17752329383836432251

`A051953(A316363(n+1)*A340603(n+1))`
-/

namespace A003762.P17752329383836432251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (A316363 (n + 1) * A340603 (n + 1)).toNat

end

end A003762.P17752329383836432251

namespace A003762

/-- `A051953(A316363(n+1)*A340603(n+1))` -/
def P17752329383836432251.Spec : Prop :=
  ∀ n, P17752329383836432251.a n = A003762 (n + 1)

end A003762

/-!
# A003763: Number of (undirected) Hamiltonian cycles on a 2n X 2n square grid of points.

The programs for A003763, there is no canonical definition to state claims against.
-/

/-! ## A003763.P4172744777758750290

`A321172(C(2*(n+1)-1, 2)+2*(n+1))`
-/

namespace A003763.P4172744777758750290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321172 (Nat.choose ((2 * (n + 1) : ℤ) - 1).toNat 2 + 2 * (n + 1))

end

end A003763.P4172744777758750290

/-! ## A003763.P17604098675765065718

`A222065(n+1)/2`
-/

namespace A003763.P17604098675765065718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222065 (n + 1) : ℚ) / 2

end

end A003763.P17604098675765065718

/-! ## A003763.P17856558352714430614

`record[A143246(n+2)/2]`
-/

namespace A003763.P17856558352714430614
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143246 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003763.P17856558352714430614

/-! ## A003763.P12332153075441185256

`A143246(2*(n+1))/2`
-/

namespace A003763.P12332153075441185256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143246 (2 * (n + 1)) : ℚ) / 2

end

end A003763.P12332153075441185256

/-!
# A003764: Number of 2-factors in W_4 X P_n.

The programs for A003764, the canonical program `A003764.P16202317440917969769` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003764 has offset 1).

The definition of A003764 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003764.P16202317440917969769

`ogf((1+7x-9x^2-16x^3+16x^4)/(1-6x-16x^2+29x^3+16x^4-16x^5))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003764

/-- `ogf((1+7x-9x^2-16x^3+16x^4)/(1-6x-16x^2+29x^3+16x^4-16x^5))` -/
def P16202317440917969769.Spec : Prop :=
  ∀ n, P16202317440917969769.a n = A003764 (n + 1)

theorem P16202317440917969769.correct : P16202317440917969769.Spec := by
  intro n
  simp only [A003764, Nat.add_sub_cancel]

end A003764

/-!
# A003765: Number of Hamiltonian cycles in W_4 X P_n.

The programs for A003765, the canonical program `A003765.P15626529224477993421` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003765 has offset 1).

The definition of A003765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003765.P15626529224477993421

`ogf((1+5x-7x^2-3x^3+12x^4-4x^5)/(1-5x-3x^2+19x^3-20x^4+4x^5))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003765

/-- `ogf((1+5x-7x^2-3x^3+12x^4-4x^5)/(1-5x-3x^2+19x^3-20x^4+4x^5))` -/
def P15626529224477993421.Spec : Prop :=
  ∀ n, P15626529224477993421.a n = A003765 (n + 1)

theorem P15626529224477993421.correct : P15626529224477993421.Spec := by
  intro n
  simp only [A003765, Nat.add_sub_cancel]

end A003765

/-!
# A003767: Number of spanning trees in (K_4 - e) X P_n.

The programs for A003767, the canonical program `A003767.P4752969417628511591` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003767 has offset 1).

The definition of A003767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003767.P4752969417628511591

`8*A001353(n+1)*A001110(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003767

/-- `8*A001353(n+1)*A001110(n+1)` -/
def P4752969417628511591.Spec : Prop :=
  ∀ n, P4752969417628511591.a n = A003767 (n + 1)

theorem P4752969417628511591.correct : P4752969417628511591.Spec := by
  intro n
  simp only [A003767, Nat.add_sub_cancel]

end A003767

/-! ## A003767.P4070029567165334312

`A001109(n+1)²*A234272(n+1)`
-/

namespace A003767.P4070029567165334312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 (n + 1) ^ 2 * A234272 (n + 1)

end

end A003767.P4070029567165334312

namespace A003767

/-- `A001109(n+1)²*A234272(n+1)` -/
def P4070029567165334312.Spec : Prop :=
  ∀ n, P4070029567165334312.a n = A003767 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4070029567165334312.correct : P4070029567165334312.Spec := by
  sequence_tactic Tactics.window7_closers_references [A003767] [A003767.P4070029567165334312.a, A003767.P4752969417628511591.a] [A001109, A001109.P14455961844001046772.a, A001110, A001110.P13771865071485673294.a, A001353, A001353.P13512861713370832559.a, A234272, A234272.P6511088581616772627.a]

end A003767

/-! ## A003767.P10048551511160677822

`A001108(2*(n+1))*A001353(n+1)`
-/

namespace A003767.P10048551511160677822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 (2 * (n + 1)) * A001353 (n + 1)

end

end A003767.P10048551511160677822

namespace A003767

/-- `A001108(2*(n+1))*A001353(n+1)` -/
def P10048551511160677822.Spec : Prop :=
  ∀ n, P10048551511160677822.a n = A003767 (n + 1)

end A003767

/-! ## A003767.P17827512257864182926

`A077985(2*n+1)²*A052530(n+1)`
-/

namespace A003767.P17827512257864182926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077985 (2 * n + 1) ^ 2 * A052530 (n + 1)

end

end A003767.P17827512257864182926

namespace A003767

/-- `A077985(2*n+1)²*A052530(n+1)` -/
def P17827512257864182926.Spec : Prop :=
  ∀ n, P17827512257864182926.a n = A003767 (n + 1)

end A003767

/-! ## A003767.P12036150576345990882

`A000129(2*(n+1))²*Δ[A079935(n+1)]`
-/

namespace A003767.P12036150576345990882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * (n + 1)) ^ 2 * (f1 (n + 1) - f1 n)

end

end A003767.P12036150576345990882

namespace A003767

/-- `A000129(2*(n+1))²*Δ[A079935(n+1)]` -/
def P12036150576345990882.Spec : Prop :=
  ∀ n, P12036150576345990882.a n = A003767 (n + 1)

end A003767

/-!
# A003768: Number of spanning trees with degrees 1 and 3 in W_4 X P_n.

The programs for A003768, the canonical program `A003768.P7692332462076336302` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003768 has offset 1).

The definition of A003768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003768.P7692332462076336302

`ogf((2-12x+44x^2-104x^3+68x^4+184x^5-444x^6+368x^7-48x^8-128x^10)/(1-14x+62x^2-148x^3+264x^4-336x^5+256x^6-128x^7+64x^8))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003768

/-- `ogf((2-12x+44x^2-104x^3+68x^4+184x^5-444x^6+368x^7-48x^8-128x^10)/(1-14x+62x^2-148x^3+264x^4-336x^5+256x^6-128x^7+64x^8))` -/
def P7692332462076336302.Spec : Prop :=
  ∀ n, P7692332462076336302.a n = A003768 (n + 1)

theorem P7692332462076336302.correct : P7692332462076336302.Spec := by
  intro n
  simp only [A003768, Nat.add_sub_cancel]

end A003768

/-!
# A003769: Number of perfect matchings (or domino tilings) in K_4 X P_n.

The programs for A003769, the canonical program `A003769.P10584258097594951045` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003769 has offset 1).

The definition of A003769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003769.P16975873729396488276

`ogf((3+4x-x^2)/(1-4x-4x^2+x^3))`
-/

namespace A003769.P16975873729396488276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, -1] [1, -4, -4, 1] n

end

end A003769.P16975873729396488276

namespace A003769

/-- `ogf((3+4x-x^2)/(1-4x-4x^2+x^3))` -/
def P16975873729396488276.Spec : Prop :=
  ∀ n, P16975873729396488276.a n = A003769 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16975873729396488276.correct : P16975873729396488276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003769, Nat.add_sub_cancel, A003769.P16975873729396488276.a, A003769.P10584258097594951045.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003769

/-! ## A003769.P10584258097594951045

`4*a(n-1)+4*a(n-2)-a(n-3)` with `a(0)=3, a(1)=16, a(2)=75`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003769

/-- `4*a(n-1)+4*a(n-2)-a(n-3)` -/
def P10584258097594951045.Spec : Prop :=
  ∀ n, P10584258097594951045.a n = A003769 (n + 1)

theorem P10584258097594951045.correct : P10584258097594951045.Spec := by
  intro n
  simp only [A003769, Nat.add_sub_cancel]

end A003769

/-! ## A003769.P835361930076753792

`1/7*(6*A030221(n+1)-A054477(n+1)+2*(-1)^(n+1))`
-/

namespace A003769.P835361930076753792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 7 * (6 * A030221 (n + 1) - A054477 (n + 1) + 2 * (-1) ^ (n + 1) : ℚ)

end

end A003769.P835361930076753792

namespace A003769

/-- `1/7*(6*A030221(n+1)-A054477(n+1)+2*(-1)^(n+1))` -/
def P835361930076753792.Spec : Prop :=
  ∀ n, P835361930076753792.a n = (A003769 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P835361930076753792.correct : P835361930076753792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003769] [A003769.P835361930076753792.a, A003769.P10584258097594951045.a] [A030221, A030221.P14145465776034217075.a, A054477, A054477.P7323039507278076901.a]

end A003769

/-! ## A003769.P2174940336214836529

`Δ[ogf(1/(1-4x-4x^2+x^3))]`
-/

namespace A003769.P2174940336214836529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, -4, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003769.P2174940336214836529

namespace A003769

/-- `Δ[ogf(1/(1-4x-4x^2+x^3))]` -/
def P2174940336214836529.Spec : Prop :=
  ∀ n, P2174940336214836529.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2174940336214836529.correct : P2174940336214836529.Spec := by
  sequence_tactic Tactics.keepers_merged [A003769] [A003769.P2174940336214836529.f1, A003769.P2174940336214836529.a, A003769.P10584258097594951045.a] []

end A003769

/-! ## A003769.P10491952591648965405

`Δ[A099025(n)]`
-/

namespace A003769.P10491952591648965405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099025 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003769.P10491952591648965405

namespace A003769

/-- `Δ[A099025(n)]` -/
def P10491952591648965405.Spec : Prop :=
  ∀ n, P10491952591648965405.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10491952591648965405.correct : P10491952591648965405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003769] [A003769.P10491952591648965405.f1, A003769.P10491952591648965405.a, A003769.P10584258097594951045.a] [A099025, A099025.P10078255691604030868.a]

end A003769

/-! ## A003769.P11853411254252345442

`A005386(n+2)`
-/

namespace A003769.P11853411254252345442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005386 (n + 2)

end

end A003769.P11853411254252345442

namespace A003769

/-- `A005386(n+2)` -/
def P11853411254252345442.Spec : Prop :=
  ∀ n, P11853411254252345442.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11853411254252345442.correct : P11853411254252345442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003769] [A003769.P11853411254252345442.a, A003769.P10584258097594951045.a] [A005386, A005386.P16618846221246300221.a]

end A003769

/-! ## A003769.P13864166751571161007

`A099025(n+1)-A099025(n)`
-/

namespace A003769.P13864166751571161007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099025 (n + 1) - A099025 n

end

end A003769.P13864166751571161007

namespace A003769

/-- `A099025(n+1)-A099025(n)` -/
def P13864166751571161007.Spec : Prop :=
  ∀ n, P13864166751571161007.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13864166751571161007.correct : P13864166751571161007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003769] [A003769.P13864166751571161007.a, A003769.P10584258097594951045.a] [A099025, A099025.P10078255691604030868.a]

end A003769

/-! ## A003769.P5921140093007477499

`A136210(n+2)*A136211(n+1)`
-/

namespace A003769.P5921140093007477499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136210 (n + 2) * A136211 (n + 1)

end

end A003769.P5921140093007477499

namespace A003769

/-- `A136210(n+2)*A136211(n+1)` -/
def P5921140093007477499.Spec : Prop :=
  ∀ n, P5921140093007477499.a n = A003769 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5921140093007477499.correct : P5921140093007477499.Spec := by
  sequence_tactic Tactics.window7_closers_references [A003769] [A003769.P5921140093007477499.a, A003769.P10584258097594951045.a] [A136210, A136210.P3628735121719116591.a, A136211, A136211.P9325075474336261787.a]

end A003769

/-! ## A003769.P17435560650858480396

`A136211(n+1)²*A010684(n+1)`
-/

namespace A003769.P17435560650858480396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136211 (n + 1) ^ 2 * A010684 (n + 1)

end

end A003769.P17435560650858480396

namespace A003769

/-- `A136211(n+1)²*A010684(n+1)` -/
def P17435560650858480396.Spec : Prop :=
  ∀ n, P17435560650858480396.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17435560650858480396.correct : P17435560650858480396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003769] [A003769.P17435560650858480396.a, A003769.P10584258097594951045.a] [A010684, A010684.P11440423886746696901.a, A136211, A136211.P9325075474336261787.a]

end A003769

/-! ## A003769.P285156939246508456

`Δ[A136211(n+1)*A136211(A028310(n))]`
-/

namespace A003769.P285156939246508456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136211 (n + 1) * A136211 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003769.P285156939246508456

namespace A003769

/-- `Δ[A136211(n+1)*A136211(A028310(n))]` -/
def P285156939246508456.Spec : Prop :=
  ∀ n, P285156939246508456.a n = A003769 (n + 1)

end A003769

/-! ## A003769.P18100135824317098235

`A136210(n+2)/A010684(n+1)*A136210(n+2)`
-/

namespace A003769.P18100135824317098235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136210 (n + 2) : ℚ) / (A010684 (n + 1) : ℚ) * (A136210 (n + 2) : ℚ)

end

end A003769.P18100135824317098235

namespace A003769

/-- `A136210(n+2)/A010684(n+1)*A136210(n+2)` -/
def P18100135824317098235.Spec : Prop :=
  ∀ n, P18100135824317098235.a n = (A003769 (n + 1) : ℚ)

end A003769

/-! ## A003769.P8000477528657629443

`Δ[∑[5*a(n-1)-a(n-2)]-a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A003769.P8000477528657629443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f2 =>
  5 * f2 (n - 1) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003769.P8000477528657629443

namespace A003769

/-- `Δ[∑[5*a(n-1)-a(n-2)]-a(n-1)]` -/
def P8000477528657629443.Spec : Prop :=
  ∀ n, P8000477528657629443.a n = A003769 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8000477528657629443.correct : P8000477528657629443.Spec := by
  sequence_tactic Tactics.keepers_merged [A003769] [A003769.P8000477528657629443.f2, A003769.P8000477528657629443.f1, A003769.P8000477528657629443.a, A003769.P10584258097594951045.a] []

end A003769

/-! ## A003769.P14038483179966139774

`A136210(n+2)²/A010684(n+1)`
-/

namespace A003769.P14038483179966139774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136210 (n + 2) ^ 2 : ℚ) / (A010684 (n + 1) : ℚ)

end

end A003769.P14038483179966139774

namespace A003769

/-- `A136210(n+2)²/A010684(n+1)` -/
def P14038483179966139774.Spec : Prop :=
  ∀ n, P14038483179966139774.a n = (A003769 (n + 1) : ℚ)

end A003769

/-!
# A003770: Number of 2-factors in K_4 X P_n.

The programs for A003770, the canonical program `A003770.P8191203884457100880` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003770 has offset 1).

The definition of A003770 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003770.P9046534860691211795

`ogf((3+9x-12x^2)/(1-11x-8x^2+12x^3))`
-/

namespace A003770.P9046534860691211795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 9, -12] [1, -11, -8, 12] n

end

end A003770.P9046534860691211795

namespace A003770

/-- `ogf((3+9x-12x^2)/(1-11x-8x^2+12x^3))` -/
def P9046534860691211795.Spec : Prop :=
  ∀ n, P9046534860691211795.a n = A003770 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9046534860691211795.correct : P9046534860691211795.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003770, Nat.add_sub_cancel, A003770.P9046534860691211795.a, A003770.P8191203884457100880.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003770

/-! ## A003770.P8191203884457100880

`11*a(n-1)+8*a(n-2)-12*a(n-3)` with `a(0)=3, a(1)=42, a(2)=474`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003770

/-- `11*a(n-1)+8*a(n-2)-12*a(n-3)` -/
def P8191203884457100880.Spec : Prop :=
  ∀ n, P8191203884457100880.a n = A003770 (n + 1)

theorem P8191203884457100880.correct : P8191203884457100880.Spec := by
  intro n
  simp only [A003770, Nat.add_sub_cancel]

end A003770

/-!
# A003771: Number of Hamiltonian cycles in K_4 X P_n.

The programs for A003771, the canonical program `A003771.P12926143704017130782` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003771 has offset 1).

The definition of A003771 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003771.P206054034356460469

`ogf((3+9x-6x^2)/(1-7x+2x^2))`
-/

namespace A003771.P206054034356460469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 9, -6] [1, -7, 2] n

end

end A003771.P206054034356460469

namespace A003771

/-- `ogf((3+9x-6x^2)/(1-7x+2x^2))` -/
def P206054034356460469.Spec : Prop :=
  ∀ n, P206054034356460469.a n = A003771 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P206054034356460469.correct : P206054034356460469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003771, Nat.add_sub_cancel, A003771.P206054034356460469.a, A003771.P12926143704017130782.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A003771

/-! ## A003771.P12926143704017130782

`7*a(n-1)-2*a(n-2)` with `a(0)=3, a(1)=30, a(2)=198`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003771

/-- `7*a(n-1)-2*a(n-2)` -/
def P12926143704017130782.Spec : Prop :=
  ∀ n, P12926143704017130782.a n = A003771 (n + 1)

theorem P12926143704017130782.correct : P12926143704017130782.Spec := by
  intro n
  simp only [A003771, Nat.add_sub_cancel]

end A003771

/-!
# A003773: Number of spanning trees in K_4 X P_n.

The programs for A003773, the canonical program `A003773.P106308813800989571` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003773 has offset 1).

The definition of A003773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003773.P106308813800989571

`16*A001109(n+1)^3`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003773

/-- `16*A001109(n+1)^3` -/
def P106308813800989571.Spec : Prop :=
  ∀ n, P106308813800989571.a n = A003773 (n + 1)

theorem P106308813800989571.correct : P106308813800989571.Spec := by
  intro n
  simp only [A003773, Nat.add_sub_cancel]

end A003773

/-! ## A003773.P16114470414264147072

`16*A001109(n+1)*A001110(n+1)`
-/

namespace A003773.P16114470414264147072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A001109 (n + 1) * A001110 (n + 1)

end

end A003773.P16114470414264147072

namespace A003773

/-- `16*A001109(n+1)*A001110(n+1)` -/
def P16114470414264147072.Spec : Prop :=
  ∀ n, P16114470414264147072.a n = A003773 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16114470414264147072.correct : P16114470414264147072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003773] [A003773.P16114470414264147072.a, A003773.P106308813800989571.a] [A001109, A001109.P14455961844001046772.a, A001110, A001110.P13771865071485673294.a]

end A003773

/-! ## A003773.P2681029306205728052

`35*A097731(n)/2-3*A001109(n+1)/2`
-/

namespace A003773.P2681029306205728052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (35 * A097731 n : ℚ) / 2 - (3 * A001109 (n + 1) : ℚ) / 2

end

end A003773.P2681029306205728052

namespace A003773

/-- `35*A097731(n)/2-3*A001109(n+1)/2` -/
def P2681029306205728052.Spec : Prop :=
  ∀ n, P2681029306205728052.a n = (A003773 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2681029306205728052.correct : P2681029306205728052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003773] [A003773.P2681029306205728052.a, A003773.P106308813800989571.a] [A001109, A001109.P14455961844001046772.a, A097731, A097731.P11834956430525248854.a]

end A003773

/-! ## A003773.P699750998652381228

`2*A110272(2*(n+1))`
-/

namespace A003773.P699750998652381228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110272 (2 * (n + 1))

end

end A003773.P699750998652381228

namespace A003773

/-- `2*A110272(2*(n+1))` -/
def P699750998652381228.Spec : Prop :=
  ∀ n, P699750998652381228.a n = A003773 (n + 1)

end A003773

/-! ## A003773.P16913617122619875094

`2*A001542(n+1)^3`
-/

namespace A003773.P16913617122619875094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001542 (n + 1) ^ 3

end

end A003773.P16913617122619875094

namespace A003773

/-- `2*A001542(n+1)^3` -/
def P16913617122619875094.Spec : Prop :=
  ∀ n, P16913617122619875094.a n = A003773 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16913617122619875094.correct : P16913617122619875094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003773] [A003773.P16913617122619875094.a, A003773.P106308813800989571.a] [A001109, A001109.P14455961844001046772.a, A001542, A001542.P12377176778292333708.a]

end A003773

/-!
# A003774: Number of spanning trees with degrees 1 and 3 in K_4 X P_n.

The programs for A003774, the canonical program `A003774.P10747083592168915513` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003774 has offset 1).

The definition of A003774 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003774.P10747083592168915513

`ogf((4+80x^2+48x^3+192x^5+96x^6)/(1-12x-4x^2-48x^3))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003774

/-- `ogf((4+80x^2+48x^3+192x^5+96x^6)/(1-12x-4x^2-48x^3))` -/
def P10747083592168915513.Spec : Prop :=
  ∀ n, P10747083592168915513.a n = A003774 (n + 1)

theorem P10747083592168915513.correct : P10747083592168915513.Spec := by
  intro n
  simp only [A003774, Nat.add_sub_cancel]

end A003774

/-!
# A003775: Number of perfect matchings (or domino tilings) in P_5 X P_2n.

The programs for A003775, the canonical program `A003775.P14441579626080682304` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003775 has offset 0).

The definition of A003775 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003775.P14441579626080682304

`ogf((1-7x+7x^2-x^3)/(1-15x+32x^2-15x^3+x^4))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003775

/-- `ogf((1-7x+7x^2-x^3)/(1-15x+32x^2-15x^3+x^4))` -/
def P14441579626080682304.Spec : Prop :=
  ∀ n, P14441579626080682304.a n = A003775 n

theorem P14441579626080682304.correct : P14441579626080682304.Spec := by
  intro n
  simp only [A003775]

end A003775

/-! ## A003775.P26243361918997086

`A189003(2*n)`
-/

namespace A003775.P26243361918997086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (2 * n)

end

end A003775.P26243361918997086

namespace A003775

/-- `A189003(2*n)` -/
def P26243361918997086.Spec : Prop :=
  ∀ n, P26243361918997086.a n = A003775 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P26243361918997086.correct : P26243361918997086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003775] [A003775.P26243361918997086.a, A003775.P14441579626080682304.a] [A189003, A189003.P17329327085682196111.a]

end A003775

/-! ## A003775.P7147147668844698600

`A398678(Δ[n²])`
-/

namespace A003775.P7147147668844698600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398678 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003775.P7147147668844698600

namespace A003775

/-- `A398678(Δ[n²])` -/
def P7147147668844698600.Spec : Prop :=
  ∀ n, P7147147668844698600.a n = A003775 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7147147668844698600.correct : P7147147668844698600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003775] [A003775.P7147147668844698600.f1, A003775.P7147147668844698600.a, A003775.P14441579626080682304.a] [A398678, A398678.P17468635417467204317.a]

end A003775

/-! ## A003775.P15034595042514264548

`record[A189003(n)/(-1)^n]`
-/

namespace A003775.P15034595042514264548
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189003 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P15034595042514264548

namespace A003775

/-- `record[A189003(n)/(-1)^n]` -/
def P15034595042514264548.Spec : Prop :=
  ∀ n, P15034595042514264548.a n = (A003775 n : ℚ)

end A003775

/-! ## A003775.P18207781656185873974

`record[A189003(A014681(n))]`
-/

namespace A003775.P18207781656185873974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P18207781656185873974

namespace A003775

/-- `record[A189003(A014681(n))]` -/
def P18207781656185873974.Spec : Prop :=
  ∀ n, P18207781656185873974.a n = A003775 n

end A003775

/-! ## A003775.P9295210327580711237

`record[A189003(log2(A224783(n)))]`
-/

namespace A003775.P9295210327580711237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (SequenceMachineLib.roundAway (Real.logb 2 (A224783 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P9295210327580711237

namespace A003775

/-- `record[A189003(log2(A224783(n)))]` -/
def P9295210327580711237.Spec : Prop :=
  ∀ n, P9295210327580711237.a n = A003775 n

end A003775

/-! ## A003775.P12635225967169836492

`record[A189003(A026741(n)+1)]`
-/

namespace A003775.P12635225967169836492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (A026741 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P12635225967169836492

namespace A003775

/-- `record[A189003(A026741(n)+1)]` -/
def P12635225967169836492.Spec : Prop :=
  ∀ n, P12635225967169836492.a n = A003775 n

end A003775

/-! ## A003775.P7034432122242270526

`Δ[A004254(n)]*A122367(n)`
-/

namespace A003775.P7034432122242270526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A122367 n

end

end A003775.P7034432122242270526

namespace A003775

/-- `Δ[A004254(n)]*A122367(n)` -/
def P7034432122242270526.Spec : Prop :=
  ∀ n, P7034432122242270526.a n = A003775 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7034432122242270526.correct : P7034432122242270526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003775] [A003775.P7034432122242270526.f1, A003775.P7034432122242270526.a, A003775.P14441579626080682304.a] [A004254, A004254.P3368397127393006179.a, A122367, A122367.P7867433205098725434.a]

end A003775

/-! ## A003775.P4947054550011910554

`record[A189003(abs(A009001(n))-1)]`
-/

namespace A003775.P4947054550011910554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (|A009001 n| - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P4947054550011910554

namespace A003775

/-- `record[A189003(abs(A009001(n))-1)]` -/
def P4947054550011910554.Spec : Prop :=
  ∀ n, P4947054550011910554.a n = A003775 n

end A003775

/-! ## A003775.P17277033287984768638

`record[A189003(abs(n/A009001(n)))]`
-/

namespace A003775.P17277033287984768638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189003 (SequenceMachineLib.roundAway |(n : ℚ) / (A009001 n : ℚ)|).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003775.P17277033287984768638

namespace A003775

/-- `record[A189003(abs(n/A009001(n)))]` -/
def P17277033287984768638.Spec : Prop :=
  ∀ n, P17277033287984768638.a n = A003775 n

end A003775

/-!
# A003776: Number of 2-factors in P_5 X P_2n.

The programs for A003776, the canonical program `A003776.P12335821374355078500` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003776 has offset 1).

The definition of A003776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003776.P12335821374355078500

`ogf((3-18x+15x^2)/(1-24x+57x^2-26x^3))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003776

/-- `ogf((3-18x+15x^2)/(1-24x+57x^2-26x^3))` -/
def P12335821374355078500.Spec : Prop :=
  ∀ n, P12335821374355078500.a n = A003776 (n + 1)

theorem P12335821374355078500.correct : P12335821374355078500.Spec := by
  intro n
  simp only [A003776, Nat.add_sub_cancel]

end A003776

/-!
# A003777: a(n) = n^3 + n^2 - 1.

The programs for A003777, the canonical program `A003777.P10121058096625278706` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003777 has offset 1).

The definition of A003777 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^3+(n+1)²-1` (program `A003777.P10121058096625278706`, by `A003777.P10121058096625278706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A003777.P1430602462649849552

`ogf((1+7x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A003777.P1430602462649849552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, -3, 1] [1, -4, 6, -4, 1] n

end

end A003777.P1430602462649849552

namespace A003777

/-- `ogf((1+7x-3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P1430602462649849552.Spec : Prop :=
  ∀ n, P1430602462649849552.a n = A003777 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1430602462649849552.correct : P1430602462649849552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A003777, Nat.add_sub_cancel, A003777.P1430602462649849552.a, A003777.P10121058096625278706.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A003777

/-! ## A003777.P10121058096625278706

`(n+1)^3+(n+1)²-1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A003777

/-- `(n+1)^3+(n+1)²-1` -/
def P10121058096625278706.Spec : Prop :=
  ∀ n, P10121058096625278706.a n = A003777 (n + 1)

theorem P10121058096625278706.correct : P10121058096625278706.Spec := by
  intro n
  simp only [A003777, Nat.add_sub_cancel]

end A003777

/-! ## A003777.P6716660452674506684

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=11, a(2)=35, a(3)=79`
-/

namespace A003777.P6716660452674506684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11, 35, 79] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A003777.P6716660452674506684

namespace A003777

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6716660452674506684.Spec : Prop :=
  ∀ n, P6716660452674506684.a n = A003777 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6716660452674506684.correct : P6716660452674506684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A003777, Nat.add_sub_cancel, A003777.P6716660452674506684.a, A003777.P10121058096625278706.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A003777, Nat.add_sub_cancel, A003777.P6716660452674506684.a, A003777.P10121058096625278706.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A003777

/-! ## A003777.P15910824961203528682

`lcm(2+n, (n+1)²)-1`
-/

namespace A003777.P15910824961203528682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (2 + n) ((n + 1) ^ 2) : ℤ) - 1

end

end A003777.P15910824961203528682

namespace A003777

/-- `lcm(2+n, (n+1)²)-1` -/
def P15910824961203528682.Spec : Prop :=
  ∀ n, P15910824961203528682.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P10736537684354122408

`or(1, (1+(2+n)²)*n)`
-/

namespace A003777.P10736537684354122408
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((1 + (2 + n) ^ 2) * n)

end

end A003777.P10736537684354122408

namespace A003777

/-- `or(1, (1+(2+n)²)*n)` -/
def P10736537684354122408.Spec : Prop :=
  ∀ n, (P10736537684354122408.a n : ℤ) = A003777 (n + 1)

end A003777

/-! ## A003777.P4085117201134809801

`xor(1, ((n+2)²+1)*n)`
-/

namespace A003777.P4085117201134809801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (((n + 2) ^ 2 + 1) * n)

end

end A003777.P4085117201134809801

namespace A003777

/-- `xor(1, ((n+2)²+1)*n)` -/
def P4085117201134809801.Spec : Prop :=
  ∀ n, (P4085117201134809801.a n : ℤ) = A003777 (n + 1)

end A003777

/-! ## A003777.P1446161931345316831

`∑[∑[a(n-1)+6]]-1` with `a(0)=2`
-/

namespace A003777.P1446161931345316831
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A003777.P1446161931345316831

namespace A003777

/-- `∑[∑[a(n-1)+6]]-1` -/
def P1446161931345316831.Spec : Prop :=
  ∀ n, P1446161931345316831.a n = A003777 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1446161931345316831.correct : P1446161931345316831.Spec := by
  sequence_tactic Tactics.keepers_merged [A003777] [A003777.P1446161931345316831.f2, A003777.P1446161931345316831.f1, A003777.P1446161931345316831.a, A003777.P10121058096625278706.a] []

end A003777

/-! ## A003777.P1644934110647879153

`floor((n+2)/sinh((1/(n+1))²))`
-/

namespace A003777.P1644934110647879153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℝ) / Real.sinh ((1 / (n + 1 : ℚ)) ^ 2 : ℝ)⌋

end

end A003777.P1644934110647879153

namespace A003777

/-- `floor((n+2)/sinh((1/(n+1))²))` -/
def P1644934110647879153.Spec : Prop :=
  ∀ n, P1644934110647879153.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P12162075388213235294

`Δ[∑[2*n*C(n+1, 2)]-n]`
-/

namespace A003777.P12162075388213235294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * Nat.choose (n + 1) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003777.P12162075388213235294

namespace A003777

/-- `Δ[∑[2*n*C(n+1, 2)]-n]` -/
def P12162075388213235294.Spec : Prop :=
  ∀ n, P12162075388213235294.a n = A003777 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12162075388213235294.correct : P12162075388213235294.Spec := by
  sequence_tactic Tactics.offset_window_closers [A003777] [A003777.P12162075388213235294.f2, A003777.P12162075388213235294.f1, A003777.P12162075388213235294.a, A003777.P10121058096625278706.a] []

end A003777

/-! ## A003777.P9240781178785059955

`abs(record[n*n*(n-2)+1]+n)`
-/

namespace A003777.P9240781178785059955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 2)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)|

end

end A003777.P9240781178785059955

namespace A003777

/-- `abs(record[n*n*(n-2)+1]+n)` -/
def P9240781178785059955.Spec : Prop :=
  ∀ n, P9240781178785059955.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P8202026658042300834

`-or(1, -((n+2)*∑[2*n+1]))`
-/

namespace A003777.P8202026658042300834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(((n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ))

end

end A003777.P8202026658042300834

namespace A003777

/-- `-or(1, -((n+2)*∑[2*n+1]))` -/
def P8202026658042300834.Spec : Prop :=
  ∀ n, P8202026658042300834.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P2668045152829073206

`-xor(1, -((n+2)*∑[2*n+1]))`
-/

namespace A003777.P2668045152829073206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 1 (-(((n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ))

end

end A003777.P2668045152829073206

namespace A003777

/-- `-xor(1, -((n+2)*∑[2*n+1]))` -/
def P2668045152829073206.Spec : Prop :=
  ∀ n, P2668045152829073206.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P16430187663709900659

`a(n-1)+(n+1)*(3*n+2)` with `a(0)=1`
-/

namespace A003777.P16430187663709900659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1) * (3 * n + 2)

end

end A003777.P16430187663709900659

namespace A003777

/-- `a(n-1)+(n+1)*(3*n+2)` -/
def P16430187663709900659.Spec : Prop :=
  ∀ n, (P16430187663709900659.a n : ℤ) = A003777 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P16430187663709900659.correct : P16430187663709900659.Spec := by
  intro n
  induction n with
  | zero => simp [A003777, A003777.P16430187663709900659.a, A003777.P10121058096625278706.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A003777, Nat.add_sub_cancel, A003777.P16430187663709900659.a, A003777.P10121058096625278706.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A003777

/-! ## A003777.P8841911961853140996

`(n+3)*(lcm(n, n+1)+(2*n+1)/(n+3))`
-/

namespace A003777.P8841911961853140996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) * ((Nat.lcm n (n + 1) : ℚ) + (2 * n + 1 : ℚ) / (n + 3 : ℚ))

end

end A003777.P8841911961853140996

namespace A003777

/-- `(n+3)*(lcm(n, n+1)+(2*n+1)/(n+3))` -/
def P8841911961853140996.Spec : Prop :=
  ∀ n, P8841911961853140996.a n = (A003777 (n + 1) : ℚ)

end A003777

/-! ## A003777.P8223803264517124212

`∑[(n+1)*((n+1)%(2*n+1)+2*n+1)]`
-/

namespace A003777.P8223803264517124212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * ((n + 1) % (2 * n + 1) + (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A003777.P8223803264517124212

namespace A003777

/-- `∑[(n+1)*((n+1)%(2*n+1)+2*n+1)]` -/
def P8223803264517124212.Spec : Prop :=
  ∀ n, (P8223803264517124212.a n : ℤ) = A003777 (n + 1)

end A003777

/-! ## A003777.P8157695229235816352

`(A048395(n+1)-(n+3))/2`
-/

namespace A003777.P8157695229235816352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048395 (n + 1) - (n + 3 : ℤ) : ℚ) / 2

end

end A003777.P8157695229235816352

namespace A003777

/-- `(A048395(n+1)-(n+3))/2` -/
def P8157695229235816352.Spec : Prop :=
  ∀ n, P8157695229235816352.a n = (A003777 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8157695229235816352.correct : P8157695229235816352.Spec := by
  intro n
  simp only [A003777, Nat.add_sub_cancel, A003777.P8157695229235816352.a, A003777.P10121058096625278706.a, A048395, A048395.P3571630861933578872.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A003777

/-! ## A003777.P385758033343274447

`∑[A103517(n)+A028896(n)]`
-/

namespace A003777.P385758033343274447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n + A028896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A003777.P385758033343274447

namespace A003777

/-- `∑[A103517(n)+A028896(n)]` -/
def P385758033343274447.Spec : Prop :=
  ∀ n, P385758033343274447.a n = A003777 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P385758033343274447.correct : P385758033343274447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A003777] [A003777.P385758033343274447.f1, A003777.P385758033343274447.a, A003777.P10121058096625278706.a] [A028896, A028896.P3776891904721443318.a, A103517, A103517.P5904106709824261984.a]

end A003777

/-! ## A003777.P325659113495555460

`A269641(n+1)%A250352(n+1)`
-/

namespace A003777.P325659113495555460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269641 (n + 1)) (A250352 (n + 1))

end

end A003777.P325659113495555460

namespace A003777

/-- `A269641(n+1)%A250352(n+1)` -/
def P325659113495555460.Spec : Prop :=
  ∀ n, P325659113495555460.a n = A003777 (n + 1)

end A003777

/-! ## A003777.P12226713062393784657

`(A002736(n+1)-A000108(n+1))/A000108(n+1)`
-/

namespace A003777.P12226713062393784657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002736 (n + 1) - A000108 (n + 1) : ℚ) / (A000108 (n + 1) : ℚ)

end

end A003777.P12226713062393784657

namespace A003777

/-- `(A002736(n+1)-A000108(n+1))/A000108(n+1)` -/
def P12226713062393784657.Spec : Prop :=
  ∀ n, P12226713062393784657.a n = (A003777 (n + 1) : ℚ)

end A003777

/-! ## A003777.P16819656000493354134

`A186147((n+1)²)`
-/

namespace A003777.P16819656000493354134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186147 ((n + 1) ^ 2)

end

end A003777.P16819656000493354134

namespace A003777

/-- `A186147((n+1)²)` -/
def P16819656000493354134.Spec : Prop :=
  ∀ n, P16819656000493354134.a n = A003777 (n + 1)

end A003777

/-!
# A003778: Number of Hamiltonian paths in P_5 X P_n.

The programs for A003778, there is no canonical definition to state claims against.
-/

/-! ## A003778.P3546296189237115992

`A332307(A374005(n+1))`
-/

namespace A003778.P3546296189237115992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332307 (A374005 (n + 1)).toNat

end

end A003778.P3546296189237115992

/-!
# A003779: Number of spanning trees in P_5 x P_n.

The programs for A003779, the canonical program `A003779.P7331302319062901169` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003779 has offset 1).

The definition of A003779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A003779.P7331302319062901169

`A143699(n+1)*A241606(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A003779

/-- `A143699(n+1)*A241606(n+1)` -/
def P7331302319062901169.Spec : Prop :=
  ∀ n, P7331302319062901169.a n = A003779 (n + 1)

theorem P7331302319062901169.correct : P7331302319062901169.Spec := by
  intro n
  simp only [A003779, Nat.add_sub_cancel]

end A003779

/-! ## A003779.P5542016045667240915

`A189005(Δ[n²])`
-/

namespace A003779.P5542016045667240915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189005 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A003779.P5542016045667240915

namespace A003779

/-- `A189005(Δ[n²])` -/
def P5542016045667240915.Spec : Prop :=
  ∀ n, P5542016045667240915.a n = A003779 (n + 1)

end A003779

/-! ## A003779.P8875085354342599906

`record[and(xor(1, n)-n, A189005(n))]`
-/

namespace A003779.P8875085354342599906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((Nat.xor 1 n : ℤ) - (n : ℤ)) (A189005 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003779.P8875085354342599906

namespace A003779

/-- `record[and(xor(1, n)-n, A189005(n))]` -/
def P8875085354342599906.Spec : Prop :=
  ∀ n, P8875085354342599906.a n = A003779 (n + 1)

end A003779

/-! ## A003779.P12174204703700994107

`record[A189005(A014681(n)+1)]`
-/

namespace A003779.P12174204703700994107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189005 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003779.P12174204703700994107

namespace A003779

/-- `record[A189005(A014681(n)+1)]` -/
def P12174204703700994107.Spec : Prop :=
  ∀ n, P12174204703700994107.a n = A003779 (n + 1)

end A003779

/-! ## A003779.P9708417911347102134

`record[A189005(gcd(n, A000217(n)))]`
-/

namespace A003779.P9708417911347102134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189005 (Int.gcd (n : ℤ) (A000217 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A003779.P9708417911347102134

namespace A003779

/-- `record[A189005(gcd(n, A000217(n)))]` -/
def P9708417911347102134.Spec : Prop :=
  ∀ n, P9708417911347102134.a n = A003779 (n + 1)

end A003779

/-!
# A003781: Expansion of theta series of {E_7}* lattice in powers of q^(1/2).

The programs for A003781, there is no canonical definition to state claims against.
-/

/-! ## A003781.P14089871925113684594

`A023919(4*n)`
-/

namespace A003781.P14089871925113684594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (4 * n)

end

end A003781.P14089871925113684594

/-! ## A003781.P15321033599634386245

`A023919(A008574(n))+A000007(n)`
-/

namespace A003781.P15321033599634386245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat + A000007 n

end

end A003781.P15321033599634386245

/-! ## A003781.P11377319812807773065

`A023919(A008574(n))+A057428(n)+1`
-/

namespace A003781.P11377319812807773065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat + A057428 n + 1

end

end A003781.P11377319812807773065

/-! ## A003781.P17865424813960869478

`A023919(A008574(n))^(n/A028310(n))`
-/

namespace A003781.P17865424813960869478
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A023919 (A008574 n).toNat : ℝ) ^ ((n : ℚ) / (A028310 n : ℚ) : ℝ)

end

end A003781.P17865424813960869478

/-! ## A003781.P15042514407461192331

`A023919(A008574(n))^row(A019426(n)%3)`
-/

namespace A003781.P15042514407461192331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat ^ SequenceMachineLib.triRow (Int.tmod (A019426 n) 3).toNat

end

end A003781.P15042514407461192331

/-! ## A003781.P17348575802351338882

`A023919(A008574(n))+A014025(A019426(n))`
-/

namespace A003781.P17348575802351338882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat + A014025 (A019426 n).toNat

end

end A003781.P17348575802351338882

/-! ## A003781.P8092728589943688525

`A023919(A008574(n))+A000035(A046113(n))`
-/

namespace A003781.P8092728589943688525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat + A000035 (A046113 n).toNat

end

end A003781.P8092728589943688525

/-! ## A003781.P1726264283332876994

`A023919(A008574(n))+A000035(A062383(n))`
-/

namespace A003781.P1726264283332876994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023919 (A008574 n).toNat + A000035 (A062383 n).toNat

end

end A003781.P1726264283332876994

/-! ## A003781.P8606541804699414996

`A151878(A244041(n))+A023919(A008574(n))`
-/

namespace A003781.P8606541804699414996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151878 (A244041 n).toNat + A023919 (A008574 n).toNat

end

end A003781.P8606541804699414996

/-!
# A003782: Coefficients of Jacobi Eisenstein series of index 1 and weight 6.

The programs for A003782, there is no canonical definition to state claims against.
-/

/-! ## A003782.P10764240165526090321

`A073202(n+2)-A033879(A380842(n))+1`
-/

namespace A003782.P10764240165526090321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073202 (n + 2) - A033879 (A380842 n).toNat + 1

end

end A003782.P10764240165526090321

/-!
# A003783: Coefficients of Jacobi Eisenstein series of index 1 and weight 8.

The programs for A003783, there is no canonical definition to state claims against.
-/

/-! ## A003783.P12832632618712233650

`A111709(A015441(n)^3)`
-/

namespace A003783.P12832632618712233650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111709 (A015441 n ^ 3).toNat

end

end A003783.P12832632618712233650

/-!
# A003784: Coefficients of Jacobi cusp form of index 1 and weight 10.

The programs for A003784, there is no canonical definition to state claims against.
-/

/-! ## A003784.P6704147366423217025

`A070432(A057495(3*(n+1)))*A244128(n+1)`
-/

namespace A003784.P6704147366423217025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070432 (A057495 (3 * (n + 1))).toNat * A244128 (n + 1)

end

end A003784.P6704147366423217025

/-!
# A003787: Order of universal Chevalley group A_n (3).

The programs for A003787, there is no canonical definition to state claims against.
-/

/-! ## A003787.P11632403785032144811

`3^n*(3^(n+1)-1)*a(n-1)` with `a(0)=1`
-/

namespace A003787.P11632403785032144811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ n : ℤ) * (((3 ^ (n + 1) : ℤ) - 1) * a (n - 1))

end

end A003787.P11632403785032144811

/-! ## A003787.P11400025364644862786

`A053290(n+1)/2`
-/

namespace A003787.P11400025364644862786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053290 (n + 1) : ℚ) / 2

end

end A003787.P11400025364644862786

/-! ## A003787.P4362134765955393888

`2^n*∏[A016142(n)]`
-/

namespace A003787.P4362134765955393888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016142 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A003787.P4362134765955393888

/-! ## A003787.P9564795213572765200

`Δ[ceil(∑[A053290(n)]/2)]`
-/

namespace A003787.P9564795213572765200
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053290 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003787.P9564795213572765200

/-! ## A003787.P3497390316165015072

`A000034(n)*A003793(n)`
-/

namespace A003787.P3497390316165015072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A003793 n

end

end A003787.P3497390316165015072

/-!
# A003788: Order of universal Chevalley group A_n (4).

The programs for A003788, there is no canonical definition to state claims against.
-/

/-! ## A003788.P5741324620795926585

`A053291(1+n)/3`
-/

namespace A003788.P5741324620795926585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053291 (1 + n) : ℚ) / 3

end

end A003788.P5741324620795926585

/-! ## A003788.P2327949385686531522

`∏[A115490(n+1)]/3`
-/

namespace A003788.P2327949385686531522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115490 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A003788.P2327949385686531522

/-! ## A003788.P17461512973650918921

`∏[4^n*A277929(Δ[n²])]`
-/

namespace A003788.P17461512973650918921
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A277929 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A003788.P17461512973650918921

/-! ## A003788.P15120339564399132683

`3*a(n-1)*A166984(n)` with `a(0)=1`
-/

namespace A003788.P15120339564399132683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) * A166984 n

end

end A003788.P15120339564399132683

/-! ## A003788.P11389521807936827802

`(A187560(2*n)+1)*a(n-1)` with `a(0)=1`
-/

namespace A003788.P11389521807936827802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A187560 (2 * n) + 1) * a (n - 1)

end

end A003788.P11389521807936827802

/-!
# A003789: Order of universal Chevalley group A_n (5).

The programs for A003789, there is no canonical definition to state claims against.
-/

/-! ## A003789.P16463528561737561078

`A053292(n+1)/4`
-/

namespace A003789.P16463528561737561078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053292 (n + 1) : ℚ) / 4

end

end A003789.P16463528561737561078

/-! ## A003789.P9335323644906578206

`Δ[∑[A053292(n)]/4]`
-/

namespace A003789.P9335323644906578206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053292 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A003789.P9335323644906578206

/-!
# A003790: Order of universal Chevalley group A_n (7).

The programs for A003790, there is no canonical definition to state claims against.
-/

/-! ## A003790.P13961645732544906445

`A053293(n+1)/6`
-/

namespace A003790.P13961645732544906445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053293 (n + 1) : ℚ) / 6

end

end A003790.P13961645732544906445

/-!
# A003791: Order of universal Chevalley group A_n (8).

The programs for A003791, there is no canonical definition to state claims against.
-/

/-! ## A003791.P5182470742793449926

`A052496(n+1)/7`
-/

namespace A003791.P5182470742793449926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052496 (n + 1) : ℚ) / 7

end

end A003791.P5182470742793449926

/-! ## A003791.P3000348614978952192

`∏[A171472(3*n+3)]/A171472(3*n+3)`
-/

namespace A003791.P3000348614978952192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171472 (3 * n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A171472 (3 * n + 3) : ℚ)

end

end A003791.P3000348614978952192

/-!
# A003792: Order of universal Chevalley group A_n (9).

The programs for A003792, there is no canonical definition to state claims against.
-/

/-! ## A003792.P14182244777177693103

`A052497(n+1)/8`
-/

namespace A003792.P14182244777177693103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052497 (n + 1) : ℚ) / 8

end

end A003792.P14182244777177693103

/-!
# A003793: Order of (usually) simple Chevalley group A_n (3).

The programs for A003793, there is no canonical definition to state claims against.
-/

/-! ## A003793.P7722962078794579947

`A003787(n)/(n%2+1)`
-/

namespace A003793.P7722962078794579947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003787 n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)

end

end A003793.P7722962078794579947

/-! ## A003793.P18126137479776728843

`A003787(n)/A000034(n)`
-/

namespace A003793.P18126137479776728843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003787 n : ℚ) / (A000034 n : ℚ)

end

end A003793.P18126137479776728843

/-! ## A003793.P10070134889569814864

`A003787(n)/A006519(n²+1)`
-/

namespace A003793.P10070134889569814864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003787 n : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A003793.P10070134889569814864

/-! ## A003793.P9840076826808447740

`A003787(n)/Δ[A292640(n+1)]`
-/

namespace A003793.P9840076826808447740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292640 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003787 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A003793.P9840076826808447740

/-! ## A003793.P16011198599110600521

`floor(A053290(n+1)/2)/A000034(n)`
-/

namespace A003793.P16011198599110600521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A053290 (n + 1) : ℚ) / 2⌋ : ℚ) / (A000034 n : ℚ)

end

end A003793.P16011198599110600521

/-!
# A003794: Order of simple Chevalley group A_n (4).

The programs for A003794, there is no canonical definition to state claims against.
-/

/-! ## A003794.P16314781518907026596

`A003788(n)/A103279(A106228(n))`
-/

namespace A003794.P16314781518907026596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003788 n : ℚ) / (A103279 (A106228 n).toNat : ℚ)

end

end A003794.P16314781518907026596

/-!
# A003796: Numbers with no 3 adjacent 0's in binary expansion.

The programs for A003796, the canonical program `A003796.P430726989961333611` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A003796 has offset 1).

The definition of A003796 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A003796.P430726989961333611

`eq[0, A056974(2*n+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A003796

/-- `eq[0, A056974(2*n+1)]` -/
def P430726989961333611.Spec : Prop :=
  ∀ n, (P430726989961333611.a n : ℤ) = A003796 (n + 1)

theorem P430726989961333611.correct : P430726989961333611.Spec := by
  intro n
  simp only [A003796, Nat.add_sub_cancel]

end A003796

/-! ## A003796.P13798922708599228222

`eq[1, A056974(n+n+1)+1]`
-/

namespace A003796.P13798922708599228222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056974 (n + (n + 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P13798922708599228222

namespace A003796

/-- `eq[1, A056974(n+n+1)+1]` -/
def P13798922708599228222.Spec : Prop :=
  ∀ n, (P13798922708599228222.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P10292560016002019130

`comp[A004779(n)]`
-/

namespace A003796.P10292560016002019130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004779 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A003796.P10292560016002019130

namespace A003796

/-- `comp[A004779(n)]` -/
def P10292560016002019130.Spec : Prop :=
  ∀ n, (P10292560016002019130.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P4896985127316485906

`comp[lt[0, A056974(n+1)]+1]`
-/

namespace A003796.P4896985127316485906
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056974 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A003796.P4896985127316485906

namespace A003796

/-- `comp[lt[0, A056974(n+1)]+1]` -/
def P4896985127316485906.Spec : Prop :=
  ∀ n, (P4896985127316485906.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P5280884049738852439

`lt[A087117(n), 3]`
-/

namespace A003796.P5280884049738852439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A003796.P5280884049738852439

namespace A003796

/-- `lt[A087117(n), 3]` -/
def P5280884049738852439.Spec : Prop :=
  ∀ n, (P5280884049738852439.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P14865028226508863409

`eq[1, A025424(A087117(n)+1)]`
-/

namespace A003796.P14865028226508863409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025424 (A087117 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P14865028226508863409

namespace A003796

/-- `eq[1, A025424(A087117(n)+1)]` -/
def P14865028226508863409.Spec : Prop :=
  ∀ n, (P14865028226508863409.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P435446204293727451

`eq[2, A165020(A087117(n)+2)]`
-/

namespace A003796.P435446204293727451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165020 (A087117 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P435446204293727451

namespace A003796

/-- `eq[2, A165020(A087117(n)+2)]` -/
def P435446204293727451.Spec : Prop :=
  ∀ n, (P435446204293727451.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P777716416898953219

`eq[1, A000041(A000041(A087117(n))-1)]`
-/

namespace A003796.P777716416898953219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A000041 (A087117 n).toNat - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P777716416898953219

namespace A003796

/-- `eq[1, A000041(A000041(A087117(n))-1)]` -/
def P777716416898953219.Spec : Prop :=
  ∀ n, (P777716416898953219.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P6079583254783065802

`eq[A087117(n), A330167(A087117(n)+2)]`
-/

namespace A003796.P6079583254783065802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330167 (A087117 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P6079583254783065802

namespace A003796

/-- `eq[A087117(n), A330167(A087117(n)+2)]` -/
def P6079583254783065802.Spec : Prop :=
  ∀ n, (P6079583254783065802.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P3530063856721441959

`eq[A000194(2*A087117(n)), A087117(n)]`
-/

namespace A003796.P3530063856721441959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (2 * A087117 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P3530063856721441959

namespace A003796

/-- `eq[A000194(2*A087117(n)), A087117(n)]` -/
def P3530063856721441959.Spec : Prop :=
  ∀ n, (P3530063856721441959.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P13267795640241800229

`eq[1, A006530(A332810(A087117(n)+1)+1)]`
-/

namespace A003796.P13267795640241800229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A332810 (A087117 n + 1).toNat + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P13267795640241800229

namespace A003796

/-- `eq[1, A006530(A332810(A087117(n)+1)+1)]` -/
def P13267795640241800229.Spec : Prop :=
  ∀ n, (P13267795640241800229.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P7315452700532651382

`eq[A002375(2*A087117(n)+1), A087117(n)]`
-/

namespace A003796.P7315452700532651382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (2 * A087117 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P7315452700532651382

namespace A003796

/-- `eq[A002375(2*A087117(n)+1), A087117(n)]` -/
def P7315452700532651382.Spec : Prop :=
  ∀ n, (P7315452700532651382.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P1948615143360559982

`fo[A356964(n)]`
-/

namespace A003796.P1948615143360559982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356964 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A003796.P1948615143360559982

namespace A003796

/-- `fo[A356964(n)]` -/
def P1948615143360559982.Spec : Prop :=
  ∀ n, (P1948615143360559982.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P880045770252053449

`eq[A003817(n), A269170(A269170(n))]`
-/

namespace A003796.P880045770252053449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003817 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269170 (A269170 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P880045770252053449

namespace A003796

/-- `eq[A003817(n), A269170(A269170(n))]` -/
def P880045770252053449.Spec : Prop :=
  ∀ n, (P880045770252053449.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P18256631486133411594

`eq[A090077(n), A380183(A090077(n))]`
-/

namespace A003796.P18256631486133411594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090077 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380183 (A090077 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P18256631486133411594

namespace A003796

/-- `eq[A090077(n), A380183(A090077(n))]` -/
def P18256631486133411594.Spec : Prop :=
  ∀ n, (P18256631486133411594.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P13321764941397529915

`eq[1, A000009(A087117(2*n+1))]`
-/

namespace A003796.P13321764941397529915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (A087117 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P13321764941397529915

namespace A003796

/-- `eq[1, A000009(A087117(2*n+1))]` -/
def P13321764941397529915.Spec : Prop :=
  ∀ n, (P13321764941397529915.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P11651182709888266670

`lt[n, 2*A327190(2*n+1)]`
-/

namespace A003796.P11651182709888266670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A327190 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A003796.P11651182709888266670

namespace A003796

/-- `lt[n, 2*A327190(2*n+1)]` -/
def P11651182709888266670.Spec : Prop :=
  ∀ n, (P11651182709888266670.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P1532924235505753026

`lt[n, A327176(A327190(2*n+1))]`
-/

namespace A003796.P1532924235505753026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327176 (A327190 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A003796.P1532924235505753026

namespace A003796

/-- `lt[n, A327176(A327190(2*n+1))]` -/
def P1532924235505753026.Spec : Prop :=
  ∀ n, (P1532924235505753026.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P17365443045469596973

`eq[2, A087117(4*(2*n+1))]`
-/

namespace A003796.P17365443045469596973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (4 * (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A003796.P17365443045469596973

namespace A003796

/-- `eq[2, A087117(4*(2*n+1))]` -/
def P17365443045469596973.Spec : Prop :=
  ∀ n, (P17365443045469596973.a n : ℤ) = A003796 (n + 1)

end A003796

/-! ## A003796.P10218774607675362300

`eq[A087117(n), A330167(A087117(n)²)]`
-/

namespace A003796.P10218774607675362300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330167 (A087117 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A003796.P10218774607675362300

namespace A003796

/-- `eq[A087117(n), A330167(A087117(n)²)]` -/
def P10218774607675362300.Spec : Prop :=
  ∀ n, (P10218774607675362300.a n : ℤ) = A003796 (n + 1)

end A003796

