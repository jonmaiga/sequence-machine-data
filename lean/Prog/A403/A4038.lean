import SequenceMachineLib.Basic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C008
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C033
import Seq.B001.C000
import Seq.B001.C003
import Seq.B002.C001
import Seq.B007.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024

/-!
# A403820: a(n) is the number of loopless digraphs on [n] such that i.) if there is an edge from x to y then the minimum element of the strongly connected component (SCC) containing x is less than or equal to the minimum element of the SCC containing y. and ii.) either x is the minimum vertex in the SCC that contains it or x-1 is in the same SCC as x.

The programs for A403820, there is no canonical definition to state claims against.
-/

/-! ## A403820.P7711093119989435871

`A032501(A072266(n))`
-/

namespace A403820.P7711093119989435871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032501 (A072266 n).toNat

end

end A403820.P7711093119989435871

/-!
# A403841: Array read by ascending antidiagonals: A(n,k) = numerator( sigma_{-k}(n) ) with k >= 0.

The programs for A403841, there is no canonical definition to state claims against.
-/

/-! ## A403841.P12252348246466538576

`A322263(A038722(n+1))`
-/

namespace A403841.P12252348246466538576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322263 (A038722 (n + 1)).toNat

end

end A403841.P12252348246466538576

/-!
# A403842: Array read by ascending antidiagonals: A(n,k) = denominator( sigma_{-k}(n) ) with k >= 0.

The programs for A403842, there is no canonical definition to state claims against.
-/

/-! ## A403842.P1855054344922082038

`A322264(A038722(n+1))`
-/

namespace A403842.P1855054344922082038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322264 (A038722 (n + 1)).toNat

end

end A403842.P1855054344922082038

/-! ## A403842.P16199021458787120538

`A332883(A009999(n))`
-/

namespace A403842.P16199021458787120538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332883 (A009999 n).toNat

end

end A403842.P16199021458787120538

/-!
# A403844: Maximum number of edges in a 3-uniform hypergraph on n vertices containing no complete 3-uniform hypergraph on 5 vertices.

The programs for A403844, there is no canonical definition to state claims against.
-/

/-! ## A403844.P4839653818677077894

`A000196(A066185(2*n))-n`
-/

namespace A403844.P4839653818677077894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A066185 (2 * n)).toNat - (n : ℤ)

end

end A403844.P4839653818677077894

/-!
# A403862: a(n) = s(n) - rad(s(n)), where s = A001694 and rad = A007947.

The programs for A403862, there is no canonical definition to state claims against.
-/

/-! ## A403862.P16663220355161368529

`A001694(n+1)-A084371(n+1)`
-/

namespace A403862.P16663220355161368529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1) - A084371 (n + 1)

end

end A403862.P16663220355161368529

/-! ## A403862.P3461857191878117540

`A001694(n+1)-A007947(A306458(n+1))`
-/

namespace A403862.P3461857191878117540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1) - A007947 (A306458 (n + 1)).toNat

end

end A403862.P3461857191878117540

/-! ## A403862.P7429536649835740798

`A066503(A001694(n+1))`
-/

namespace A403862.P7429536649835740798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066503 (A001694 (n + 1)).toNat

end

end A403862.P7429536649835740798

/-! ## A403862.P2692032864056093538

`A001694(n+1)-A007947(A374291(n+1))`
-/

namespace A403862.P2692032864056093538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1) - A007947 (A374291 (n + 1)).toNat

end

end A403862.P2692032864056093538

/-!
# A403871: Number of labeled well-covered simple graphs on n vertices.

The programs for A403871, there is no canonical definition to state claims against.
-/

/-! ## A403871.P12091170853173132828

`A194513((n+1)^(n+1))+2`
-/

namespace A403871.P12091170853173132828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194513 ((n + 1) ^ (n + 1)) + 2

end

end A403871.P12091170853173132828

/-!
# A403872: Number of labeled connected well-covered simple graphs on n vertices.

The programs for A403872, there is no canonical definition to state claims against.
-/

/-! ## A403872.P11169306729333508962

`A120651(A006172(n))`
-/

namespace A403872.P11169306729333508962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120651 (A006172 n).toNat

end

end A403872.P11169306729333508962

/-!
# A403878: Expansion of G(x)*G(x^9), where G(x) = Product_{k>=0} 1/((1 - x^(5*k+1))*(1 - x^(5*k+4))) is the Rogers-Ramanujan function.

The programs for A403878, there is no canonical definition to state claims against.
-/

/-! ## A403878.P13708862473596073139

`A389975(A035555(n))`
-/

namespace A403878.P13708862473596073139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389975 (A035555 n).toNat

end

end A403878.P13708862473596073139

/-!
# A403879: Expansion of H(x)*H(x^9), where H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) is the Rogers-Ramanujan function.

The programs for A403879, there is no canonical definition to state claims against.
-/

/-! ## A403879.P16270367167013061489

`A112194(n+2)-A403878(n+2)`
-/

namespace A403879.P16270367167013061489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112194 (n + 2) - A403878 (n + 2)

end

end A403879.P16270367167013061489

/-!
# A403881: Expansion of H(x^2)*H(x^3), where H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) is the Rogers-Ramanujan function.

The programs for A403881, there is no canonical definition to state claims against.
-/

/-! ## A403881.P14103340485160170048

`A003105(n+1)-A403880(n+1)`
-/

namespace A403881.P14103340485160170048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003105 (n + 1) - A403880 (n + 1)

end

end A403881.P14103340485160170048

/-!
# A403883: Expansion of G(x)*H(x^6), where G(x) = Product_{k>=0} 1/((1 - x^(5*k+1))*(1 - x^(5*k+4))) and H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) are the Rogers-Ramanujan functions.

The programs for A403883, there is no canonical definition to state claims against.
-/

/-! ## A403883.P16798486072158104586

`A403882(n+1)-A109389(n+1)`
-/

namespace A403883.P16798486072158104586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403882 (n + 1) - A109389 (n + 1)

end

end A403883.P16798486072158104586

/-!
# A403884: Expansion of G(x^7)*H(x^2), where G(x) = Product_{k>=0} 1/((1 - x^(5*k+1))*(1 - x^(5*k+4))) and H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) are the Rogers-Ramanujan functions.

The programs for A403884, there is no canonical definition to state claims against.
-/

/-! ## A403884.P13440549268243743477

`A037822(A163714(n+2))`
-/

namespace A403884.P13440549268243743477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037822 (A163714 (n + 2)).toNat

end

end A403884.P13440549268243743477

/-!
# A403885: Expansion of G(x^2)*H(x^7), where G(x) = Product_{k>=0} 1/((1 - x^(5*k+1))*(1 - x^(5*k+4))) and H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) are the Rogers-Ramanujan functions.

The programs for A403885, there is no canonical definition to state claims against.
-/

/-! ## A403885.P4770907427958724743

`A403884(n+1)-A113297(n+1)`
-/

namespace A403885.P4770907427958724743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403884 (n + 1) - A113297 (n + 1)

end

end A403885.P4770907427958724743

/-! ## A403885.P7664911161511302340

`A178487(A079986(n))`
-/

namespace A403885.P7664911161511302340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (A079986 n).toNat

end

end A403885.P7664911161511302340

/-! ## A403885.P9664453748886785901

`A178489(A199573(n))`
-/

namespace A403885.P9664453748886785901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178489 (A199573 n).toNat

end

end A403885.P9664453748886785901

/-! ## A403885.P12122342620444440173

`A054868(A138540(n))`
-/

namespace A403885.P12122342620444440173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054868 (A138540 n).toNat

end

end A403885.P12122342620444440173

/-! ## A403885.P16845596923172984910

`A039999(A194455(n))`
-/

namespace A403885.P16845596923172984910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A194455 n).toNat

end

end A403885.P16845596923172984910

/-!
# A403886: Expansion of G(x)*G(x^14), where G(x) = Product_{k>=0} 1/((1 - x^(5*k+1))*(1 - x^(5*k+4))) is the Rogers-Ramanujan function.

The programs for A403886, there is no canonical definition to state claims against.
-/

/-! ## A403886.P15298316866846411125

`A156081(A008773(n))`
-/

namespace A403886.P15298316866846411125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156081 (A008773 n).toNat

end

end A403886.P15298316866846411125

/-!
# A403887: Expansion of H(x)*H(x^14), where H(x) = Product_{k>=0} 1/((1 - x^(5*k+2))*(1 - x^(5*k+3))) is the Rogers-Ramanujan function.

The programs for A403887, there is no canonical definition to state claims against.
-/

/-! ## A403887.P13552898515820004222

`A097793(n+3)-A403886(n+3)`
-/

namespace A403887.P13552898515820004222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097793 (n + 3) - A403886 (n + 3)

end

end A403887.P13552898515820004222

