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
import Seq.B000.C032
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A046600: First numerator and then denominator of each element of the 1/4-Pascal triangle (by row), excluding 1's and 4's.

The programs for A046600, there is no canonical definition to state claims against.
-/

/-! ## A046600.P10802399274437205621

`A046581(lt[1, A046581(1+n)]+1)`
-/

namespace A046600.P10802399274437205621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046581 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046600.P10802399274437205621

/-! ## A046600.P6817048406938219373

`A064553(p?[A008578(A046581(n+1))])`
-/

namespace A046600.P6817048406938219373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A046581 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A046600.P6817048406938219373

/-! ## A046600.P15961005032266115001

`filter[A046565(n+1), A165556(#)]`
-/

namespace A046600.P15961005032266115001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046565 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A165556 (f1 j).toNat = 1) n)

end

end A046600.P15961005032266115001

/-! ## A046600.P9287580118764712035

`filter[A046581(n+1), A023532(A160656(#))]`
-/

namespace A046600.P9287580118764712035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (A160656 (f1 j).toNat).toNat = 1) n)

end

end A046600.P9287580118764712035

/-!
# A046601: First numerator and then denominator of the 1/5-Pascal triangle (by row). To get a 1/5-Pascal triangle, replace "2" in the third row of the Pascal triangle with "1/5" and calculate all other rows as in the Pascal triangle.

The programs for A046601, there is no canonical definition to state claims against.
-/

/-! ## A046601.P2595627113785623448

`A046602(xor(1, n)+1)`
-/

namespace A046601.P2595627113785623448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (Nat.xor 1 n + 1)

end

end A046601.P2595627113785623448

/-!
# A046602: First denominator and then numerator of each element of the 1/5-Pascal triangle (by row).

The programs for A046602, there is no canonical definition to state claims against.
-/

/-! ## A046602.P15999707614846566592

`A046601(1+xor(1, n))`
-/

namespace A046602.P15999707614846566592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + Nat.xor 1 n)

end

end A046602.P15999707614846566592

/-!
# A046603: First numerator and then denominator of each element of the 1/5-Pascal triangle (by row), excluding 1's.

The programs for A046603, there is no canonical definition to state claims against.
-/

/-! ## A046603.P13210506729992805636

`A046601(lt[1, A046601(n+1)]+1)`
-/

namespace A046603.P13210506729992805636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046603.P13210506729992805636

/-! ## A046603.P10031727146766841101

`A238690(p?[A008578(A046601(n+1))])`
-/

namespace A046603.P10031727146766841101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A046601 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238690 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A046603.P10031727146766841101

/-! ## A046603.P15308461748593184802

`filter[A046601(n+1), A000035(A000040(#))]`
-/

namespace A046603.P15308461748593184802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (A000040 (f1 j).toNat).toNat = 1) n)

end

end A046603.P15308461748593184802

/-! ## A046603.P2928653258396589039

`filter[A046601(n+1), A276398(A339354(#))]`
-/

namespace A046603.P2928653258396589039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (A339354 (f1 j).toNat).toNat = 1) n)

end

end A046603.P2928653258396589039

/-! ## A046603.P3870610105315863542

`filter[A046601(n+1), A046601(A097759(#))]`
-/

namespace A046603.P3870610105315863542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A046601 (A097759 (f1 j).toNat).toNat = 1) n)

end

end A046603.P3870610105315863542

/-!
# A046604: First denominator and then numerator of the 1/5-Pascal triangle (by row), excluding 1's.

The programs for A046604, there is no canonical definition to state claims against.
-/

/-! ## A046604.P15981411840295964874

`A046602(lt[1, A046602(n+1)]+1)`
-/

namespace A046604.P15981411840295964874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046604.P15981411840295964874

/-! ## A046604.P3178069469796850886

`filter[A046602(1+n), A267683(A000040(#))]`
-/

namespace A046604.P3178069469796850886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (A000040 (f1 j).toNat).toNat = 1) n)

end

end A046604.P3178069469796850886

/-! ## A046604.P8246438919757348158

`filter[A046602(n+1), A276398(A339354(#))]`
-/

namespace A046604.P8246438919757348158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (A339354 (f1 j).toNat).toNat = 1) n)

end

end A046604.P8246438919757348158

/-! ## A046604.P7099375979024993540

`filter[A046602(n+1), A023532(A160656(#))]`
-/

namespace A046604.P7099375979024993540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (A160656 (f1 j).toNat).toNat = 1) n)

end

end A046604.P7099375979024993540

/-!
# A046605: First denominator and then numerator of the 1/5-Pascal triangle (by row), excluding 1's and 5's.

The programs for A046605, there is no canonical definition to state claims against.
-/

/-! ## A046605.P1326595399703977299

`A046606(lt[1, A046606(1+n)]+1)`
-/

namespace A046605.P1326595399703977299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046606 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046606 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046605.P1326595399703977299

/-! ## A046605.P2548333034515255919

`A046604(lt[5, A046604(n+1)]+1)`
-/

namespace A046605.P2548333034515255919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046604 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046604 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046605.P2548333034515255919

/-! ## A046605.P16950002512084005067

`A046620(lt[1, A046620(n+1)]+1)`
-/

namespace A046605.P16950002512084005067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046620 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046605.P16950002512084005067

/-! ## A046605.P9171481999431910263

`A046601(lt[3, A046535(n+1)])`
-/

namespace A046605.P9171481999431910263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046535 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A046605.P9171481999431910263

/-! ## A046605.P14319740714525288431

`filter[A046603(n+1), A023532(#)]`
-/

namespace A046605.P14319740714525288431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046605.P14319740714525288431

/-! ## A046605.P8237612693417549278

`filter[A046604(n+1), A023532(#)]`
-/

namespace A046605.P8237612693417549278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046604 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046605.P8237612693417549278

/-! ## A046605.P301203186223938405

`filter[A046603(n+1), A276398(#)]`
-/

namespace A046605.P301203186223938405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046605.P301203186223938405

/-! ## A046605.P3044245305220469866

`filter[A046604(n+1), A276398(#)]`
-/

namespace A046605.P3044245305220469866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046604 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046605.P3044245305220469866

/-!
# A046606: Numerators of the 1/5-Pascal triangle (by row).

The programs for A046606, there is no canonical definition to state claims against.
-/

/-! ## A046606.P6381698479454134320

`A046601(Δ[n²])`
-/

namespace A046606.P6381698479454134320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A046606.P6381698479454134320

/-! ## A046606.P12956620923055279688

`A046602(2*(1+n))`
-/

namespace A046606.P12956620923055279688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (2 * (1 + n))

end

end A046606.P12956620923055279688

/-!
# A046607: Denominators of the 1/5-Pascal triangle (by row).

The programs for A046607, there is no canonical definition to state claims against.
-/

/-! ## A046607.P18170231009990678874

`A046602(Δ[n²])`
-/

namespace A046607.P18170231009990678874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A046607.P18170231009990678874

/-! ## A046607.P10729538190834112668

`A046601(2*(1+n))`
-/

namespace A046607.P10729538190834112668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (2 * (1 + n))

end

end A046607.P10729538190834112668

/-! ## A046607.P796352044383869505

`A171372(A280810(n+1))`
-/

namespace A046607.P796352044383869505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171372 (A280810 (n + 1)).toNat

end

end A046607.P796352044383869505

/-! ## A046607.P4156068029549557171

`A072970(A168288(n))`
-/

namespace A046607.P4156068029549557171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072970 (A168288 n).toNat

end

end A046607.P4156068029549557171

/-! ## A046607.P3605670269640087642

`A269268(A154653(n))`
-/

namespace A046607.P3605670269640087642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269268 (A154653 n).toNat

end

end A046607.P3605670269640087642

/-!
# A046609: Odd numbers in the numerators of the 1/5-Pascal triangle (by row).

The programs for A046609, there is no canonical definition to state claims against.
-/

/-! ## A046609.P6958735574025722529

`filter[A046606(1+n), A374134(#)]`
-/

namespace A046609.P6958735574025722529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046606 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046609.P6958735574025722529

/-! ## A046609.P16289356228201841458

`filter[A046601(1+2*n), A374134(#)]`
-/

namespace A046609.P16289356228201841458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + 2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046609.P16289356228201841458

/-! ## A046609.P7034324028122696032

`filter[A046602(2*(1+n)), A374134(#)]`
-/

namespace A046609.P7034324028122696032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046609.P7034324028122696032

/-! ## A046609.P15842359731233767555

`filter[A046606(n+1), A000035(#)]`
-/

namespace A046609.P15842359731233767555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046606 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046609.P15842359731233767555

/-! ## A046609.P11008591277812035589

`filter[A046601(2*n+1), A000035(#)]`
-/

namespace A046609.P11008591277812035589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046609.P11008591277812035589

/-! ## A046609.P9327885488202526578

`filter[A046602(2*(n+1)), A000035(#)]`
-/

namespace A046609.P9327885488202526578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046609.P9327885488202526578

/-!
# A046610: First numerator and then denominator of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046610, there is no canonical definition to state claims against.
-/

/-! ## A046610.P2991927346018426688

`A046611(xor(1, n)+1)`
-/

namespace A046610.P2991927346018426688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046611 (Nat.xor 1 n + 1)

end

end A046610.P2991927346018426688

/-! ## A046610.P2647194533521537511

`A046601(A081346(n))`
-/

namespace A046610.P2647194533521537511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (A081346 n).toNat

end

end A046610.P2647194533521537511

/-! ## A046610.P15163673891419196622

`A046602(A059841(n)+A109613(n)²)`
-/

namespace A046610.P15163673891419196622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (A059841 n + A109613 n ^ 2).toNat

end

end A046610.P15163673891419196622

/-!
# A046611: First denominator and then numerator of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046611, there is no canonical definition to state claims against.
-/

/-! ## A046611.P11006022716456258400

`A046610(xor(1, n)+1)`
-/

namespace A046611.P11006022716456258400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046610 (Nat.xor 1 n + 1)

end

end A046611.P11006022716456258400

/-! ## A046611.P8961074178849886000

`A046602(A081346(n))`
-/

namespace A046611.P8961074178849886000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (A081346 n).toNat

end

end A046611.P8961074178849886000

/-!
# A046612: Distinct numbers in writing first numerator and then denominator of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046612, there is no canonical definition to state claims against.
-/

/-! ## A046612.P5396634329552267894

`A046610(xor(2*n, char[1])+1)`
-/

namespace A046612.P5396634329552267894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046610 (Nat.xor (2 * n) (if ∃ j, f1 j = n then 1 else 0) + 1)

end

end A046612.P5396634329552267894

/-! ## A046612.P3110425421628818760

`A046611(A316571(n+2))`
-/

namespace A046612.P3110425421628818760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046611 (A316571 (n + 2)).toNat

end

end A046612.P3110425421628818760

/-! ## A046612.P1094256339557339548

`max(A046610(2*n+1), A046610(2*(n+1)))`
-/

namespace A046612.P1094256339557339548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A046610 (2 * n + 1)) (A046610 (2 * (n + 1)))

end

end A046612.P1094256339557339548

/-! ## A046612.P7558139553665542528

`max(A046611(2*n+1), A046611(2*(n+1)))`
-/

namespace A046612.P7558139553665542528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A046611 (2 * n + 1)) (A046611 (2 * (n + 1)))

end

end A046612.P7558139553665542528

/-!
# A046613: First numerator and then denominator of the elements to the right of the central elements of the 1/5-Pascal triangle.

The programs for A046613, there is no canonical definition to state claims against.
-/

/-! ## A046613.P18045998201484611197

`A046614(xor(1, n)+1)`
-/

namespace A046613.P18045998201484611197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (Nat.xor 1 n + 1)

end

end A046613.P18045998201484611197

/-!
# A046614: First denominator and then numerator of the elements to the right of the central elements of the 1/5-Pascal triangle.

The programs for A046614, there is no canonical definition to state claims against.
-/

/-! ## A046614.P5575349711863976241

`A046613(xor(1, n)+1)`
-/

namespace A046614.P5575349711863976241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (Nat.xor 1 n + 1)

end

end A046614.P5575349711863976241

/-!
# A046615: First numerator and then denominator of the elements to the right of the central elements of the 1/5-Pascal triangle (by row), excluding 1's.

The programs for A046615, there is no canonical definition to state claims against.
-/

/-! ## A046615.P15406517763679218532

`A046613(lt[1, A046613(1+n)]+1)`
-/

namespace A046615.P15406517763679218532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A046615.P15406517763679218532

/-! ## A046615.P8607033879760318258

`A046604(lt[A324587(2*n+3), A153518(2*(n+1))])`
-/

namespace A046615.P8607033879760318258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324587 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153518 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046604 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A046615.P8607033879760318258

/-!
# A046616: First numerator and then denominator of the elements to the right of the central elements of the 1/5-Pascal triangle (by row), excluding 1's and 5's.

The programs for A046616, there is no canonical definition to state claims against.
-/

/-! ## A046616.P6695076537635688632

`A046618(comp[∑[ceil(n/2)]])`
-/

namespace A046616.P6695076537635688632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046618 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A046616.P6695076537635688632

/-! ## A046616.P14521161277648824110

`A046613(lt[4, A046576(1+n)])`
-/

namespace A046616.P14521161277648824110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046576 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A046616.P14521161277648824110

/-! ## A046616.P588220866083510020

`A046605(eq[0, A144299(n)])`
-/

namespace A046616.P588220866083510020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046605 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A046616.P588220866083510020

/-! ## A046616.P10408891212666365182

`filter[A046615(n+1), A023532(#)]`
-/

namespace A046616.P10408891212666365182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046616.P10408891212666365182

/-! ## A046616.P18123962844305704816

`filter[A046615(n+1), A276398(#)]`
-/

namespace A046616.P18123962844305704816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046616.P18123962844305704816

/-!
# A046617: First numerator and then denominator of the elements to the right of the central elements of the 1/5-Pascal triangle (by row), excluding 5's.

The programs for A046617, there is no canonical definition to state claims against.
-/

/-! ## A046617.P9332388022824811498

`filter[A046613(1+n), A023532(#)]`
-/

namespace A046617.P9332388022824811498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046617.P9332388022824811498

/-! ## A046617.P13704866065591487462

`filter[A046613(1+n), A276398(#)]`
-/

namespace A046617.P13704866065591487462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046617.P13704866065591487462

/-! ## A046617.P14704890633549541921

`filter[A046614(1+xor(n, 1)), A276398(#)]`
-/

namespace A046617.P14704890633549541921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (1 + Nat.xor n 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046617.P14704890633549541921

/-! ## A046617.P1827777523001179194

`filter[A046614(31+xor(1, n-30)), A023532(#)]`
-/

namespace A046617.P1827777523001179194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (31 + Int.xor 1 ((n : ℤ) - 30)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046617.P1827777523001179194

/-! ## A046617.P13124056330701015311

`A046621(∑[A115568(A005491(n))])`
-/

namespace A046617.P13124056330701015311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115568 (A005491 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046621 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A046617.P13124056330701015311

/-!
# A046618: Numerators of the elements to the right of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046618, there is no canonical definition to state claims against.
-/

/-! ## A046618.P4550531451614302950

`A046613(Δ[n²])`
-/

namespace A046618.P4550531451614302950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A046618.P4550531451614302950

/-! ## A046618.P7305651266559875741

`A046614(2*(n+1))`
-/

namespace A046618.P7305651266559875741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (2 * (n + 1))

end

end A046618.P7305651266559875741

/-! ## A046618.P1348113809380474012

`A046606(A274428(n+1))`
-/

namespace A046618.P1348113809380474012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046606 (A274428 (n + 1)).toNat

end

end A046618.P1348113809380474012

/-!
# A046619: First numerator and then denominator of each element of the 1/5-Pascal triangle (by row), excluding 5's.

The programs for A046619, there is no canonical definition to state claims against.
-/

/-! ## A046619.P4034224006422687387

`filter[A046601(1+n), A023532(#)]`
-/

namespace A046619.P4034224006422687387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046619.P4034224006422687387

/-! ## A046619.P11594986755206235734

`filter[A046602((-1)^n+n+1), A023532(#)]`
-/

namespace A046619.P11594986755206235734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 ((-1) ^ n + (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046619.P11594986755206235734

/-! ## A046619.P3322391689711403074

`filter[A046601(1+n), A276398(#)]`
-/

namespace A046619.P3322391689711403074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046619.P3322391689711403074

/-! ## A046619.P14827277525939775247

`filter[A046602(A168269(n+1)-(n+1)), A276398(#)]`
-/

namespace A046619.P14827277525939775247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (A168269 (n + 1) - (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046619.P14827277525939775247

/-! ## A046619.P12933248976891170378

`filter[A046601(n+1), A000035(A250120(#))]`
-/

namespace A046619.P12933248976891170378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (A250120 (f1 j).toNat).toNat = 1) n)

end

end A046619.P12933248976891170378

/-! ## A046619.P2617568820662504819

`filter[A046601(n+1), A267683(A355567(#))]`
-/

namespace A046619.P2617568820662504819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (A355567 (f1 j).toNat).toNat = 1) n)

end

end A046619.P2617568820662504819

/-!
# A046620: First denominator and then numerator of each element of the 1/5-Pascal triangle (by row), excluding 5's.

The programs for A046620, there is no canonical definition to state claims against.
-/

/-! ## A046620.P7805140640126660731

`filter[A046602(1+n), A023532(#)]`
-/

namespace A046620.P7805140640126660731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046620.P7805140640126660731

/-! ## A046620.P11108361758588959645

`filter[A046601(1+xor(n, 1)), A023532(#)]`
-/

namespace A046620.P11108361758588959645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + Nat.xor n 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046620.P11108361758588959645

/-! ## A046620.P1053653944636159121

`filter[A046601(1+n+A010892(3*n+1)), A023532(#)]`
-/

namespace A046620.P1053653944636159121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + ((n : ℤ) + A010892 (3 * n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046620.P1053653944636159121

/-! ## A046620.P2331712857103040355

`filter[A046602(1+n), A276398(#)]`
-/

namespace A046620.P2331712857103040355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046620.P2331712857103040355

/-! ## A046620.P681765146780851119

`filter[A046601(xor(1, n)+1), A276398(#)]`
-/

namespace A046620.P681765146780851119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046620.P681765146780851119

/-! ## A046620.P17240216379814400674

`filter[A046601((-1)^n+n+1), A276398(#)]`
-/

namespace A046620.P17240216379814400674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 ((-1) ^ n + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046620.P17240216379814400674

/-! ## A046620.P9658367464333223817

`filter[A046602(n+1), A267683(A355567(#))]`
-/

namespace A046620.P9658367464333223817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (A355567 (f1 j).toNat).toNat = 1) n)

end

end A046620.P9658367464333223817

/-!
# A046621: First denominator and then numerator of each element to the right of the central elements of the 1/5-Pascal triangle (by row), excluding 5's.

The programs for A046621, there is no canonical definition to state claims against.
-/

/-! ## A046621.P17765891851781114665

`filter[A046614(1+n), A023532(#)]`
-/

namespace A046621.P17765891851781114665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046621.P17765891851781114665

/-! ## A046621.P15206565113174991467

`filter[A046614(1+n), A276398(#)]`
-/

namespace A046621.P15206565113174991467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A276398 (f1 j).toNat = 1) n)

end

end A046621.P15206565113174991467

/-! ## A046621.P3820506836553146252

`filter[A046613(1+xor(n, 1)), A023532(#)]`
-/

namespace A046621.P3820506836553146252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (1 + Nat.xor n 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046621.P3820506836553146252

/-! ## A046621.P15856998361095003443

`filter[A046613(A004442(n)+1), A023532(#)]`
-/

namespace A046621.P15856998361095003443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (A004442 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A023532 (f1 j).toNat = 1) n)

end

end A046621.P15856998361095003443

/-!
# A046622: Odd numbers in writing first numerator and then denominator of each element of the 1/5-Pascal triangle (by row).

The programs for A046622, there is no canonical definition to state claims against.
-/

/-! ## A046622.P1016353271315858476

`filter[A046601(n+1), #%2]`
-/

namespace A046622.P1016353271315858476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A046622.P1016353271315858476

/-! ## A046622.P15752568401355573587

`A046601(eq[1, A046601(n+1)%2]+1)`
-/

namespace A046622.P15752568401355573587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046601 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A046622.P15752568401355573587

/-! ## A046622.P6132657737350138589

`filter[A046601(1+n), A374134(#)]`
-/

namespace A046622.P6132657737350138589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046622.P6132657737350138589

/-! ## A046622.P16262965661147299510

`filter[A046601(n+1), A000035(#)]`
-/

namespace A046622.P16262965661147299510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046622.P16262965661147299510

/-!
# A046623: Odd numbers in writing first denominator and then numerator of each element of the 1/5-Pascal triangle (by row).

The programs for A046623, there is no canonical definition to state claims against.
-/

/-! ## A046623.P6739714906137512810

`filter[A046602(1+n), A374134(#)]`
-/

namespace A046623.P6739714906137512810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046623.P6739714906137512810

/-! ## A046623.P14708562010279802816

`filter[A046602(1+n), A000035(#)]`
-/

namespace A046623.P14708562010279802816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046623.P14708562010279802816

/-! ## A046623.P9903809042884094283

`A286905(or(A046556(n+1), A097479(n)))`
-/

namespace A046623.P9903809042884094283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286905 (Int.lor (A046556 (n + 1)) (A097479 n)).toNat

end

end A046623.P9903809042884094283

/-!
# A046625: Even numbers in the numerators of the 1/5-Pascal triangle (by row).

The programs for A046625, there is no canonical definition to state claims against.
-/

/-! ## A046625.P13503237695898866463

`filter[A046601(n+1), (-1)^#]`
-/

namespace A046625.P13503237695898866463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (-1 : ℚ) ^ (f1 j : ℤ) = 1) n)

end

end A046625.P13503237695898866463

/-! ## A046625.P1257464097025189733

`A046601(lt[A046601(n+1)%2, 1]+1)`
-/

namespace A046625.P1257464097025189733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046601 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046601 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A046625.P1257464097025189733

/-! ## A046625.P17083175289063212129

`filter[A046602(n+1), A374134(#)+1]`
-/

namespace A046625.P17083175289063212129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat + 1 = 1) n)

end

end A046625.P17083175289063212129

/-! ## A046625.P1944584843413675407

`filter[A046602(n+1), A059841(#)]`
-/

namespace A046625.P1944584843413675407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046602 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A046625.P1944584843413675407

/-! ## A046625.P4364700569964427279

`filter[A046603(n+1), A059841(#)]`
-/

namespace A046625.P4364700569964427279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046603 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A046625.P4364700569964427279

/-!
# A046626: Distinct even numbers in the numerators of the 1/5-Pascal triangle (by row).

The programs for A046626, there is no canonical definition to state claims against.
-/

/-! ## A046626.P2651511867778877806

`A046608(eq[0, A046608(n+1)%2]+1)`
-/

namespace A046626.P2651511867778877806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046608 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046608 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A046626.P2651511867778877806

/-! ## A046626.P13587253154487595633

`filter[A046608(n+1), A059841(#)]`
-/

namespace A046626.P13587253154487595633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046608 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A046626.P13587253154487595633

/-! ## A046626.P8678986893734023737

`filter[A046608(n+1), A267043(#)]`
-/

namespace A046626.P8678986893734023737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046608 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A046626.P8678986893734023737

/-! ## A046626.P14349849603173991000

`filter[A046608(n+2), A135528(#)]`
-/

namespace A046626.P14349849603173991000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046608 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A046626.P14349849603173991000

/-! ## A046626.P18239723092382238299

`filter[A046608(n+2), A266591(#)]`
-/

namespace A046626.P18239723092382238299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046608 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266591 (f1 j).toNat = 1) n)

end

end A046626.P18239723092382238299

/-!
# A046628: Distinct odd numbers in writing first numerator and then denominator of each element to the right of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046628, there is no canonical definition to state claims against.
-/

/-! ## A046628.P1032143361171587620

`filter[A046627(n+1), A374134(#)]`
-/

namespace A046628.P1032143361171587620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046627 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A046628.P1032143361171587620

/-! ## A046628.P10673966319739595001

`filter[A046627(n+1), A000035(#)]`
-/

namespace A046628.P10673966319739595001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046627 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A046628.P10673966319739595001

/-!
# A046629: Distinct even numbers in writing numerators of each element to the right of the central elements of the 1/5-Pascal triangle (by row).

The programs for A046629, there is no canonical definition to state claims against.
-/

/-! ## A046629.P3237878002556521917

`filter[A046615(n+1), A354034(#)]`
-/

namespace A046629.P3237878002556521917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354034 (f1 j).toNat = 1) n)

end

end A046629.P3237878002556521917

/-! ## A046629.P2420965928838051803

`filter[A046616(n+1), A354034(#)]`
-/

namespace A046629.P2420965928838051803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354034 (f1 j).toNat = 1) n)

end

end A046629.P2420965928838051803

/-! ## A046629.P13320981302402988702

`filter[A046627(n+2), A354034(#)]`
-/

namespace A046629.P13320981302402988702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046627 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354034 (f1 j).toNat = 1) n)

end

end A046629.P13320981302402988702

/-! ## A046629.P7953171605070943799

`filter[A046613(n+1), A059841(#)]`
-/

namespace A046629.P7953171605070943799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046613 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A046629.P7953171605070943799

/-! ## A046629.P2094872317377153516

`filter[A046614(n+1), A059841(#)]`
-/

namespace A046629.P2094872317377153516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A046629.P2094872317377153516

/-!
# A046630: Number of cubic residues mod 2^n.

The programs for A046630, the canonical program `A046630.P1687832883927382954` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046630 has offset 0).

The definition of A046630 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046630.P7811435116461082717

`ogf((1-x^2-2x^3)/(1-2x-x^3+2x^4))`
-/

namespace A046630.P7811435116461082717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, -2] [1, -2, 0, -1, 2] n

end

end A046630.P7811435116461082717

namespace A046630

/-- `ogf((1-x^2-2x^3)/(1-2x-x^3+2x^4))` -/
def P7811435116461082717.Spec : Prop :=
  ∀ n, P7811435116461082717.a n = A046630 n

end A046630

/-! ## A046630.P1687832883927382954

`ceil(2^(n+2)/7)`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046630

/-- `ceil(2^(n+2)/7)` -/
def P1687832883927382954.Spec : Prop :=
  ∀ n, P1687832883927382954.a n = A046630 n

theorem P1687832883927382954.correct : P1687832883927382954.Spec := by
  intro n
  simp only [A046630]

end A046630

/-! ## A046630.P17741247162048302624

`A046530(2^n)`
-/

namespace A046630.P17741247162048302624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046530 (2 ^ n)

end

end A046630.P17741247162048302624

namespace A046630

/-- `A046530(2^n)` -/
def P17741247162048302624.Spec : Prop :=
  ∀ n, P17741247162048302624.a n = A046630 n

end A046630

/-! ## A046630.P2986140905792693238

`∑[ogf((-1+x^2+2x^3)/(-1+x+x^2+2x^3))]`
-/

namespace A046630.P2986140905792693238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, -2] [1, -1, -1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046630.P2986140905792693238

namespace A046630

/-- `∑[ogf((-1+x^2+2x^3)/(-1+x+x^2+2x^3))]` -/
def P2986140905792693238.Spec : Prop :=
  ∀ n, P2986140905792693238.a n = A046630 n

end A046630

/-! ## A046630.P6404697472910371349

`2^(n-1)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A046630.P6404697472910371349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + a (n - 3)

end

end A046630.P6404697472910371349

namespace A046630

/-- `2^(n-1)+a(n-3)` -/
def P6404697472910371349.Spec : Prop :=
  ∀ n, P6404697472910371349.a n = (A046630 n : ℚ)

end A046630

/-! ## A046630.P17269426124076484565

`or(2^(n-1), a(n-3))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A046630.P17269426124076484565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  Int.lor (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (a (n - 3))

end

end A046630.P17269426124076484565

namespace A046630

/-- `or(2^(n-1), a(n-3))` -/
def P17269426124076484565.Spec : Prop :=
  ∀ n, P17269426124076484565.a n = A046630 n

end A046630

/-! ## A046630.P11190491903106607674

`xor(2^(n-1), a(n-3))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A046630.P11190491903106607674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (a (n - 3))

end

end A046630.P11190491903106607674

namespace A046630

/-- `xor(2^(n-1), a(n-3))` -/
def P11190491903106607674.Spec : Prop :=
  ∀ n, P11190491903106607674.a n = A046630 n

end A046630

/-! ## A046630.P17246570119024872974

`4*a(n-2)+n%3-3` with `a(0)=1, a(1)=2`
-/

namespace A046630.P17246570119024872974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 2) + (((n % 3 : ℕ) : ℤ) - 3)

end

end A046630.P17246570119024872974

namespace A046630

/-- `4*a(n-2)+n%3-3` -/
def P17246570119024872974.Spec : Prop :=
  ∀ n, P17246570119024872974.a n = A046630 n

end A046630

/-! ## A046630.P8352251993375309729

`2*a(n-1)-floor(a(n-1)/2)%2` with `a(0)=1`
-/

namespace A046630.P8352251993375309729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - Int.tmod ⌊(a (n - 1) : ℚ) / 2⌋ 2

end

end A046630.P8352251993375309729

namespace A046630

/-- `2*a(n-1)-floor(a(n-1)/2)%2` -/
def P8352251993375309729.Spec : Prop :=
  ∀ n, P8352251993375309729.a n = A046630 n

end A046630

/-! ## A046630.P17167691814203467631

`2*a(n-1)-(a(n-1)-a(n-2))%2` with `a(0)=1, a(1)=2`
-/

namespace A046630.P17167691814203467631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) - Int.tmod (a (n - 1) - a (n - 2)) 2

end

end A046630.P17167691814203467631

namespace A046630

/-- `2*a(n-1)-(a(n-1)-a(n-2))%2` -/
def P17167691814203467631.Spec : Prop :=
  ∀ n, P17167691814203467631.a n = A046630 n

end A046630

/-! ## A046630.P5802692617897522666

`2*a(n-2)+a(n-1)-gcd(2, a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A046630.P5802692617897522666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 2) + (a (n - 1) - (Int.gcd 2 (a (n - 2)) : ℤ))

end

end A046630.P5802692617897522666

namespace A046630

/-- `2*a(n-2)+a(n-1)-gcd(2, a(n-2))` -/
def P5802692617897522666.Spec : Prop :=
  ∀ n, P5802692617897522666.a n = A046630 n

end A046630

/-! ## A046630.P17025943486217033340

`A155803(n+2)+1`
-/

namespace A046630.P17025943486217033340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155803 (n + 2) + 1

end

end A046630.P17025943486217033340

namespace A046630

/-- `A155803(n+2)+1` -/
def P17025943486217033340.Spec : Prop :=
  ∀ n, P17025943486217033340.a n = A046630 n

end A046630

/-! ## A046630.P15603276725006554021

`∑[A077947(abs(1-n))]`
-/

namespace A046630.P15603276725006554021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046630.P15603276725006554021

namespace A046630

/-- `∑[A077947(abs(1-n))]` -/
def P15603276725006554021.Spec : Prop :=
  ∀ n, P15603276725006554021.a n = A046630 n

end A046630

/-! ## A046630.P9022479339277141351

`2*a(n-1)-and(1, A000032(n-1))` with `a(0)=1`
-/

namespace A046630.P9022479339277141351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - Int.land 1 (A000032 (n - 1))

end

end A046630.P9022479339277141351

namespace A046630

/-- `2*a(n-1)-and(1, A000032(n-1))` -/
def P9022479339277141351.Spec : Prop :=
  ∀ n, P9022479339277141351.a n = A046630 n

end A046630

/-! ## A046630.P17723034002045135260

`2*a(n-1)-and(1, A000045(n-1))` with `a(0)=1`
-/

namespace A046630.P17723034002045135260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - Int.land 1 (A000045 (n - 1))

end

end A046630.P17723034002045135260

namespace A046630

/-- `2*a(n-1)-and(1, A000045(n-1))` -/
def P17723034002045135260.Spec : Prop :=
  ∀ n, P17723034002045135260.a n = A046630 n

end A046630

/-! ## A046630.P9288547229034939801

`A077947(n)+A011655(n)`
-/

namespace A046630.P9288547229034939801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 n + A011655 n

end

end A046630.P9288547229034939801

namespace A046630

/-- `A077947(n)+A011655(n)` -/
def P9288547229034939801.Spec : Prop :=
  ∀ n, P9288547229034939801.a n = A046630 n

end A046630

/-! ## A046630.P11303741366731349795

`A263366(n+1)+A095130(n)`
-/

namespace A046630.P11303741366731349795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263366 (n + 1) + A095130 n

end

end A046630.P11303741366731349795

namespace A046630

/-- `A263366(n+1)+A095130(n)` -/
def P11303741366731349795.Spec : Prop :=
  ∀ n, P11303741366731349795.a n = A046630 n

end A046630

/-! ## A046630.P9739334496868498545

`A077947(n)+1-A079978(n)`
-/

namespace A046630.P9739334496868498545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 n + (1 - A079978 n)

end

end A046630.P9739334496868498545

namespace A046630

/-- `A077947(n)+1-A079978(n)` -/
def P9739334496868498545.Spec : Prop :=
  ∀ n, P9739334496868498545.a n = A046630 n

end A046630

/-! ## A046630.P15849716594078627053

`A152732(n+2)+A057078(n)²`
-/

namespace A046630.P15849716594078627053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152732 (n + 2) + A057078 n ^ 2

end

end A046630.P15849716594078627053

namespace A046630

/-- `A152732(n+2)+A057078(n)²` -/
def P15849716594078627053.Spec : Prop :=
  ∀ n, P15849716594078627053.a n = A046630 n

end A046630

/-! ## A046630.P12792590169225865086

`A063823(n+3)/2`
-/

namespace A046630.P12792590169225865086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063823 (n + 3) : ℚ) / 2

end

end A046630.P12792590169225865086

namespace A046630

/-- `A063823(n+3)/2` -/
def P12792590169225865086.Spec : Prop :=
  ∀ n, P12792590169225865086.a n = (A046630 n : ℚ)

end A046630

/-!
# A046631: Number of cubic residues mod 3^n.

The programs for A046631, the canonical program `A046631.P9168211104609189354` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046631 has offset 0).

The definition of A046631 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046631.P9168211104609189354

`ogf((1-6x^2-3x^3)/(1-3x-x^3+3x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046631

/-- `ogf((1-6x^2-3x^3)/(1-3x-x^3+3x^4))` -/
def P9168211104609189354.Spec : Prop :=
  ∀ n, P9168211104609189354.a n = A046631 n

theorem P9168211104609189354.correct : P9168211104609189354.Spec := by
  intro n
  simp only [A046631]

end A046631

/-! ## A046631.P17313161595806788824

`A046530(3^n)`
-/

namespace A046631.P17313161595806788824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046530 (3 ^ n)

end

end A046631.P17313161595806788824

namespace A046631

/-- `A046530(3^n)` -/
def P17313161595806788824.Spec : Prop :=
  ∀ n, P17313161595806788824.a n = A046631 n

end A046631

/-! ## A046631.P15516087216477128106

`3*a(n-1)-2*xor(1, n%3)` with `a(0)=1`
-/

namespace A046631.P15516087216477128106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) - (2 * Nat.xor 1 (n % 3) : ℤ)

end

end A046631.P15516087216477128106

namespace A046631

/-- `3*a(n-1)-2*xor(1, n%3)` -/
def P15516087216477128106.Spec : Prop :=
  ∀ n, P15516087216477128106.a n = A046631 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15516087216477128106.correct : P15516087216477128106.Spec := by
  sequence_tactic Tactics.keepers_merged [A046631] [A046631.P15516087216477128106.a, A046631.P9168211104609189354.a] []

end A046631

/-! ## A046631.P6199288862238276215

`a(n-3)+3^(n-2)+3^(n-2)` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A046631.P6199288862238276215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 3) + (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A046631.P6199288862238276215

namespace A046631

/-- `a(n-3)+3^(n-2)+3^(n-2)` -/
def P6199288862238276215.Spec : Prop :=
  ∀ n, P6199288862238276215.a n = (A046631 n : ℚ)

end A046631

/-! ## A046631.P18287435956426967994

`A152733(n+1)+and(3, A049347(n))`
-/

namespace A046631.P18287435956426967994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152733 (n + 1) + Int.land 3 (A049347 n)

end

end A046631.P18287435956426967994

namespace A046631

/-- `A152733(n+1)+and(3, A049347(n))` -/
def P18287435956426967994.Spec : Prop :=
  ∀ n, P18287435956426967994.a n = A046631 n

end A046631

/-! ## A046631.P7164547822278244996

`A152733(n+1)+A033139(n+1)%9`
-/

namespace A046631.P7164547822278244996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152733 (n + 1) + Int.tmod (A033139 (n + 1)) 9

end

end A046631.P7164547822278244996

namespace A046631

/-- `A152733(n+1)+A033139(n+1)%9` -/
def P7164547822278244996.Spec : Prop :=
  ∀ n, P7164547822278244996.a n = A046631 n

end A046631

/-! ## A046631.P1689855957399169746

`3*a(n-1)-A136412(n)%7` with `a(0)=1`
-/

namespace A046631.P1689855957399169746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) - Int.tmod (A136412 n) 7

end

end A046631.P1689855957399169746

namespace A046631

/-- `3*a(n-1)-A136412(n)%7` -/
def P1689855957399169746.Spec : Prop :=
  ∀ n, P1689855957399169746.a n = A046631 n

end A046631

/-! ## A046631.P5709354765296102228

`A046634(n)/A046630(n)`
-/

namespace A046631.P5709354765296102228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046634 n : ℚ) / (A046630 n : ℚ)

end

end A046631.P5709354765296102228

namespace A046631

/-- `A046634(n)/A046630(n)` -/
def P5709354765296102228.Spec : Prop :=
  ∀ n, P5709354765296102228.a n = (A046631 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5709354765296102228.correct : P5709354765296102228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046631] [A046631.P5709354765296102228.a, A046631.P9168211104609189354.a] [A046630, A046630.P1687832883927382954.a, A046634, A046634.P13311854156630506019.a]

end A046631

/-!
# A046632: Number of cubic residues mod 4^n.

The programs for A046632, the canonical program `A046632.P832116891129333838` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046632 has offset 0).

The definition of A046632 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046632.P9731623616058105866

`ogf((1-x-2x^2-4x^3)/(1-4x-x^3+4x^4))`
-/

namespace A046632.P9731623616058105866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, -4] [1, -4, 0, -1, 4] n

end

end A046632.P9731623616058105866

namespace A046632

/-- `ogf((1-x-2x^2-4x^3)/(1-4x-x^3+4x^4))` -/
def P9731623616058105866.Spec : Prop :=
  ∀ n, P9731623616058105866.a n = A046632 n

/-- Found by the tactic `generating_function`. -/
theorem P9731623616058105866.correct : P9731623616058105866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046632, Nat.add_sub_cancel, A046632.P9731623616058105866.a, A046632.P832116891129333838.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A046632

/-! ## A046632.P832116891129333838

`4*a(n-1)+a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=37`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046632

/-- `4*a(n-1)+a(n-3)-4*a(n-4)` -/
def P832116891129333838.Spec : Prop :=
  ∀ n, P832116891129333838.a n = A046632 n

theorem P832116891129333838.correct : P832116891129333838.Spec := by
  intro n
  simp only [A046632]

end A046632

/-! ## A046632.P9612696234828665757

`A046630(2*n)`
-/

namespace A046632.P9612696234828665757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046630 (2 * n)

end

end A046632.P9612696234828665757

namespace A046632

/-- `A046630(2*n)` -/
def P9612696234828665757.Spec : Prop :=
  ∀ n, P9612696234828665757.a n = A046632 n

end A046632

/-! ## A046632.P1290014084226572919

`ceil(4*4^n/7)`
-/

namespace A046632.P1290014084226572919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈4 * ((4 ^ n : ℚ) / 7)⌉

end

end A046632.P1290014084226572919

namespace A046632

/-- `ceil(4*4^n/7)` -/
def P1290014084226572919.Spec : Prop :=
  ∀ n, P1290014084226572919.a n = A046632 n

end A046632

/-! ## A046632.P17654246879744075

`floor((1+4^n+a(n-1))/2)` with `a(0)=1`
-/

namespace A046632.P17654246879744075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(1 + ((4 ^ n : ℤ) + a (n - 1)) : ℚ) / 2⌋

end

end A046632.P17654246879744075

namespace A046632

/-- `floor((1+4^n+a(n-1))/2)` -/
def P17654246879744075.Spec : Prop :=
  ∀ n, P17654246879744075.a n = A046632 n

end A046632

/-! ## A046632.P3371328940721082588

`(2*n)%3-3+4*a(n-1)` with `a(0)=1`
-/

namespace A046632.P3371328940721082588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((2 * n % 3 : ℕ) : ℤ) - 3 + 4 * a (n - 1)

end

end A046632.P3371328940721082588

namespace A046632

/-- `(2*n)%3-3+4*a(n-1)` -/
def P3371328940721082588.Spec : Prop :=
  ∀ n, P3371328940721082588.a n = A046632 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3371328940721082588.correct : P3371328940721082588.Spec := by
  sequence_tactic Tactics.offset_window_closers [A046632] [A046632.P3371328940721082588.a, A046632.P832116891129333838.a] []

end A046632

/-! ## A046632.P7446435675327149380

`and(1+a(n-1)+4^n, -2)/2` with `a(0)=1`
-/

namespace A046632.P7446435675327149380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Int.land (SequenceMachineLib.roundAway (1 + a (n - 1) + (4 ^ n : ℚ))) (-2) : ℚ) / 2

end

end A046632.P7446435675327149380

namespace A046632

/-- `and(1+a(n-1)+4^n, -2)/2` -/
def P7446435675327149380.Spec : Prop :=
  ∀ n, P7446435675327149380.a n = (A046632 n : ℚ)

end A046632

/-! ## A046632.P18283805665856566129

`∑[A294627(2*n)]+1`
-/

namespace A046632.P18283805665856566129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294627 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A046632.P18283805665856566129

namespace A046632

/-- `∑[A294627(2*n)]+1` -/
def P18283805665856566129.Spec : Prop :=
  ∀ n, P18283805665856566129.a n = A046632 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18283805665856566129.correct : P18283805665856566129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046632] [A046632.P18283805665856566129.f1, A046632.P18283805665856566129.a, A046632.P832116891129333838.a] [A294627, A294627.P1494089058818655852.a]

end A046632

/-! ## A046632.P1645081667168262642

`A155803(2*(n+1))+1`
-/

namespace A046632.P1645081667168262642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155803 (2 * (n + 1)) + 1

end

end A046632.P1645081667168262642

namespace A046632

/-- `A155803(2*(n+1))+1` -/
def P1645081667168262642.Spec : Prop :=
  ∀ n, P1645081667168262642.a n = A046632 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1645081667168262642.correct : P1645081667168262642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046632] [A046632.P1645081667168262642.a, A046632.P832116891129333838.a] [A155803, A155803.P2682710491917119782.a]

end A046632

/-! ## A046632.P8780895342982507186

`A063823(2*n+3)/2`
-/

namespace A046632.P8780895342982507186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063823 (2 * n + 3) : ℚ) / 2

end

end A046632.P8780895342982507186

namespace A046632

/-- `A063823(2*n+3)/2` -/
def P8780895342982507186.Spec : Prop :=
  ∀ n, P8780895342982507186.a n = (A046632 n : ℚ)

end A046632

/-! ## A046632.P11252943559599457798

`floor(A037497(n+1)/2)+1`
-/

namespace A046632.P11252943559599457798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A037497 (n + 1) : ℚ) / 2⌋ + 1

end

end A046632.P11252943559599457798

namespace A046632

/-- `floor(A037497(n+1)/2)+1` -/
def P11252943559599457798.Spec : Prop :=
  ∀ n, P11252943559599457798.a n = A046632 n

end A046632

/-! ## A046632.P999712116256673858

`∑[abs(A078043(A004273(n)))]`
-/

namespace A046632.P999712116256673858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A078043 (A004273 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046632.P999712116256673858

namespace A046632

/-- `∑[abs(A078043(A004273(n)))]` -/
def P999712116256673858.Spec : Prop :=
  ∀ n, P999712116256673858.a n = A046632 n

end A046632

/-! ## A046632.P1373163385789566632

`record[A155803(A014681(n))+1]`
-/

namespace A046632.P1373163385789566632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155803 (A014681 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046632.P1373163385789566632

namespace A046632

/-- `record[A155803(A014681(n))+1]` -/
def P1373163385789566632.Spec : Prop :=
  ∀ n, P1373163385789566632.a n = A046632 n

end A046632

/-! ## A046632.P11813766097677711150

`record[A155803(A237420(n))+1]`
-/

namespace A046632.P11813766097677711150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155803 (A237420 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046632.P11813766097677711150

namespace A046632

/-- `record[A155803(A237420(n))+1]` -/
def P11813766097677711150.Spec : Prop :=
  ∀ n, P11813766097677711150.a n = A046632 n

end A046632

/-! ## A046632.P17434770482706205903

`A077947(2*n)+A011655(n)`
-/

namespace A046632.P17434770482706205903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 (2 * n) + A011655 n

end

end A046632.P17434770482706205903

namespace A046632

/-- `A077947(2*n)+A011655(n)` -/
def P17434770482706205903.Spec : Prop :=
  ∀ n, P17434770482706205903.a n = A046632 n

end A046632

/-! ## A046632.P6312613419149768807

`A077972(2*n)+A011655(n)`
-/

namespace A046632.P6312613419149768807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077972 (2 * n) + A011655 n

end

end A046632.P6312613419149768807

namespace A046632

/-- `A077972(2*n)+A011655(n)` -/
def P6312613419149768807.Spec : Prop :=
  ∀ n, P6312613419149768807.a n = A046632 n

end A046632

/-! ## A046632.P6158098771296426

`A077947(2*n)+1-A079978(n)`
-/

namespace A046632.P6158098771296426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 (2 * n) + (1 - A079978 n)

end

end A046632.P6158098771296426

namespace A046632

/-- `A077947(2*n)+1-A079978(n)` -/
def P6158098771296426.Spec : Prop :=
  ∀ n, P6158098771296426.a n = A046632 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6158098771296426.correct : P6158098771296426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046632] [A046632.P6158098771296426.a, A046632.P832116891129333838.a] [A077947, A077947.P10960679866822552617.a, A079978, A079978.P10382542118278163374.a]

end A046632

/-! ## A046632.P18258724615984560440

`A077947(2*n)+A057078(n+1)²`
-/

namespace A046632.P18258724615984560440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 (2 * n) + A057078 (n + 1) ^ 2

end

end A046632.P18258724615984560440

namespace A046632

/-- `A077947(2*n)+A057078(n+1)²` -/
def P18258724615984560440.Spec : Prop :=
  ∀ n, P18258724615984560440.a n = A046632 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18258724615984560440.correct : P18258724615984560440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046632] [A046632.P18258724615984560440.a, A046632.P832116891129333838.a] [A057078, A057078.P4951435475119423572.a, A077947, A077947.P10960679866822552617.a]

end A046632

/-! ## A046632.P13588105269533480407

`A078010(2*n+1)+A057078(n)²`
-/

namespace A046632.P13588105269533480407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078010 (2 * n + 1) + A057078 n ^ 2

end

end A046632.P13588105269533480407

namespace A046632

/-- `A078010(2*n+1)+A057078(n)²` -/
def P13588105269533480407.Spec : Prop :=
  ∀ n, P13588105269533480407.a n = A046632 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13588105269533480407.correct : P13588105269533480407.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A046632] [A046632.P13588105269533480407.a, A046632.P832116891129333838.a] [A057078, A057078.P4951435475119423572.a, A078010, A078010.P16305064842603840254.a]

end A046632

/-!
# A046633: Number of cubic residues mod 5^n.

The programs for A046633, the canonical program `A046633.P12442808059030733403` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046633 has offset 0).

The definition of A046633 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046633.P12442808059030733403

`5*a(n-1)+a(n-3)-5*a(n-4)` with `a(0)=1, a(1)=5, a(2)=21, a(3)=101`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046633

/-- `5*a(n-1)+a(n-3)-5*a(n-4)` -/
def P12442808059030733403.Spec : Prop :=
  ∀ n, P12442808059030733403.a n = A046633 n

theorem P12442808059030733403.correct : P12442808059030733403.Spec := by
  intro n
  simp only [A046633]

end A046633

/-! ## A046633.P6722233014024627719

`A046530(5^n)`
-/

namespace A046633.P6722233014024627719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046530 (5 ^ n)

end

end A046633.P6722233014024627719

namespace A046633

/-- `A046530(5^n)` -/
def P6722233014024627719.Spec : Prop :=
  ∀ n, P6722233014024627719.a n = A046633 n

end A046633

/-! ## A046633.P18348431251223343878

`ogf((-1+4x^2+5x^3)/(-1+5x+x^3-5x^4))`
-/

namespace A046633.P18348431251223343878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, -5] [1, -5, 0, -1, 5] n

end

end A046633.P18348431251223343878

namespace A046633

/-- `ogf((-1+4x^2+5x^3)/(-1+5x+x^3-5x^4))` -/
def P18348431251223343878.Spec : Prop :=
  ∀ n, P18348431251223343878.a n = A046633 n

/-- Found by the tactic `generating_function`. -/
theorem P18348431251223343878.correct : P18348431251223343878.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046633, Nat.add_sub_cancel, A046633.P18348431251223343878.a, A046633.P12442808059030733403.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A046633

/-! ## A046633.P13922346040317784560

`5*a(n-1)-A109265(n)²` with `a(0)=1`
-/

namespace A046633.P13922346040317784560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * a (n - 1) - A109265 n ^ 2

end

end A046633.P13922346040317784560

namespace A046633

/-- `5*a(n-1)-A109265(n)²` -/
def P13922346040317784560.Spec : Prop :=
  ∀ n, P13922346040317784560.a n = A046633 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13922346040317784560.correct : P13922346040317784560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046633] [A046633.P13922346040317784560.a, A046633.P12442808059030733403.a] [A109265, A109265.P10394710317900431522.a]

end A046633

/-! ## A046633.P12667949103091021090

`round((A037598(n+1)+1)/2)`
-/

namespace A046633.P12667949103091021090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A037598 (n + 1) + 1 : ℚ) / 2)

end

end A046633.P12667949103091021090

namespace A046633

/-- `round((A037598(n+1)+1)/2)` -/
def P12667949103091021090.Spec : Prop :=
  ∀ n, P12667949103091021090.a n = A046633 n

end A046633

/-! ## A046633.P13624155502477906989

`ceil(A000351(n+2)/31)`
-/

namespace A046633.P13624155502477906989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000351 (n + 2) : ℚ) / 31⌉

end

end A046633.P13624155502477906989

namespace A046633

/-- `ceil(A000351(n+2)/31)` -/
def P13624155502477906989.Spec : Prop :=
  ∀ n, P13624155502477906989.a n = A046633 n

end A046633

/-! ## A046633.P3422084824641898812

`ceil(A249222(2*(n+2))/31)`
-/

namespace A046633.P3422084824641898812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A249222 (2 * (n + 2)) : ℚ) / 31⌉

end

end A046633.P3422084824641898812

namespace A046633

/-- `ceil(A249222(2*(n+2))/31)` -/
def P3422084824641898812.Spec : Prop :=
  ∀ n, P3422084824641898812.a n = A046633 n

end A046633

/-! ## A046633.P12686480523093787573

`A046638(n)/A046630(n)`
-/

namespace A046633.P12686480523093787573
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046638 n : ℚ) / (A046630 n : ℚ)

end

end A046633.P12686480523093787573

namespace A046633

/-- `A046638(n)/A046630(n)` -/
def P12686480523093787573.Spec : Prop :=
  ∀ n, P12686480523093787573.a n = (A046633 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12686480523093787573.correct : P12686480523093787573.Spec := by
  sequence_tactic Tactics.window7_closers_references [A046633] [A046633.P12686480523093787573.a, A046633.P12442808059030733403.a] [A046630, A046630.P1687832883927382954.a, A046638, A046638.P4990731638523969213.a]

end A046633

/-! ## A046633.P11927568785256629361

`record[ceil(A191702(n+1)/31)]`
-/

namespace A046633.P11927568785256629361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A191702 (n + 1) : ℚ) / 31⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046633.P11927568785256629361

namespace A046633

/-- `record[ceil(A191702(n+1)/31)]` -/
def P11927568785256629361.Spec : Prop :=
  ∀ n, P11927568785256629361.a n = A046633 n

end A046633

/-!
# A046634: Number of cubic residues mod 6^n.

The programs for A046634, the canonical program `A046634.P13311854156630506019` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046634 has offset 0).

The definition of A046634 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046634.P13311854156630506019

`A046631(n)*A046630(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046634

/-- `A046631(n)*A046630(n)` -/
def P13311854156630506019.Spec : Prop :=
  ∀ n, P13311854156630506019.a n = A046634 n

theorem P13311854156630506019.correct : P13311854156630506019.Spec := by
  intro n
  simp only [A046634]

end A046634

/-! ## A046634.P6007345540494303585

`A046530(6^n)`
-/

namespace A046634.P6007345540494303585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046530 (6 ^ n)

end

end A046634.P6007345540494303585

namespace A046634

/-- `A046530(6^n)` -/
def P6007345540494303585.Spec : Prop :=
  ∀ n, P6007345540494303585.a n = A046634 n

end A046634

/-! ## A046634.P3962833738759401819

`(A155803(n+2)+1)*A046631(n)`
-/

namespace A046634.P3962833738759401819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155803 (n + 2) + 1) * A046631 n

end

end A046634.P3962833738759401819

namespace A046634

/-- `(A155803(n+2)+1)*A046631(n)` -/
def P3962833738759401819.Spec : Prop :=
  ∀ n, P3962833738759401819.a n = A046634 n

end A046634

/-! ## A046634.P16108598008719378245

`∑[A077947(abs(1-n))]*A046631(n)`
-/

namespace A046634.P16108598008719378245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A046631 n

end

end A046634.P16108598008719378245

namespace A046634

/-- `∑[A077947(abs(1-n))]*A046631(n)` -/
def P16108598008719378245.Spec : Prop :=
  ∀ n, P16108598008719378245.a n = A046634 n

end A046634

/-! ## A046634.P8479097074240171034

`(A077947(n)+A011655(n))*A046631(n)`
-/

namespace A046634.P8479097074240171034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077947 n + A011655 n) * A046631 n

end

end A046634.P8479097074240171034

namespace A046634

/-- `(A077947(n)+A011655(n))*A046631(n)` -/
def P8479097074240171034.Spec : Prop :=
  ∀ n, P8479097074240171034.a n = A046634 n

end A046634

/-! ## A046634.P6658446380019418406

`(A078010(n+1)+A010892(n)²)*A046631(n)`
-/

namespace A046634.P6658446380019418406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078010 (n + 1) + A010892 n ^ 2) * A046631 n

end

end A046634.P6658446380019418406

namespace A046634

/-- `(A078010(n+1)+A010892(n)²)*A046631(n)` -/
def P6658446380019418406.Spec : Prop :=
  ∀ n, P6658446380019418406.a n = A046634 n

end A046634

/-! ## A046634.P11649574321289968504

`(A152732(n+2)+A057078(n)²)*A046631(n)`
-/

namespace A046634.P11649574321289968504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152732 (n + 2) + A057078 n ^ 2) * A046631 n

end

end A046634.P11649574321289968504

namespace A046634

/-- `(A152732(n+2)+A057078(n)²)*A046631(n)` -/
def P11649574321289968504.Spec : Prop :=
  ∀ n, P11649574321289968504.a n = A046634 n

end A046634

/-! ## A046634.P12952472619160181437

`(A152733(n+1)+and(3, A049347(n)))*A046630(n)`
-/

namespace A046634.P12952472619160181437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152733 (n + 1) + Int.land 3 (A049347 n)) * A046630 n

end

end A046634.P12952472619160181437

namespace A046634

/-- `(A152733(n+1)+and(3, A049347(n)))*A046630(n)` -/
def P12952472619160181437.Spec : Prop :=
  ∀ n, P12952472619160181437.a n = A046634 n

end A046634

/-! ## A046634.P10629317252797669019

`(A152733(n+1)+A033139(n+1)%9)*A046630(n)`
-/

namespace A046634.P10629317252797669019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152733 (n + 1) + Int.tmod (A033139 (n + 1)) 9) * A046630 n

end

end A046634.P10629317252797669019

namespace A046634

/-- `(A152733(n+1)+A033139(n+1)%9)*A046630(n)` -/
def P10629317252797669019.Spec : Prop :=
  ∀ n, P10629317252797669019.a n = A046634 n

end A046634

/-! ## A046634.P3736045084457451776

`A046631(n)/A046633(n)*A046638(n)`
-/

namespace A046634.P3736045084457451776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046631 n : ℚ) / (A046633 n : ℚ) * (A046638 n : ℚ)

end

end A046634.P3736045084457451776

namespace A046634

/-- `A046631(n)/A046633(n)*A046638(n)` -/
def P3736045084457451776.Spec : Prop :=
  ∀ n, P3736045084457451776.a n = (A046634 n : ℚ)

end A046634

/-!
# A046635: Number of cubic residues mod 7^n.

The programs for A046635, the canonical program `A046635.P2794349020791464768` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046635 has offset 0).

The definition of A046635 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046635.P2794349020791464768

`7*a(n-1)+a(n-3)-7*a(n-4)` with `a(0)=1, a(1)=3, a(2)=15, a(3)=99`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046635

/-- `7*a(n-1)+a(n-3)-7*a(n-4)` -/
def P2794349020791464768.Spec : Prop :=
  ∀ n, P2794349020791464768.a n = A046635 n

theorem P2794349020791464768.correct : P2794349020791464768.Spec := by
  intro n
  simp only [A046635]

end A046635

/-!
# A046636: Number of cubic residues mod 8^n.

The programs for A046636, the canonical program `A046636.P15081528695269799440` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046636 has offset 0).

The definition of A046636 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046636.P18057679810684028532

`ogf((1-4x)/(1-9x+8x^2))`
-/

namespace A046636.P18057679810684028532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -9, 8] n

end

end A046636.P18057679810684028532

namespace A046636

/-- `ogf((1-4x)/(1-9x+8x^2))` -/
def P18057679810684028532.Spec : Prop :=
  ∀ n, P18057679810684028532.a n = A046636 n

/-- Found by the tactic `generating_function`. -/
theorem P18057679810684028532.correct : P18057679810684028532.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046636, Nat.add_sub_cancel, A046636.P18057679810684028532.a, A046636.P15081528695269799440.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A046636

/-! ## A046636.P15081528695269799440

`8*a(n-1)-3` with `a(0)=1`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046636

/-- `8*a(n-1)-3` -/
def P15081528695269799440.Spec : Prop :=
  ∀ n, P15081528695269799440.a n = A046636 n

theorem P15081528695269799440.correct : P15081528695269799440.Spec := by
  intro n
  simp only [A046636]

end A046636

/-! ## A046636.P1723684388521823360

`A046630(3*n)`
-/

namespace A046636.P1723684388521823360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046630 (3 * n)

end

end A046636.P1723684388521823360

namespace A046636

/-- `A046630(3*n)` -/
def P1723684388521823360.Spec : Prop :=
  ∀ n, P1723684388521823360.a n = A046636 n

end A046636

/-! ## A046636.P2167400332684383435

`(4*8^n+3)/7`
-/

namespace A046636.P2167400332684383435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 8 ^ n + 3 : ℚ) / 7

end

end A046636.P2167400332684383435

namespace A046636

/-- `(4*8^n+3)/7` -/
def P2167400332684383435.Spec : Prop :=
  ∀ n, P2167400332684383435.a n = (A046636 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2167400332684383435.correct : P2167400332684383435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A046636, Nat.add_sub_cancel, A046636.P2167400332684383435.a, A046636.P15081528695269799440.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A046636, Nat.add_sub_cancel, A046636.P2167400332684383435.a, A046636.P15081528695269799440.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A046636

/-! ## A046636.P11839246274664062504

`∑[record[(n%3)^n]]`
-/

namespace A046636.P11839246274664062504
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 3) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P11839246274664062504

namespace A046636

/-- `∑[record[(n%3)^n]]` -/
def P11839246274664062504.Spec : Prop :=
  ∀ n, (P11839246274664062504.a n : ℤ) = A046636 n

end A046636

/-! ## A046636.P2091616535838662559

`lcm(8, a(n-1))-3` with `a(0)=1`
-/

namespace A046636.P2091616535838662559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 8 (a (n - 1)) : ℤ) - 3

end

end A046636.P2091616535838662559

namespace A046636

/-- `lcm(8, a(n-1))-3` -/
def P2091616535838662559.Spec : Prop :=
  ∀ n, P2091616535838662559.a n = A046636 n

end A046636

/-! ## A046636.P2149528920845414929

`∑[2^comp[∑[gcd(2, n+1)]]]`
-/

namespace A046636.P2149528920845414929
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P2149528920845414929

namespace A046636

/-- `∑[2^comp[∑[gcd(2, n+1)]]]` -/
def P2149528920845414929.Spec : Prop :=
  ∀ n, (P2149528920845414929.a n : ℤ) = A046636 n

end A046636

/-! ## A046636.P17269353547681093719

`∑[2^comp[∑[(n+1)%3]]]`
-/

namespace A046636.P17269353547681093719
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P17269353547681093719

namespace A046636

/-- `∑[2^comp[∑[(n+1)%3]]]` -/
def P17269353547681093719.Spec : Prop :=
  ∀ n, (P17269353547681093719.a n : ℤ) = A046636 n

end A046636

/-! ## A046636.P9465714026201564588

`a(n-1)/(1/2)^3-3` with `a(0)=1`
-/

namespace A046636.P9465714026201564588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 3 - 3

end

end A046636.P9465714026201564588

namespace A046636

/-- `a(n-1)/(1/2)^3-3` -/
def P9465714026201564588.Spec : Prop :=
  ∀ n, P9465714026201564588.a n = (A046636 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9465714026201564588.correct : P9465714026201564588.Spec := by
  sequence_tactic Tactics.offset_window_closers [A046636] [A046636.P9465714026201564588.a, A046636.P15081528695269799440.a] []

end A046636

/-! ## A046636.P12464144409090769877

`∑[2^((2*n)%(n+1)+2*n)]`
-/

namespace A046636.P12464144409090769877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (2 * n % (n + 1) + 2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P12464144409090769877

namespace A046636

/-- `∑[2^((2*n)%(n+1)+2*n)]` -/
def P12464144409090769877.Spec : Prop :=
  ∀ n, (P12464144409090769877.a n : ℤ) = A046636 n

end A046636

/-! ## A046636.P11146553786852845354

`∑[A092811(n)]`
-/

namespace A046636.P11146553786852845354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P11146553786852845354

namespace A046636

/-- `∑[A092811(n)]` -/
def P11146553786852845354.Spec : Prop :=
  ∀ n, P11146553786852845354.a n = A046636 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11146553786852845354.correct : P11146553786852845354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046636] [A046636.P11146553786852845354.f1, A046636.P11146553786852845354.a, A046636.P15081528695269799440.a] [A092811, A092811.P667196124275537396.a]

end A046636

/-! ## A046636.P17841222377459362811

`A108019(n)+1`
-/

namespace A046636.P17841222377459362811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108019 n + 1

end

end A046636.P17841222377459362811

namespace A046636

/-- `A108019(n)+1` -/
def P17841222377459362811.Spec : Prop :=
  ∀ n, P17841222377459362811.a n = A046636 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17841222377459362811.correct : P17841222377459362811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046636] [A046636.P17841222377459362811.a, A046636.P15081528695269799440.a] [A108019, A108019.P2847691314268216021.a]

end A046636

/-! ## A046636.P2378842489047753715

`A077947(3*n)`
-/

namespace A046636.P2378842489047753715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 (3 * n)

end

end A046636.P2378842489047753715

namespace A046636

/-- `A077947(3*n)` -/
def P2378842489047753715.Spec : Prop :=
  ∀ n, P2378842489047753715.a n = A046636 n

end A046636

/-! ## A046636.P16951967993294643535

`∑[A011782(3*n)]`
-/

namespace A046636.P16951967993294643535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P16951967993294643535

namespace A046636

/-- `∑[A011782(3*n)]` -/
def P16951967993294643535.Spec : Prop :=
  ∀ n, P16951967993294643535.a n = A046636 n

end A046636

/-! ## A046636.P14259441100896194791

`A263366(3*n+1)`
-/

namespace A046636.P14259441100896194791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263366 (3 * n + 1)

end

end A046636.P14259441100896194791

namespace A046636

/-- `A263366(3*n+1)` -/
def P14259441100896194791.Spec : Prop :=
  ∀ n, P14259441100896194791.a n = A046636 n

end A046636

/-! ## A046636.P301568442545619305

`4*A023001(n)+1`
-/

namespace A046636.P301568442545619305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A023001 n + 1

end

end A046636.P301568442545619305

namespace A046636

/-- `4*A023001(n)+1` -/
def P301568442545619305.Spec : Prop :=
  ∀ n, P301568442545619305.a n = A046636 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P301568442545619305.correct : P301568442545619305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046636] [A046636.P301568442545619305.a, A046636.P15081528695269799440.a] [A023001, A023001.P9482498461707251472.a]

end A046636

/-! ## A046636.P14505838416017484364

`A166578(3*n+2)`
-/

namespace A046636.P14505838416017484364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166578 (3 * n + 2)

end

end A046636.P14505838416017484364

namespace A046636

/-- `A166578(3*n+2)` -/
def P14505838416017484364.Spec : Prop :=
  ∀ n, P14505838416017484364.a n = A046636 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14505838416017484364.correct : P14505838416017484364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046636] [A046636.P14505838416017484364.a, A046636.P15081528695269799440.a] [A166578, A166578.P2753356298738051669.a]

end A046636

/-! ## A046636.P4863882671711999954

`4*A047853(n)-3`
-/

namespace A046636.P4863882671711999954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A047853 n - 3

end

end A046636.P4863882671711999954

namespace A046636

/-- `4*A047853(n)-3` -/
def P4863882671711999954.Spec : Prop :=
  ∀ n, P4863882671711999954.a n = A046636 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4863882671711999954.correct : P4863882671711999954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046636] [A046636.P4863882671711999954.a, A046636.P15081528695269799440.a] [A047853, A047853.P5919088276323591993.a]

end A046636

/-! ## A046636.P7400762618661407832

`∑[record[A076936(n+1)]]`
-/

namespace A046636.P7400762618661407832
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076936 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046636.P7400762618661407832

namespace A046636

/-- `∑[record[A076936(n+1)]]` -/
def P7400762618661407832.Spec : Prop :=
  ∀ n, P7400762618661407832.a n = A046636 n

end A046636

/-!
# A046637: Number of cubic residues mod 9^n.

The programs for A046637, the canonical program `A046637.P16925521324958804075` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046637 has offset 0).

The definition of A046637 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046637.P16925521324958804075

`A046631(2*n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046637

/-- `A046631(2*n)` -/
def P16925521324958804075.Spec : Prop :=
  ∀ n, P16925521324958804075.a n = A046637 n

theorem P16925521324958804075.correct : P16925521324958804075.Spec := by
  intro n
  simp only [A046637]

end A046637

/-! ## A046637.P14524024124736623681

`record[A046631(n)/(-1)^n]`
-/

namespace A046637.P14524024124736623681
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046631 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046637.P14524024124736623681

namespace A046637

/-- `record[A046631(n)/(-1)^n]` -/
def P14524024124736623681.Spec : Prop :=
  ∀ n, P14524024124736623681.a n = (A046637 n : ℚ)

end A046637

/-! ## A046637.P3319795786275289368

`A046634(2*n)/A046632(n)`
-/

namespace A046637.P3319795786275289368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046634 (2 * n) : ℚ) / (A046632 n : ℚ)

end

end A046637.P3319795786275289368

namespace A046637

/-- `A046634(2*n)/A046632(n)` -/
def P3319795786275289368.Spec : Prop :=
  ∀ n, P3319795786275289368.a n = (A046637 n : ℚ)

end A046637

/-! ## A046637.P12765287016029416208

`A046634(2*n)/A046630(2*n)`
-/

namespace A046637.P12765287016029416208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046634 (2 * n) : ℚ) / (A046630 (2 * n) : ℚ)

end

end A046637.P12765287016029416208

namespace A046637

/-- `A046634(2*n)/A046630(2*n)` -/
def P12765287016029416208.Spec : Prop :=
  ∀ n, P12765287016029416208.a n = (A046637 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12765287016029416208.correct : P12765287016029416208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046637] [A046637.P12765287016029416208.a, A046637.P16925521324958804075.a] [A046630, A046630.P1687832883927382954.a, A046631, A046631.P9168211104609189354.a, A046634, A046634.P13311854156630506019.a]

end A046637

/-!
# A046638: Number of cubic residues mod 10^n, or number of distinct n-digit endings of cubes.

The programs for A046638, the canonical program `A046638.P4990731638523969213` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046638 has offset 0).

The definition of A046638 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046633, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A046638.P4990731638523969213

`A046630(n)*A046633(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046638

/-- `A046630(n)*A046633(n)` -/
def P4990731638523969213.Spec : Prop :=
  ∀ n, P4990731638523969213.a n = A046638 n

theorem P4990731638523969213.correct : P4990731638523969213.Spec := by
  intro n
  simp only [A046638]

end A046638

/-!
# A046639: Length of A001388(n).

The programs for A046639, there is no canonical definition to state claims against.
-/

/-! ## A046639.P5312410311782331887

`ceil(log(A049191(n+1)+1)/log(3))`
-/

namespace A046639.P5312410311782331887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A049191 (n + 1) + 1 : ℝ) / Real.log (3 : ℝ)⌉

end

end A046639.P5312410311782331887

/-!
# A046640: a(n) = A045763(n) + 1.

The programs for A046640, the canonical program `A046640.P10355392584185486359` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046640 has offset 1).

The definition of A046640 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046640.P10355392584185486359

`A045763(n+1)+1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A046640

/-- `A045763(n+1)+1` -/
def P10355392584185486359.Spec : Prop :=
  ∀ n, P10355392584185486359.a n = A046640 (n + 1)

theorem P10355392584185486359.correct : P10355392584185486359.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel]

end A046640

/-! ## A046640.P2196031168166700733

`2+n+1-A000005(n+1)-A000010(n+1)`
-/

namespace A046640.P2196031168166700733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + (n + 1) : ℤ) - A000005 (n + 1) - A000010 (n + 1)

end

end A046640.P2196031168166700733

namespace A046640

/-- `2+n+1-A000005(n+1)-A000010(n+1)` -/
def P2196031168166700733.Spec : Prop :=
  ∀ n, P2196031168166700733.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2196031168166700733.correct : P2196031168166700733.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P2196031168166700733.a, A046640.P10355392584185486359.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A045763, A045763.P9156243808986750239.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P12227845360543504554

`n+2-abs((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)`
-/

namespace A046640.P12227845360543504554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) - |(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + (((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 1 : ℚ)|

end

end A046640.P12227845360543504554

namespace A046640

/-- `n+2-abs((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)` -/
def P12227845360543504554.Spec : Prop :=
  ∀ n, P12227845360543504554.a n = (A046640 (n + 1) : ℚ)

end A046640

/-! ## A046640.P9998593640877085076

`n+2-floor((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)`
-/

namespace A046640.P9998593640877085076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ⌊(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + (((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 1 : ℚ)⌋

end

end A046640.P9998593640877085076

namespace A046640

/-- `n+2-floor((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)` -/
def P9998593640877085076.Spec : Prop :=
  ∀ n, P9998593640877085076.a n = A046640 (n + 1)

end A046640

/-! ## A046640.P11488872350082254601

`n+2-ceil((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)`
-/

namespace A046640.P11488872350082254601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ⌈(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + (((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ) - 1 : ℚ)⌉

end

end A046640.P11488872350082254601

namespace A046640

/-- `n+2-ceil((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+∏{e}[n+1, #+1]-1)` -/
def P11488872350082254601.Spec : Prop :=
  ∀ n, P11488872350082254601.a n = A046640 (n + 1)

end A046640

/-! ## A046640.P17571890275235071265

`2-A073757(n+1)+n`
-/

namespace A046640.P17571890275235071265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A073757 (n + 1) + (n : ℤ)

end

end A046640.P17571890275235071265

namespace A046640

/-- `2-A073757(n+1)+n` -/
def P17571890275235071265.Spec : Prop :=
  ∀ n, P17571890275235071265.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17571890275235071265.correct : P17571890275235071265.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P17571890275235071265.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A073757, A073757.P6861480467973211752.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P4774410578173814750

`3-A061468(n+1)+n`
-/

namespace A046640.P4774410578173814750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A061468 (n + 1) + (n : ℤ)

end

end A046640.P4774410578173814750

namespace A046640

/-- `3-A061468(n+1)+n` -/
def P4774410578173814750.Spec : Prop :=
  ∀ n, P4774410578173814750.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4774410578173814750.correct : P4774410578173814750.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P4774410578173814750.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A061468, A061468.P5735709615131522244.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P18278503254328644743

`(n+3-A083245(n+1))/2`
-/

namespace A046640.P18278503254328644743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) - A083245 (n + 1) : ℚ) / 2

end

end A046640.P18278503254328644743

namespace A046640

/-- `(n+3-A083245(n+1))/2` -/
def P18278503254328644743.Spec : Prop :=
  ∀ n, P18278503254328644743.a n = (A046640 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18278503254328644743.correct : P18278503254328644743.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P18278503254328644743.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A083245, A083245.P760659149355917661.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A073757, A073757.P6861480467973211752.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P16782333858020389552

`A378216(n+1)+A051953(n+1)`
-/

namespace A046640.P16782333858020389552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378216 (n + 1) + A051953 (n + 1)

end

end A046640.P16782333858020389552

namespace A046640

/-- `A378216(n+1)+A051953(n+1)` -/
def P16782333858020389552.Spec : Prop :=
  ∀ n, P16782333858020389552.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16782333858020389552.correct : P16782333858020389552.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P16782333858020389552.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A051953, A051953.P11179276897610979764.a, A378216, A378216.P4619166357507459087.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P11804858278125746998

`A297159(n+1)+A153011(n+1)`
-/

namespace A046640.P11804858278125746998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297159 (n + 1) + A153011 (n + 1)

end

end A046640.P11804858278125746998

namespace A046640

/-- `A297159(n+1)+A153011(n+1)` -/
def P11804858278125746998.Spec : Prop :=
  ∀ n, P11804858278125746998.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11804858278125746998.correct : P11804858278125746998.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P11804858278125746998.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A153011, A153011.P18266022580685187752.a, A297159, A297159.P13683911670693545293.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051953, A051953.P11179276897610979764.a, A152770, A152770.P4996422170920482869.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A062249, A062249.P5473932307129171226.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P1025718419269833180

`A059292(n+1)-A000010(n+1)`
-/

namespace A046640.P1025718419269833180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059292 (n + 1) - A000010 (n + 1)

end

end A046640.P1025718419269833180

namespace A046640

/-- `A059292(n+1)-A000010(n+1)` -/
def P1025718419269833180.Spec : Prop :=
  ∀ n, P1025718419269833180.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1025718419269833180.correct : P1025718419269833180.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P1025718419269833180.a, A046640.P10355392584185486359.a, A000010, A000010.P4673923239450215316.a, A045763, A045763.P9156243808986750239.a, A059292, A059292.P13391037705740320393.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A049820, A049820.P9428372222244335888.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P163670851061779413

`A062968(n+1)-A109606(n+1)`
-/

namespace A046640.P163670851061779413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062968 (n + 1) - A109606 (n + 1)

end

end A046640.P163670851061779413

namespace A046640

/-- `A062968(n+1)-A109606(n+1)` -/
def P163670851061779413.Spec : Prop :=
  ∀ n, P163670851061779413.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P163670851061779413.correct : P163670851061779413.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P163670851061779413.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A062968, A062968.P12745258028289340812.a, A109606, A109606.P2415810041766612210.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A049820, A049820.P9428372222244335888.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P14414566102397207812

`A016035(n+1)+2-A325765(n)`
-/

namespace A046640.P14414566102397207812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016035 (n + 1) + (2 - A325765 n)

end

end A046640.P14414566102397207812

namespace A046640

/-- `A016035(n+1)+2-A325765(n)` -/
def P14414566102397207812.Spec : Prop :=
  ∀ n, P14414566102397207812.a n = A046640 (n + 1)

end A046640

/-! ## A046640.P15855973544684874397

`A051953(n+1)+2-Δ[A006218(n)]`
-/

namespace A046640.P15855973544684874397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) + (2 - (f1 (n + 1) - f1 n))

end

end A046640.P15855973544684874397

namespace A046640

/-- `A051953(n+1)+2-Δ[A006218(n)]` -/
def P15855973544684874397.Spec : Prop :=
  ∀ n, P15855973544684874397.a n = A046640 (n + 1)

end A046640

/-! ## A046640.P17859763535582268249

`A243822(n+1)+A243823(n+1)+1`
-/

namespace A046640.P17859763535582268249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243822 (n + 1) + (A243823 (n + 1) + 1)

end

end A046640.P17859763535582268249

namespace A046640

/-- `A243822(n+1)+A243823(n+1)+1` -/
def P17859763535582268249.Spec : Prop :=
  ∀ n, P17859763535582268249.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17859763535582268249.correct : P17859763535582268249.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P17859763535582268249.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A243822, A243822.P11643441440473095318.a, A243823, A243823.P1309405451730701218.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A010846, A010846.P14508317490206257509.f1, A010846.P14508317490206257509.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P5736938089128937554

`A219428(n+1)+A378216(n+1)+1`
-/

namespace A046640.P5736938089128937554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) + (A378216 (n + 1) + 1)

end

end A046640.P5736938089128937554

namespace A046640

/-- `A219428(n+1)+A378216(n+1)+1` -/
def P5736938089128937554.Spec : Prop :=
  ∀ n, P5736938089128937554.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5736938089128937554.correct : P5736938089128937554.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P5736938089128937554.a, A046640.P10355392584185486359.a, A045763, A045763.P9156243808986750239.a, A219428, A219428.P9184341513320465947.a, A378216, A378216.P4619166357507459087.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P15104877543742294538

`A062968(n+1)+1-A000010(n+1)`
-/

namespace A046640.P15104877543742294538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062968 (n + 1) + (1 - A000010 (n + 1))

end

end A046640.P15104877543742294538

namespace A046640

/-- `A062968(n+1)+1-A000010(n+1)` -/
def P15104877543742294538.Spec : Prop :=
  ∀ n, P15104877543742294538.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15104877543742294538.correct : P15104877543742294538.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P15104877543742294538.a, A046640.P10355392584185486359.a, A000010, A000010.P4673923239450215316.a, A045763, A045763.P9156243808986750239.a, A062968, A062968.P12745258028289340812.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A049820, A049820.P9428372222244335888.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P14689587969411150582

`A051953(n+1)+1-A032741(n+1)`
-/

namespace A046640.P14689587969411150582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (n + 1) + (1 - A032741 (n + 1))

end

end A046640.P14689587969411150582

namespace A046640

/-- `A051953(n+1)+1-A032741(n+1)` -/
def P14689587969411150582.Spec : Prop :=
  ∀ n, P14689587969411150582.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14689587969411150582.correct : P14689587969411150582.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P14689587969411150582.a, A046640.P10355392584185486359.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A045763, A045763.P9156243808986750239.a, A051953, A051953.P11179276897610979764.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A003557, A003557.P6364735403900941810.a, A048158, A048158.P1757030368331788429.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-! ## A046640.P7006900245867850725

`A016035(n+1)+1-A070824(n+1)`
-/

namespace A046640.P7006900245867850725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016035 (n + 1) + (1 - A070824 (n + 1))

end

end A046640.P7006900245867850725

namespace A046640

/-- `A016035(n+1)+1-A070824(n+1)` -/
def P7006900245867850725.Spec : Prop :=
  ∀ n, P7006900245867850725.a n = A046640 (n + 1)

end A046640

/-! ## A046640.P13000276055654218860

`A059292(n+1)+1-A039649(n+1)`
-/

namespace A046640.P13000276055654218860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059292 (n + 1) + (1 - A039649 (n + 1))

end

end A046640.P13000276055654218860

namespace A046640

/-- `A059292(n+1)+1-A039649(n+1)` -/
def P13000276055654218860.Spec : Prop :=
  ∀ n, P13000276055654218860.a n = A046640 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13000276055654218860.correct : P13000276055654218860.Spec := by
  intro n
  simp only [A046640, Nat.add_sub_cancel, A046640.P13000276055654218860.a, A046640.P10355392584185486359.a, A039649, A039649.P16717312505280968063.a, A045763, A045763.P9156243808986750239.a, A059292, A059292.P13391037705740320393.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A049820, A049820.P9428372222244335888.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046640

/-!
# A046641: a(n) is the smallest positive integer m such that the number of partitions p(m) = A000041(m) is divisible by n.

The programs for A046641, there is no canonical definition to state claims against.
-/

/-! ## A046641.P4064332184638516285

`A141285(A072871(n+1))`
-/

namespace A046641.P4064332184638516285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141285 (A072871 (n + 1)).toNat

end

end A046641.P4064332184638516285

/-!
# A046642: Numbers k such that k and number of divisors d(k) are relatively prime.

The programs for A046642, the canonical program `A046642.P2977157956397333468` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046642 has offset 1).

The definition of A046642 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046642.P15857108324245103170

`record[A090395(1+n)]`
-/

namespace A046642.P15857108324245103170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090395 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046642.P15857108324245103170

namespace A046642

/-- `record[A090395(1+n)]` -/
def P15857108324245103170.Spec : Prop :=
  ∀ n, P15857108324245103170.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P2977157956397333468

`1+eq[1, A009191(n+1)]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A046642

/-- `1+eq[1, A009191(n+1)]` -/
def P2977157956397333468.Spec : Prop :=
  ∀ n, (P2977157956397333468.a n : ℤ) = A046642 (n + 1)

theorem P2977157956397333468.correct : P2977157956397333468.Spec := by
  intro n
  simp only [A046642, Nat.add_sub_cancel]

end A046642

/-! ## A046642.P8378031911137106299

`eq[1, A322980(n+1)]+1`
-/

namespace A046642.P8378031911137106299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322980 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046642.P8378031911137106299

namespace A046642

/-- `eq[1, A322980(n+1)]+1` -/
def P8378031911137106299.Spec : Prop :=
  ∀ n, (P8378031911137106299.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P15708584096082756427

`eq[1, gcd(n+1, A000005(n+1))]+1`
-/

namespace A046642.P15708584096082756427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A000005 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046642.P15708584096082756427

namespace A046642

/-- `eq[1, gcd(n+1, A000005(n+1))]+1` -/
def P15708584096082756427.Spec : Prop :=
  ∀ n, (P15708584096082756427.a n : ℤ) = A046642 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15708584096082756427.correct : P15708584096082756427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046642] [A046642.P15708584096082756427.f1, A046642.P15708584096082756427.f2, A046642.P15708584096082756427.a, A046642.P2977157956397333468.f1, A046642.P2977157956397333468.f2, A046642.P2977157956397333468.a] [A000005, A000005.P16091521709108585461.a, A009191, A009191.P6662661648928745988.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A046642

/-! ## A046642.P4927887134969825016

`eq[1, gcd(n, a(n-1)*A000005(n))]` with `a(0)=0`
-/

namespace A046642.P4927887134969825016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Int.gcd (n : ℤ) ((f2 (n - 1) : ℤ) * A000005 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046642.P4927887134969825016

namespace A046642

/-- `eq[1, gcd(n, a(n-1)*A000005(n))]` -/
def P4927887134969825016.Spec : Prop :=
  ∀ n, (P4927887134969825016.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P2646440900157243870

`eq[A000005(n+1), A090387(n+1)]+1`
-/

namespace A046642.P2646440900157243870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090387 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046642.P2646440900157243870

namespace A046642

/-- `eq[A000005(n+1), A090387(n+1)]+1` -/
def P2646440900157243870.Spec : Prop :=
  ∀ n, (P2646440900157243870.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P17787648458204659319

`filter[A269870(n+1), A322980(#)]`
-/

namespace A046642.P17787648458204659319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P17787648458204659319

namespace A046642

/-- `filter[A269870(n+1), A322980(#)]` -/
def P17787648458204659319.Spec : Prop :=
  ∀ n, P17787648458204659319.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P899301517584679545

`record[A009230(n+1)/A000005(n+1)]`
-/

namespace A046642.P899301517584679545
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009230 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046642.P899301517584679545

namespace A046642

/-- `record[A009230(n+1)/A000005(n+1)]` -/
def P899301517584679545.Spec : Prop :=
  ∀ n, P899301517584679545.a n = (A046642 (n + 1) : ℚ)

end A046642

/-! ## A046642.P11917696024580365599

`filter[A128201(n+1), A322980(#)]`
-/

namespace A046642.P11917696024580365599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P11917696024580365599

namespace A046642

/-- `filter[A128201(n+1), A322980(#)]` -/
def P11917696024580365599.Spec : Prop :=
  ∀ n, P11917696024580365599.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P6105207507783693328

`lt[n*A323073(n), n]`
-/

namespace A046642.P6105207507783693328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A323073 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A046642.P6105207507783693328

namespace A046642

/-- `lt[n*A323073(n), n]` -/
def P6105207507783693328.Spec : Prop :=
  ∀ n, (P6105207507783693328.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P6296980585477186696

`eq[0, A323073(n+1)]+1`
-/

namespace A046642.P6296980585477186696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323073 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046642.P6296980585477186696

namespace A046642

/-- `eq[0, A323073(n+1)]+1` -/
def P6296980585477186696.Spec : Prop :=
  ∀ n, (P6296980585477186696.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P17436493673582079453

`eq[1, A306671(1+n)]+1`
-/

namespace A046642.P17436493673582079453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306671 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046642.P17436493673582079453

namespace A046642

/-- `eq[1, A306671(1+n)]+1` -/
def P17436493673582079453.Spec : Prop :=
  ∀ n, (P17436493673582079453.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P9019648936394207602

`eq[A135416(n+1), A323073(n)]`
-/

namespace A046642.P9019648936394207602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323073 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046642.P9019648936394207602

namespace A046642

/-- `eq[A135416(n+1), A323073(n)]` -/
def P9019648936394207602.Spec : Prop :=
  ∀ n, (P9019648936394207602.a n : ℤ) = A046642 (n + 1)

end A046642

/-! ## A046642.P2442494162742703579

`filter[A003159(n+1), A322980(#)]`
-/

namespace A046642.P2442494162742703579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P2442494162742703579

namespace A046642

/-- `filter[A003159(n+1), A322980(#)]` -/
def P2442494162742703579.Spec : Prop :=
  ∀ n, P2442494162742703579.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P11064336747579424776

`filter[A141259(n+1), A322980(#)]`
-/

namespace A046642.P11064336747579424776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P11064336747579424776

namespace A046642

/-- `filter[A141259(n+1), A322980(#)]` -/
def P11064336747579424776.Spec : Prop :=
  ∀ n, P11064336747579424776.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P12085738341638836759

`filter[A260401(n+1), A322980(#)]`
-/

namespace A046642.P12085738341638836759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P12085738341638836759

namespace A046642

/-- `filter[A260401(n+1), A322980(#)]` -/
def P12085738341638836759.Spec : Prop :=
  ∀ n, P12085738341638836759.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P6319929737937419410

`filter[A107750(n+1), A322980(#)]`
-/

namespace A046642.P6319929737937419410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P6319929737937419410

namespace A046642

/-- `filter[A107750(n+1), A322980(#)]` -/
def P6319929737937419410.Spec : Prop :=
  ∀ n, P6319929737937419410.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P11098541426357589498

`filter[A042965(n+2), A322980(#)]`
-/

namespace A046642.P11098541426357589498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P11098541426357589498

namespace A046642

/-- `filter[A042965(n+2), A322980(#)]` -/
def P11098541426357589498.Spec : Prop :=
  ∀ n, P11098541426357589498.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P12224049395627827086

`filter[A263715(n+2), A322980(#)]`
-/

namespace A046642.P12224049395627827086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263715 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A046642.P12224049395627827086

namespace A046642

/-- `filter[A263715(n+2), A322980(#)]` -/
def P12224049395627827086.Spec : Prop :=
  ∀ n, P12224049395627827086.a n = A046642 (n + 1)

end A046642

/-! ## A046642.P2010261737251427360

`record[A137926(1+n)]`
-/

namespace A046642.P2010261737251427360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137926 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046642.P2010261737251427360

namespace A046642

/-- `record[A137926(1+n)]` -/
def P2010261737251427360.Spec : Prop :=
  ∀ n, P2010261737251427360.a n = A046642 (n + 1)

end A046642

/-!
# A046643: From square root of Riemann zeta function: form Dirichlet series Sum b_n/n^s whose square is zeta function; sequence gives numerator of b_n.

The programs for A046643, the canonical program `A046643.P1557473906368129035` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046643 has offset 1).

The definition of A046643 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A067029, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A046643.P1557473906368129035

`A001790(A067029(n+1))*a(A028234(n+1)-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046643

/-- `A001790(A067029(n+1))*a(A028234(n+1)-1)` -/
def P1557473906368129035.Spec : Prop :=
  ∀ n, P1557473906368129035.a n = A046643 (n + 1)

theorem P1557473906368129035.correct : P1557473906368129035.Spec := by
  intro n
  simp only [A046643, Nat.add_sub_cancel]

end A046643

/-! ## A046643.P10431058485192757099

`∏{e}[1+n, A001790(#)]`
-/

namespace A046643.P10431058485192757099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A001790 (Nat.factorization (f1 n) p)

end

end A046643.P10431058485192757099

namespace A046643

/-- `∏{e}[1+n, A001790(#)]` -/
def P10431058485192757099.Spec : Prop :=
  ∀ n, P10431058485192757099.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P11556947033391302429

`A318449(n+1)*A318453(n+1)`
-/

namespace A046643.P11556947033391302429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318449 (n + 1) * A318453 (n + 1)

end

end A046643.P11556947033391302429

namespace A046643

/-- `A318449(n+1)*A318453(n+1)` -/
def P11556947033391302429.Spec : Prop :=
  ∀ n, P11556947033391302429.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P14557737307539571805

`A299149(n+1)/A000265(n+1)`
-/

namespace A046643.P14557737307539571805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299149 (n + 1) : ℚ) / (A000265 (n + 1) : ℚ)

end

end A046643.P14557737307539571805

namespace A046643

/-- `A299149(n+1)/A000265(n+1)` -/
def P14557737307539571805.Spec : Prop :=
  ∀ n, P14557737307539571805.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P1846779248888322567

`A318321(n+1)/A003961(n+1)`
-/

namespace A046643.P1846779248888322567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318321 (n + 1) : ℚ) / (A003961 (n + 1) : ℚ)

end

end A046643.P1846779248888322567

namespace A046643

/-- `A318321(n+1)/A003961(n+1)` -/
def P1846779248888322567.Spec : Prop :=
  ∀ n, P1846779248888322567.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P7937462515531149616

`A317848(n+1)/A037445(n+1)`
-/

namespace A046643.P7937462515531149616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317848 (n + 1) : ℚ) / (A037445 (n + 1) : ℚ)

end

end A046643.P7937462515531149616

namespace A046643

/-- `A317848(n+1)/A037445(n+1)` -/
def P7937462515531149616.Spec : Prop :=
  ∀ n, P7937462515531149616.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P12047100602005874808

`A383657(n+1)/A048691(n+1)`
-/

namespace A046643.P12047100602005874808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A383657 (n + 1) : ℚ) / (A048691 (n + 1) : ℚ)

end

end A046643.P12047100602005874808

namespace A046643

/-- `A383657(n+1)/A048691(n+1)` -/
def P12047100602005874808.Spec : Prop :=
  ∀ n, P12047100602005874808.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P5839012334107133897

`gcd(A299149(n+1), A317848(n+1))`
-/

namespace A046643.P5839012334107133897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A299149 (n + 1)) (A317848 (n + 1))

end

end A046643.P5839012334107133897

namespace A046643

/-- `gcd(A299149(n+1), A317848(n+1))` -/
def P5839012334107133897.Spec : Prop :=
  ∀ n, (P5839012334107133897.a n : ℤ) = A046643 (n + 1)

end A046643

/-! ## A046643.P18084542097545801616

`A318649(n+1)/(n+1)²*A318651(n+1)`
-/

namespace A046643.P18084542097545801616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318649 (n + 1) : ℚ) / ((n + 1) ^ 2 : ℚ) * (A318651 (n + 1) : ℚ)

end

end A046643.P18084542097545801616

namespace A046643

/-- `A318649(n+1)/(n+1)²*A318651(n+1)` -/
def P18084542097545801616.Spec : Prop :=
  ∀ n, P18084542097545801616.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P3520958389407963263

`A317937(A006519(n+1))*A318449(n+1)`
-/

namespace A046643.P3520958389407963263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317937 (A006519 (n + 1)).toNat * A318449 (n + 1)

end

end A046643.P3520958389407963263

namespace A046643

/-- `A317937(A006519(n+1))*A318449(n+1)` -/
def P3520958389407963263.Spec : Prop :=
  ∀ n, P3520958389407963263.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P6103775926481055835

`A299149(n+1)/A003961(A064989(n+1))`
-/

namespace A046643.P6103775926481055835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299149 (n + 1) : ℚ) / (A003961 (A064989 (n + 1)).toNat : ℚ)

end

end A046643.P6103775926481055835

namespace A046643

/-- `A299149(n+1)/A003961(A064989(n+1))` -/
def P6103775926481055835.Spec : Prop :=
  ∀ n, P6103775926481055835.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P5342956699619871113

`A318319(n+1)/A000265(A064989(n+1))`
-/

namespace A046643.P5342956699619871113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318319 (n + 1) : ℚ) / (A000265 (A064989 (n + 1)).toNat : ℚ)

end

end A046643.P5342956699619871113

namespace A046643

/-- `A318319(n+1)/A000265(A064989(n+1))` -/
def P5342956699619871113.Spec : Prop :=
  ∀ n, P5342956699619871113.a n = (A046643 (n + 1) : ℚ)

end A046643

/-! ## A046643.P17805801257384412298

`A318449(A003961(n+1))`
-/

namespace A046643.P17805801257384412298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318449 (A003961 (n + 1)).toNat

end

end A046643.P17805801257384412298

namespace A046643

/-- `A318449(A003961(n+1))` -/
def P17805801257384412298.Spec : Prop :=
  ∀ n, P17805801257384412298.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P13801841999829455780

`A000265(A317848(n+1))`
-/

namespace A046643.P13801841999829455780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A317848 (n + 1)).toNat

end

end A046643.P13801841999829455780

namespace A046643

/-- `A000265(A317848(n+1))` -/
def P13801841999829455780.Spec : Prop :=
  ∀ n, P13801841999829455780.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P3151189281548366215

`∏{e}[(n+1)², A036069(#)]`
-/

namespace A046643.P3151189281548366215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A036069 (Nat.factorization (f1 n) p)

end

end A046643.P3151189281548366215

namespace A046643

/-- `∏{e}[(n+1)², A036069(#)]` -/
def P3151189281548366215.Spec : Prop :=
  ∀ n, P3151189281548366215.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P5921477317555952025

`∏{e}[(n+1)², A163590(#)]`
-/

namespace A046643.P5921477317555952025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A163590 (Nat.factorization (f1 n) p)

end

end A046643.P5921477317555952025

namespace A046643

/-- `∏{e}[(n+1)², A163590(#)]` -/
def P5921477317555952025.Spec : Prop :=
  ∀ n, P5921477317555952025.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P7803053683694955901

`A317933(A046523(n+1)²)`
-/

namespace A046643.P7803053683694955901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317933 (A046523 (n + 1) ^ 2).toNat

end

end A046643.P7803053683694955901

namespace A046643

/-- `A317933(A046523(n+1)²)` -/
def P7803053683694955901.Spec : Prop :=
  ∀ n, P7803053683694955901.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P859744772329642404

`A317933((n+1)²)`
-/

namespace A046643.P859744772329642404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317933 ((n + 1) ^ 2)

end

end A046643.P859744772329642404

namespace A046643

/-- `A317933((n+1)²)` -/
def P859744772329642404.Spec : Prop :=
  ∀ n, P859744772329642404.a n = A046643 (n + 1)

end A046643

/-! ## A046643.P18367580582388354442

`gcd(A217858(n+1), A317848(n+1))`
-/

namespace A046643.P18367580582388354442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A217858 (n + 1)) (A317848 (n + 1))

end

end A046643.P18367580582388354442

namespace A046643

/-- `gcd(A217858(n+1), A317848(n+1))` -/
def P18367580582388354442.Spec : Prop :=
  ∀ n, (P18367580582388354442.a n : ℤ) = A046643 (n + 1)

end A046643

/-! ## A046643.P1389664577885472726

`gcd(A224085(n), A317848(n+1))`
-/

namespace A046643.P1389664577885472726
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A224085 n) (A317848 (n + 1))

end

end A046643.P1389664577885472726

namespace A046643

/-- `gcd(A224085(n), A317848(n+1))` -/
def P1389664577885472726.Spec : Prop :=
  ∀ n, (P1389664577885472726.a n : ℤ) = A046643 (n + 1)

end A046643

/-!
# A046644: From square root of Riemann zeta function: form Dirichlet series Sum b_n/n^s whose square is zeta function; sequence gives denominator of b_n.

The programs for A046644, the canonical program `A046644.P2594318262158557951` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046644 has offset 1).

The definition of A046644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046644.P2594318262158557951

`A000079(A046645(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A046644

/-- `A000079(A046645(n+1))` -/
def P2594318262158557951.Spec : Prop :=
  ∀ n, P2594318262158557951.a n = A046644 (n + 1)

theorem P2594318262158557951.correct : P2594318262158557951.Spec := by
  intro n
  simp only [A046644, Nat.add_sub_cancel]

end A046644

/-! ## A046644.P10181048590737394013

`A000079(A005187(A067029(n+1)))*a(A028234(n+1)-1)` with `a(0)=1`
-/

namespace A046644.P10181048590737394013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 (A005187 (A067029 (n + 1)).toNat).toNat * a (A028234 (n + 1) - 1).toNat

end

end A046644.P10181048590737394013

namespace A046644

/-- `A000079(A005187(A067029(n+1)))*a(A028234(n+1)-1)` -/
def P10181048590737394013.Spec : Prop :=
  ∀ n, P10181048590737394013.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P11713715009795988340

`2^∑{e}[n+1, val((2*#)!, 2)]`
-/

namespace A046644.P11713715009795988340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorial (2 * Nat.factorization (f1 n) p)) 2)

end

end A046644.P11713715009795988340

namespace A046644

/-- `2^∑{e}[n+1, val((2*#)!, 2)]` -/
def P11713715009795988340.Spec : Prop :=
  ∀ n, (P11713715009795988340.a n : ℤ) = A046644 (n + 1)

end A046644

/-! ## A046644.P16202153353096499897

`(2^∑{e}[1+n, #])²/2^∑{e}[n+1, #-val(#!, 2)]`
-/

namespace A046644.P16202153353096499897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) ^ 2 : ℚ) / (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f2 n) p)) 2 : ℤ)) : ℤ)

end

end A046644.P16202153353096499897

namespace A046644

/-- `(2^∑{e}[1+n, #])²/2^∑{e}[n+1, #-val(#!, 2)]` -/
def P16202153353096499897.Spec : Prop :=
  ∀ n, P16202153353096499897.a n = (A046644 (n + 1) : ℚ)

end A046644

/-! ## A046644.P12625639888739809259

`2^A046645(n+1)`
-/

namespace A046644.P12625639888739809259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A046645 (n + 1) : ℤ)

end

end A046644.P12625639888739809259

namespace A046644

/-- `2^A046645(n+1)` -/
def P12625639888739809259.Spec : Prop :=
  ∀ n, P12625639888739809259.a n = (A046644 (n + 1) : ℚ)

end A046644

/-! ## A046644.P16655248551205198622

`∏{e}[n+1, A046161(#)]`
-/

namespace A046644.P16655248551205198622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A046161 (Nat.factorization (f1 n) p)

end

end A046644.P16655248551205198622

namespace A046644

/-- `∏{e}[n+1, A046161(#)]` -/
def P16655248551205198622.Spec : Prop :=
  ∀ n, P16655248551205198622.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P11536980294938484943

`2^val(n+1, 3)*A317932(n+1)`
-/

namespace A046644.P11536980294938484943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.valuation (n + 1) 3 : ℤ) * A317932 (n + 1)

end

end A046644.P11536980294938484943

namespace A046644

/-- `2^val(n+1, 3)*A317932(n+1)` -/
def P11536980294938484943.Spec : Prop :=
  ∀ n, P11536980294938484943.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P6459084945793490032

`and(n+1, -(n+1))*A299150(n+1)`
-/

namespace A046644.P6459084945793490032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) * A299150 (n + 1)

end

end A046644.P6459084945793490032

namespace A046644

/-- `and(n+1, -(n+1))*A299150(n+1)` -/
def P6459084945793490032.Spec : Prop :=
  ∀ n, P6459084945793490032.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P17823902757937286758

`A011782(A046645(n+1)+1)`
-/

namespace A046644.P17823902757937286758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A046645 (n + 1) + 1).toNat

end

end A046644.P17823902757937286758

namespace A046644

/-- `A011782(A046645(n+1)+1)` -/
def P17823902757937286758.Spec : Prop :=
  ∀ n, P17823902757937286758.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P11282732836096651261

`A300622(2*A046645(n+1))`
-/

namespace A046644.P11282732836096651261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300622 (2 * A046645 (n + 1)).toNat

end

end A046644.P11282732836096651261

namespace A046644

/-- `A300622(2*A046645(n+1))` -/
def P11282732836096651261.Spec : Prop :=
  ∀ n, P11282732836096651261.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P4175678218132703430

`2^A293447(A293442(n+1))`
-/

namespace A046644.P4175678218132703430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A293447 (A293442 (n + 1)).toNat : ℤ)

end

end A046644.P4175678218132703430

namespace A046644

/-- `2^A293447(A293442(n+1))` -/
def P4175678218132703430.Spec : Prop :=
  ∀ n, P4175678218132703430.a n = (A046644 (n + 1) : ℚ)

end A046644

/-! ## A046644.P10981447269939707169

`A059268(2*A046645(n+1)²)`
-/

namespace A046644.P10981447269939707169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (2 * A046645 (n + 1) ^ 2).toNat

end

end A046644.P10981447269939707169

namespace A046644

/-- `A059268(2*A046645(n+1)²)` -/
def P10981447269939707169.Spec : Prop :=
  ∀ n, P10981447269939707169.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P17335856540700769489

`A164073(2*A046645(n+1)+1)`
-/

namespace A046644.P17335856540700769489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164073 (2 * A046645 (n + 1) + 1).toNat

end

end A046644.P17335856540700769489

namespace A046644

/-- `A164073(2*A046645(n+1)+1)` -/
def P17335856540700769489.Spec : Prop :=
  ∀ n, P17335856540700769489.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P6752017978747298413

`A052552(2*A046645(n+1))-1`
-/

namespace A046644.P6752017978747298413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 (2 * A046645 (n + 1)).toNat - 1

end

end A046644.P6752017978747298413

namespace A046644

/-- `A052552(2*A046645(n+1))-1` -/
def P6752017978747298413.Spec : Prop :=
  ∀ n, P6752017978747298413.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P3352224735958390739

`A006519(n+1)*A299150(n+1)`
-/

namespace A046644.P3352224735958390739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1) * A299150 (n + 1)

end

end A046644.P3352224735958390739

namespace A046644

/-- `A006519(n+1)*A299150(n+1)` -/
def P3352224735958390739.Spec : Prop :=
  ∀ n, P3352224735958390739.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P13661953128879940958

`A061142(n+1)*A317934(n+1)`
-/

namespace A046644.P13661953128879940958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A317934 (n + 1)

end

end A046644.P13661953128879940958

namespace A046644

/-- `A061142(n+1)*A317934(n+1)` -/
def P13661953128879940958.Spec : Prop :=
  ∀ n, P13661953128879940958.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P14842201627034679589

`A317932(n+1)*A318666(n+1)`
-/

namespace A046644.P14842201627034679589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317932 (n + 1) * A318666 (n + 1)

end

end A046644.P14842201627034679589

namespace A046644

/-- `A317932(n+1)*A318666(n+1)` -/
def P14842201627034679589.Spec : Prop :=
  ∀ n, P14842201627034679589.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P11644938388351987963

`A318450(n+1)*A318454(n+1)`
-/

namespace A046644.P11644938388351987963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318450 (n + 1) * A318454 (n + 1)

end

end A046644.P11644938388351987963

namespace A046644

/-- `A318450(n+1)*A318454(n+1)` -/
def P11644938388351987963.Spec : Prop :=
  ∀ n, P11644938388351987963.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P18217615079575492241

`A318512(n+1)*A318651(n+1)`
-/

namespace A046644.P18217615079575492241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318512 (n + 1) * A318651 (n + 1)

end

end A046644.P18217615079575492241

namespace A046644

/-- `A318512(n+1)*A318651(n+1)` -/
def P18217615079575492241.Spec : Prop :=
  ∀ n, P18217615079575492241.a n = A046644 (n + 1)

end A046644

/-! ## A046644.P3912953842051856979

`A165825(n+1)/A037445(n+1)`
-/

namespace A046644.P3912953842051856979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165825 (n + 1) : ℚ) / (A037445 (n + 1) : ℚ)

end

end A046644.P3912953842051856979

namespace A046644

/-- `A165825(n+1)/A037445(n+1)` -/
def P3912953842051856979.Spec : Prop :=
  ∀ n, P3912953842051856979.a n = (A046644 (n + 1) : ℚ)

end A046644

/-!
# A046645: a(n) = log_2(A046644(n)); also the 2-adic valuation of A046644(n).

The programs for A046645, the canonical program `A046645.P8763404548643348052` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046645 has offset 1).

The definition of A046645 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046645.P11243749111570164507

`log2(A046644(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046645.P11243749111570164507
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A046644 (n + 1) : ℝ)

end

end A046645.P11243749111570164507

namespace A046645

/-- `log2(A046644(n+1))` -/
def P11243749111570164507.Spec : Prop :=
  ∀ n, P11243749111570164507.a n = (A046645 (n + 1) : ℝ)

end A046645

/-! ## A046645.P8763404548643348052

`A293447(A293442(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A046645

/-- `A293447(A293442(n+1))` -/
def P8763404548643348052.Spec : Prop :=
  ∀ n, P8763404548643348052.a n = A046645 (n + 1)

theorem P8763404548643348052.correct : P8763404548643348052.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel]

end A046645

/-! ## A046645.P8879386801929083679

`A007814(A046644(n+1))`
-/

namespace A046645.P8879386801929083679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A046644 (n + 1)).toNat

end

end A046645.P8879386801929083679

namespace A046645

/-- `A007814(A046644(n+1))` -/
def P8879386801929083679.Spec : Prop :=
  ∀ n, P8879386801929083679.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P6304288212556217032

`∑{e}[n+1, val((2*#)!, 2)]`
-/

namespace A046645.P6304288212556217032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorial (2 * Nat.factorization (f1 n) p)) 2

end

end A046645.P6304288212556217032

namespace A046645

/-- `∑{e}[n+1, val((2*#)!, 2)]` -/
def P6304288212556217032.Spec : Prop :=
  ∀ n, (P6304288212556217032.a n : ℤ) = A046645 (n + 1)

end A046645

/-! ## A046645.P2325238902617978193

`val(∏{e}[n+1, (2*#)!], 2)`
-/

namespace A046645.P2325238902617978193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (2 * Nat.factorization (f1 n) p)) 2

end

end A046645.P2325238902617978193

namespace A046645

/-- `val(∏{e}[n+1, (2*#)!], 2)` -/
def P2325238902617978193.Spec : Prop :=
  ∀ n, (P2325238902617978193.a n : ℤ) = A046645 (n + 1)

end A046645

/-! ## A046645.P17323774415680831693

`∑{e}[n+1, val(#!, 2)+#]`
-/

namespace A046645.P17323774415680831693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2 + Nat.factorization (f1 n) p)

end

end A046645.P17323774415680831693

namespace A046645

/-- `∑{e}[n+1, val(#!, 2)+#]` -/
def P17323774415680831693.Spec : Prop :=
  ∀ n, (P17323774415680831693.a n : ℤ) = A046645 (n + 1)

end A046645

/-! ## A046645.P17301264108937358267

`∑{e}[n+1, A005187(#)]`
-/

namespace A046645.P17301264108937358267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A005187 (Nat.factorization (f1 n) p)

end

end A046645.P17301264108937358267

namespace A046645

/-- `∑{e}[n+1, A005187(#)]` -/
def P17301264108937358267.Spec : Prop :=
  ∀ n, P17301264108937358267.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P2020256584837333858

`val((n+1)*A299150(n+1), 2)`
-/

namespace A046645.P2020256584837333858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((n + 1 : ℤ) * A299150 (n + 1)).toNat 2

end

end A046645.P2020256584837333858

namespace A046645

/-- `val((n+1)*A299150(n+1), 2)` -/
def P2020256584837333858.Spec : Prop :=
  ∀ n, (P2020256584837333858.a n : ℤ) = A046645 (n + 1)

end A046645

/-! ## A046645.P9238101323843927091

`A305439(n+1)+A007949(n+1)`
-/

namespace A046645.P9238101323843927091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305439 (n + 1) + A007949 (n + 1)

end

end A046645.P9238101323843927091

namespace A046645

/-- `A305439(n+1)+A007949(n+1)` -/
def P9238101323843927091.Spec : Prop :=
  ∀ n, P9238101323843927091.a n = A046645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9238101323843927091.correct : P9238101323843927091.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel, A046645.P9238101323843927091.a, A046645.P8763404548643348052.a, A007949, A007949.P16509802526550351827.a, A293442, A293442.P10456637239250951956.a, A293447, A293447.P13625130516549796158.a, A305439, A305439.P10396080351550377806.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A003557, A003557.P6364735403900941810.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A162642, A162642.P6212984874729219521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162641, A162641.P7922189454188814525.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046645

/-! ## A046645.P11608686494531797417

`A317946(n+1)+A001222(n+1)`
-/

namespace A046645.P11608686494531797417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317946 (n + 1) + A001222 (n + 1)

end

end A046645.P11608686494531797417

namespace A046645

/-- `A317946(n+1)+A001222(n+1)` -/
def P11608686494531797417.Spec : Prop :=
  ∀ n, P11608686494531797417.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P6032886992660117183

`A318440(n+1)+A007814(n+1)`
-/

namespace A046645.P6032886992660117183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318440 (n + 1) + A007814 (n + 1)

end

end A046645.P6032886992660117183

namespace A046645

/-- `A318440(n+1)+A007814(n+1)` -/
def P6032886992660117183.Spec : Prop :=
  ∀ n, P6032886992660117183.a n = A046645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6032886992660117183.correct : P6032886992660117183.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel, A046645.P6032886992660117183.a, A046645.P8763404548643348052.a, A007814, A007814.P13537437864234730737.a, A293442, A293442.P10456637239250951956.a, A293447, A293447.P13625130516549796158.a, A318440, A318440.P5886094417818087707.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A001511, A001511.P17146462531039486101.a, A003557, A003557.P6364735403900941810.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A162642, A162642.P6212984874729219521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A006519, A006519.P10435570611646570274.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162641, A162641.P7922189454188814525.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A171977, A171977.P14092944863121073856.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046645

/-! ## A046645.P6440618878773322351

`A318315(n+1)+A087436(n+1)`
-/

namespace A046645.P6440618878773322351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318315 (n + 1) + A087436 (n + 1)

end

end A046645.P6440618878773322351

namespace A046645

/-- `A318315(n+1)+A087436(n+1)` -/
def P6440618878773322351.Spec : Prop :=
  ∀ n, P6440618878773322351.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P2301808015608779756

`A318455(n+1)+A318451(n+1)`
-/

namespace A046645.P2301808015608779756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318455 (n + 1) + A318451 (n + 1)

end

end A046645.P2301808015608779756

namespace A046645

/-- `A318455(n+1)+A318451(n+1)` -/
def P2301808015608779756.Spec : Prop :=
  ∀ n, P2301808015608779756.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P15199004349006200445

`A318652(n+1)+A318513(n+1)`
-/

namespace A046645.P15199004349006200445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318652 (n + 1) + A318513 (n + 1)

end

end A046645.P15199004349006200445

namespace A046645

/-- `A318652(n+1)+A318513(n+1)` -/
def P15199004349006200445.Spec : Prop :=
  ∀ n, P15199004349006200445.a n = A046645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15199004349006200445.correct : P15199004349006200445.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel, A046645.P15199004349006200445.a, A046645.P8763404548643348052.a, A293442, A293442.P10456637239250951956.a, A293447, A293447.P13625130516549796158.a, A318513, A318513.P1269522289693333221.a, A318652, A318652.P1218394255038798337.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A003557, A003557.P6364735403900941810.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A162642, A162642.P6212984874729219521.a, A318512, A318512.P17152244906020944566.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A006519, A006519.P10435570611646570274.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162641, A162641.P7922189454188814525.a, A299150, A299150.P3795475608102794918.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A046644, A046644.P2594318262158557951.a, A049084, A049084.P10934933317972537770.a, A171977, A171977.P14092944863121073856.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046645

/-! ## A046645.P14753058928476133842

`A255201(n+1)-A064547(n+1)`
-/

namespace A046645.P14753058928476133842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255201 (n + 1) - A064547 (n + 1)

end

end A046645.P14753058928476133842

namespace A046645

/-- `A255201(n+1)-A064547(n+1)` -/
def P14753058928476133842.Spec : Prop :=
  ∀ n, P14753058928476133842.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P17198277114855018115

`A289617(n+1)-A289618(n+1)`
-/

namespace A046645.P17198277114855018115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289617 (n + 1) - A289618 (n + 1)

end

end A046645.P17198277114855018115

namespace A046645

/-- `A289617(n+1)-A289618(n+1)` -/
def P17198277114855018115.Spec : Prop :=
  ∀ n, P17198277114855018115.a n = A046645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17198277114855018115.correct : P17198277114855018115.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel, A046645.P17198277114855018115.a, A046645.P8763404548643348052.a, A289617, A289617.P15823535542355820827.a, A289618, A289618.P14878026680756617388.a, A293442, A293442.P10456637239250951956.a, A293447, A293447.P13625130516549796158.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003557, A003557.P6364735403900941810.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A162642, A162642.P6212984874729219521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162641, A162641.P7922189454188814525.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046645

/-! ## A046645.P12923877815783261151

`log2(A006519(n+1)*A299150(n+1))`
-/

namespace A046645.P12923877815783261151
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A006519 (n + 1) * A299150 (n + 1) : ℝ)

end

end A046645.P12923877815783261151

namespace A046645

/-- `log2(A006519(n+1)*A299150(n+1))` -/
def P12923877815783261151.Spec : Prop :=
  ∀ n, P12923877815783261151.a n = (A046645 (n + 1) : ℝ)

end A046645

/-! ## A046645.P8714643245409682391

`2*A001222(n+1)-A064547(n+1)`
-/

namespace A046645.P8714643245409682391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001222 (n + 1) - A064547 (n + 1)

end

end A046645.P8714643245409682391

namespace A046645

/-- `2*A001222(n+1)-A064547(n+1)` -/
def P8714643245409682391.Spec : Prop :=
  ∀ n, P8714643245409682391.a n = A046645 (n + 1)

end A046645

/-! ## A046645.P14273648072394796846

`2*A007814(n+1)-A318656(n+1)`
-/

namespace A046645.P14273648072394796846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007814 (n + 1) - A318656 (n + 1)

end

end A046645.P14273648072394796846

namespace A046645

/-- `2*A007814(n+1)-A318656(n+1)` -/
def P14273648072394796846.Spec : Prop :=
  ∀ n, P14273648072394796846.a n = A046645 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14273648072394796846.correct : P14273648072394796846.Spec := by
  intro n
  simp only [A046645, Nat.add_sub_cancel, A046645.P14273648072394796846.a, A046645.P8763404548643348052.a, A007814, A007814.P13537437864234730737.a, A293442, A293442.P10456637239250951956.a, A293447, A293447.P13625130516549796158.a, A318656, A318656.P13008805478963827236.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A001511, A001511.P17146462531039486101.a, A003557, A003557.P6364735403900941810.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A005187, A005187.P3874015513960485494.a, A087207, A087207.P11502774318173954539.a, A162642, A162642.P6212984874729219521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A006519, A006519.P10435570611646570274.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A162641, A162641.P7922189454188814525.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A171977, A171977.P14092944863121073856.a, A336643, A336643.P7928680159681903247.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046645

/-! ## A046645.P14203462697582863120

`A317946(n+1)+A255201(n+1)/2`
-/

namespace A046645.P14203462697582863120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317946 (n + 1) : ℚ) + (A255201 (n + 1) : ℚ) / 2

end

end A046645.P14203462697582863120

namespace A046645

/-- `A317946(n+1)+A255201(n+1)/2` -/
def P14203462697582863120.Spec : Prop :=
  ∀ n, P14203462697582863120.a n = (A046645 (n + 1) : ℚ)

end A046645

/-!
# A046646: a(n) = 2*binomial(3*n-3, n-1)/(2*n-1) for n >= 2, and a(1) = 1.

The programs for A046646, the canonical program `A046646.P11064455806647030670` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046646 has offset 1).

The definition of A046646 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046646.P9000220811412240876

`A116637(2*n)`
-/

namespace A046646.P9000220811412240876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116637 (2 * n)

end

end A046646.P9000220811412240876

namespace A046646

/-- `A116637(2*n)` -/
def P9000220811412240876.Spec : Prop :=
  ∀ n, P9000220811412240876.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P10496942975228266128

`A091599(1+∑[n])`
-/

namespace A046646.P10496942975228266128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091599 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A046646.P10496942975228266128

namespace A046646

/-- `A091599(1+∑[n])` -/
def P10496942975228266128.Spec : Prop :=
  ∀ n, P10496942975228266128.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P544861860672921648

`A046651(∑[n]+n)`
-/

namespace A046646.P544861860672921648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046651 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A046646.P544861860672921648

namespace A046646

/-- `A046651(∑[n]+n)` -/
def P544861860672921648.Spec : Prop :=
  ∀ n, P544861860672921648.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P16679607360556762573

`ceil(cosh(sin(n)))*A001764(n)`
-/

namespace A046646.P16679607360556762573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.sin (n : ℝ))⌉ * A001764 n

end

end A046646.P16679607360556762573

namespace A046646

/-- `ceil(cosh(sin(n)))*A001764(n)` -/
def P16679607360556762573.Spec : Prop :=
  ∀ n, P16679607360556762573.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P6088728063253993633

`A047750(2*n+floor(acot(n))-1)`
-/

namespace A046646.P6088728063253993633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047750 ((2 * n : ℤ) + (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)).toNat

end

end A046646.P6088728063253993633

namespace A046646

/-- `A047750(2*n+floor(acot(n))-1)` -/
def P6088728063253993633.Spec : Prop :=
  ∀ n, P6088728063253993633.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P6081879637917540765

`record[A116637(A014681(n))]`
-/

namespace A046646.P6081879637917540765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116637 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046646.P6081879637917540765

namespace A046646

/-- `record[A116637(A014681(n))]` -/
def P6081879637917540765.Spec : Prop :=
  ∀ n, P6081879637917540765.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P17264940351995343142

`record[A116637(A029578(n))]`
-/

namespace A046646.P17264940351995343142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116637 (A029578 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046646.P17264940351995343142

namespace A046646

/-- `record[A116637(A029578(n))]` -/
def P17264940351995343142.Spec : Prop :=
  ∀ n, P17264940351995343142.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P865019754166834788

`record[A116637(A083220(n))]`
-/

namespace A046646.P865019754166834788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116637 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046646.P865019754166834788

namespace A046646

/-- `record[A116637(A083220(n))]` -/
def P865019754166834788.Spec : Prop :=
  ∀ n, P865019754166834788.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P8284283490591306580

`A001764(n)*A040000(n)`
-/

namespace A046646.P8284283490591306580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n * A040000 n

end

end A046646.P8284283490591306580

namespace A046646

/-- `A001764(n)*A040000(n)` -/
def P8284283490591306580.Spec : Prop :=
  ∀ n, P8284283490591306580.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P4261680791699161546

`A001764(n)*A029653(∑[n])`
-/

namespace A046646.P4261680791699161546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n * A029653 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A046646.P4261680791699161546

namespace A046646

/-- `A001764(n)*A029653(∑[n])` -/
def P4261680791699161546.Spec : Prop :=
  ∀ n, P4261680791699161546.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P17410884720543631575

`(n+1)*A000139(A028310(n))`
-/

namespace A046646.P17410884720543631575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000139 (A028310 n).toNat

end

end A046646.P17410884720543631575

namespace A046646

/-- `(n+1)*A000139(A028310(n))` -/
def P17410884720543631575.Spec : Prop :=
  ∀ n, P17410884720543631575.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P11064455806647030670

`(A057427(n)+1)*A001764(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046646

/-- `(A057427(n)+1)*A001764(n)` -/
def P11064455806647030670.Spec : Prop :=
  ∀ n, P11064455806647030670.a n = A046646 (n + 1)

theorem P11064455806647030670.correct : P11064455806647030670.Spec := by
  intro n
  simp only [A046646, Nat.add_sub_cancel]

end A046646

/-! ## A046646.P17055503315140063499

`(2-A000007(n))*A001764(n)`
-/

namespace A046646.P17055503315140063499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A001764 n

end

end A046646.P17055503315140063499

namespace A046646

/-- `(2-A000007(n))*A001764(n)` -/
def P17055503315140063499.Spec : Prop :=
  ∀ n, P17055503315140063499.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P16793234737761794242

`A001764(n)*A040001(2*n)`
-/

namespace A046646.P16793234737761794242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n * A040001 (2 * n)

end

end A046646.P16793234737761794242

namespace A046646

/-- `A001764(n)*A040001(2*n)` -/
def P16793234737761794242.Spec : Prop :=
  ∀ n, P16793234737761794242.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P5040269356045653613

`A001764(n)*A043529(2*n)`
-/

namespace A046646.P5040269356045653613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n * A043529 (2 * n)

end

end A046646.P5040269356045653613

namespace A046646

/-- `A001764(n)*A043529(2*n)` -/
def P5040269356045653613.Spec : Prop :=
  ∀ n, P5040269356045653613.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P3226854717620114413

`A040000(n)*A047749(2*n)`
-/

namespace A046646.P3226854717620114413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A047749 (2 * n)

end

end A046646.P3226854717620114413

namespace A046646

/-- `A040000(n)*A047749(2*n)` -/
def P3226854717620114413.Spec : Prop :=
  ∀ n, P3226854717620114413.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P8213485813897761229

`record[A116637(n)/A000034(n)²]`
-/

namespace A046646.P8213485813897761229
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116637 n : ℚ) / (A000034 n ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046646.P8213485813897761229

namespace A046646

/-- `record[A116637(n)/A000034(n)²]` -/
def P8213485813897761229.Spec : Prop :=
  ∀ n, P8213485813897761229.a n = (A046646 (n + 1) : ℚ)

end A046646

/-! ## A046646.P13970822079754586423

`A394978(n+1)-A121446(n+1)`
-/

namespace A046646.P13970822079754586423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394978 (n + 1) - A121446 (n + 1)

end

end A046646.P13970822079754586423

namespace A046646

/-- `A394978(n+1)-A121446(n+1)` -/
def P13970822079754586423.Spec : Prop :=
  ∀ n, P13970822079754586423.a n = A046646 (n + 1)

end A046646

/-! ## A046646.P4850300188977682562

`A001764(n)*A020639(A004277(n))`
-/

namespace A046646.P4850300188977682562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n * A020639 (A004277 n).toNat

end

end A046646.P4850300188977682562

namespace A046646

/-- `A001764(n)*A020639(A004277(n))` -/
def P4850300188977682562.Spec : Prop :=
  ∀ n, P4850300188977682562.a n = A046646 (n + 1)

end A046646

/-!
# A046647: Number of certain rooted planar maps.

The programs for A046647, there is no canonical definition to state claims against.
-/

/-! ## A046647.P601622707504823566

`A091599(∑[1+n]+2)`
-/

namespace A046647.P601622707504823566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091599 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A046647.P601622707504823566

/-! ## A046647.P15469507600526826248

`A046651(∑[2+n]-1)`
-/

namespace A046647.P15469507600526826248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046651 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A046647.P15469507600526826248

/-! ## A046647.P14456277288069339993

`record[A091599(A080036(n))]`
-/

namespace A046647.P14456277288069339993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091599 (A080036 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046647.P14456277288069339993

/-! ## A046647.P5871350963333623515

`record[A046651(n)*A129186(n)]`
-/

namespace A046647.P5871350963333623515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046651 n * A129186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046647.P5871350963333623515

/-! ## A046647.P13494642697797798756

`record[A046651(A219158(n+3)+n)]`
-/

namespace A046647.P13494642697797798756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046651 (A219158 (n + 3) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046647.P13494642697797798756

/-! ## A046647.P13637490564017535644

`record[A046651(A114327(n)+A080036(n))]`
-/

namespace A046647.P13637490564017535644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046651 (A114327 n + A080036 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046647.P13637490564017535644

/-!
# A046649: a(n) is the number of nonseparable planar maps with 2*n+1 edges and a fixed outer face of 4 edges which are invariant under a rotation of a 1/2 turn. (Column 2 of A091665.)

The programs for A046649, the canonical program `A046649.P13478364121446209016` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046649 has offset 2).

The definition of A046649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046649.P13478364121446209016

`4*(7*(n+2)-11)*(3*(n+2)-5)!/(n!*(2*(n+2)-1)!)`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046649

/-- `4*(7*(n+2)-11)*(3*(n+2)-5)!/(n!*(2*(n+2)-1)!)` -/
def P13478364121446209016.Spec : Prop :=
  ∀ n, P13478364121446209016.a n = (A046649 (n + 2) : ℚ)

end A046649

/-! ## A046649.P14538953067150303340

`2*A093951(Δ[n²])`
-/

namespace A046649.P14538953067150303340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A093951 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A046649.P14538953067150303340

namespace A046649

/-- `2*A093951(Δ[n²])` -/
def P14538953067150303340.Spec : Prop :=
  ∀ n, P14538953067150303340.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P12243415677246585105

`A091665(2+∑[n+1])`
-/

namespace A046649.P12243415677246585105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091665 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A046649.P12243415677246585105

namespace A046649

/-- `A091665(2+∑[n+1])` -/
def P12243415677246585105.Spec : Prop :=
  ∀ n, P12243415677246585105.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P4219305882558915487

`A046652(∑[n+2]-1)`
-/

namespace A046649.P4219305882558915487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046652 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A046649.P4219305882558915487

namespace A046649

/-- `A046652(∑[n+2]-1)` -/
def P4219305882558915487.Spec : Prop :=
  ∀ n, P4219305882558915487.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P196479820623585598

`record[A046652(A099375(n)+n)]`
-/

namespace A046649.P196479820623585598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046652 (A099375 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046649.P196479820623585598

namespace A046649

/-- `record[A046652(A099375(n)+n)]` -/
def P196479820623585598.Spec : Prop :=
  ∀ n, P196479820623585598.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P11759434952391219812

`2*(A102893(n+1)+A001764(n+1))`
-/

namespace A046649.P11759434952391219812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A102893 (n + 1) + A001764 (n + 1))

end

end A046649.P11759434952391219812

namespace A046649

/-- `2*(A102893(n+1)+A001764(n+1))` -/
def P11759434952391219812.Spec : Prop :=
  ∀ n, P11759434952391219812.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P1420528808963232928

`A084081(2*n)+A047750(2*n+1)`
-/

namespace A046649.P1420528808963232928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084081 (2 * n) + A047750 (2 * n + 1)

end

end A046649.P1420528808963232928

namespace A046649

/-- `A084081(2*n)+A047750(2*n+1)` -/
def P1420528808963232928.Spec : Prop :=
  ∀ n, P1420528808963232928.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P13405691033990521065

`A093951(2*n+1)+A093951(2*n+1)`
-/

namespace A046649.P13405691033990521065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093951 (2 * n + 1) + A093951 (2 * n + 1)

end

end A046649.P13405691033990521065

namespace A046649

/-- `A093951(2*n+1)+A093951(2*n+1)` -/
def P13405691033990521065.Spec : Prop :=
  ∀ n, P13405691033990521065.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P8809232879683804914

`2*(A046646(n+2)-A047749(2*n+1))`
-/

namespace A046649.P8809232879683804914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A046646 (n + 2) - A047749 (2 * n + 1))

end

end A046649.P8809232879683804914

namespace A046649

/-- `2*(A046646(n+2)-A047749(2*n+1))` -/
def P8809232879683804914.Spec : Prop :=
  ∀ n, P8809232879683804914.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P14836212795150027526

`2*A046646(n+2)-A116637(2*n+1)`
-/

namespace A046649.P14836212795150027526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046646 (n + 2) - A116637 (2 * n + 1)

end

end A046649.P14836212795150027526

namespace A046649

/-- `2*A046646(n+2)-A116637(2*n+1)` -/
def P14836212795150027526.Spec : Prop :=
  ∀ n, P14836212795150027526.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P7387867148188251422

`2*(A084081(2*n)+A047749(2*n+1))`
-/

namespace A046649.P7387867148188251422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A084081 (2 * n) + A047749 (2 * n + 1))

end

end A046649.P7387867148188251422

namespace A046649

/-- `2*(A084081(2*n)+A047749(2*n+1))` -/
def P7387867148188251422.Spec : Prop :=
  ∀ n, P7387867148188251422.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P7051174351899728585

`2*(A134565(2*n+1)+A084081(2*n))`
-/

namespace A046649.P7051174351899728585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A134565 (2 * n + 1) + A084081 (2 * n))

end

end A046649.P7051174351899728585

namespace A046649

/-- `2*(A134565(2*n+1)+A084081(2*n))` -/
def P7051174351899728585.Spec : Prop :=
  ∀ n, P7051174351899728585.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P5690452481341235131

`2*(A047750(2*n+1)-A047749(2*n+1))`
-/

namespace A046649.P5690452481341235131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047750 (2 * n + 1) - A047749 (2 * n + 1))

end

end A046649.P5690452481341235131

namespace A046649

/-- `2*(A047750(2*n+1)-A047749(2*n+1))` -/
def P5690452481341235131.Spec : Prop :=
  ∀ n, P5690452481341235131.a n = A046649 (n + 2)

end A046649

/-! ## A046649.P1401802105196244509

`2*A047750(2*n+1)-A116637(2*n+1)`
-/

namespace A046649.P1401802105196244509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047750 (2 * n + 1) - A116637 (2 * n + 1)

end

end A046649.P1401802105196244509

namespace A046649

/-- `2*A047750(2*n+1)-A116637(2*n+1)` -/
def P1401802105196244509.Spec : Prop :=
  ∀ n, P1401802105196244509.a n = A046649 (n + 2)

end A046649

/-!
# A046650: Number of sensed nonseparable (2-connected) planar maps with n edges and a distinguished face of size 2.

The programs for A046650, there is no canonical definition to state claims against.
-/

/-! ## A046650.P8563143568723412893

`A046653(1+∑[n+1])`
-/

namespace A046650.P8563143568723412893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046653 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A046650.P8563143568723412893

/-! ## A046650.P17879738811157268029

`A005843(A005034(n))-char[n!-1]`
-/

namespace A046650.P17879738811157268029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A005034 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A046650.P17879738811157268029

/-! ## A046650.P541506905833414966

`A005843(A005034(n))-A079680(n)`
-/

namespace A046650.P541506905833414966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A005034 n).toNat - A079680 n

end

end A046650.P541506905833414966

/-! ## A046650.P9589336171622754862

`A005843(A005034(n))-char[A125654(n)-n]`
-/

namespace A046650.P9589336171622754862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125654 n - (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A005034 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A046650.P9589336171622754862

/-!
# A046651: Triangle of rooted planar maps.

The programs for A046651, there is no canonical definition to state claims against.
-/

/-! ## A046651.P12972385340477764392

`A091599(∑[char[∑[n]]]²-n)`
-/

namespace A046651.P12972385340477764392
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091599 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A046651.P12972385340477764392

/-! ## A046651.P5245656760985616783

`A117923(A089231(n+1))`
-/

namespace A046651.P5245656760985616783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117923 (A089231 (n + 1)).toNat

end

end A046651.P5245656760985616783

/-!
# A046652: Triangle of rooted planar maps, read by rows.

The programs for A046652, there is no canonical definition to state claims against.
-/

/-! ## A046652.P3445286884087604700

`A091665(row(n)*(row(n)+3)/2-col(n)+1)`
-/

namespace A046652.P3445286884087604700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091665 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 1)).toNat

end

end A046652.P3445286884087604700

/-!
# A046654: Nearest integer to Sum_{k=1..n} log(k) = log(n!).

The programs for A046654, the canonical program `A046654.P10948764106419522232` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046654 has offset 0).

The definition of A046654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046654.P10948764106419522232

`round(log(n!))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046654

/-- `round(log(n!))` -/
def P10948764106419522232.Spec : Prop :=
  ∀ n, P10948764106419522232.a n = A046654 n

theorem P10948764106419522232.correct : P10948764106419522232.Spec := by
  intro n
  simp only [A046654]

end A046654

/-! ## A046654.P8551122962534706008

`round(∑[log(n+1)]-log(n+1))`
-/

namespace A046654.P8551122962534706008
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (n + 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j - Real.log (n + 1 : ℝ))

end

end A046654.P8551122962534706008

namespace A046654

/-- `round(∑[log(n+1)]-log(n+1))` -/
def P8551122962534706008.Spec : Prop :=
  ∀ n, P8551122962534706008.a n = A046654 n

end A046654

/-! ## A046654.P16535795689989997545

`ceil(log(n!/ϕ))`
-/

namespace A046654.P16535795689989997545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((Nat.factorial n : ℝ) / Real.goldenRatio)⌉

end

end A046654.P16535795689989997545

namespace A046654

/-- `ceil(log(n!/ϕ))` -/
def P16535795689989997545.Spec : Prop :=
  ∀ n, P16535795689989997545.a n = A046654 n

end A046654

/-! ## A046654.P11690031883378480957

`floor(log(A130905(n)))`
-/

namespace A046654.P11690031883378480957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A130905 n : ℝ)⌋

end

end A046654.P11690031883378480957

namespace A046654

/-- `floor(log(A130905(n)))` -/
def P11690031883378480957.Spec : Prop :=
  ∀ n, P11690031883378480957.a n = A046654 n

end A046654

/-! ## A046654.P2430224840739714417

`floor(log(A395025(n)))`
-/

namespace A046654.P2430224840739714417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A395025 n : ℝ)⌋

end

end A046654.P2430224840739714417

namespace A046654

/-- `floor(log(A395025(n)))` -/
def P2430224840739714417.Spec : Prop :=
  ∀ n, P2430224840739714417.a n = A046654 n

end A046654

/-! ## A046654.P14874748356674611807

`ceil(log(A000142(n)/ϕ))`
-/

namespace A046654.P14874748356674611807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log ((A000142 n : ℝ) / Real.goldenRatio)⌉

end

end A046654.P14874748356674611807

namespace A046654

/-- `ceil(log(A000142(n)/ϕ))` -/
def P14874748356674611807.Spec : Prop :=
  ∀ n, P14874748356674611807.a n = A046654 n

end A046654

/-!
# A046655: Numbers whose sum of the squares of divisors is also a square number.

The programs for A046655, there is no canonical definition to state claims against.
-/

/-! ## A046655.P15884639463811398141

`sqrt(A232554(n+1))`
-/

namespace A046655.P15884639463811398141
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A232554 (n + 1) : ℝ)

end

end A046655.P15884639463811398141

/-! ## A046655.P12847618176938940456

`root(A232554(C(gcd(2, n), 3)+n+1), 2)`
-/

namespace A046655.P12847618176938940456
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A232554 (Nat.choose (Nat.gcd 2 n) 3 + n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A046655.P12847618176938940456

/-! ## A046655.P12724501537511897297

`root(A232554(n+1), A040000(n))`
-/

namespace A046655.P12724501537511897297
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A232554 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A046655.P12724501537511897297

/-! ## A046655.P14066570630176100858

`root(A232554(n+1), A000032(C(2, n+2)))`
-/

namespace A046655.P14066570630176100858
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A232554 (n + 1) : ℝ) ^ (1 / (A000032 (Nat.choose 2 (n + 2)) : ℝ))

end

end A046655.P14066570630176100858

/-!
# A046656: Square roots of sums of squares of divisors in A046655.

The programs for A046656, there is no canonical definition to state claims against.
-/

/-! ## A046656.P4288027750976991983

`sqrt(A001157(A046655(n+1)))`
-/

namespace A046656.P4288027750976991983
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001157 (A046655 (n + 1)).toNat : ℝ)

end

end A046656.P4288027750976991983

/-! ## A046656.P8153381318202983644

`root(∑{d}[A046655(2*n+1-n), #²], 2)`
-/

namespace A046656.P8153381318202983644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046655 ((2 * n : ℤ) + (1 - (n : ℤ))).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2 : ℕ) : ℝ) ^ (1 / (2 : ℝ))

end

end A046656.P8153381318202983644

/-! ## A046656.P11353534743999887137

`∑{d}[A046655(n+1), #²]^(A057427(n)/2)`
-/

namespace A046656.P11353534743999887137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046655 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d ^ 2 : ℕ) : ℝ) ^ ((A057427 n : ℚ) / 2 : ℝ)

end

end A046656.P11353534743999887137

/-!
# A046657: a(n) = A002088(n)/2.

The programs for A046657, the canonical program `A046657.P7830311371866937394` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046657 has offset 2).

The definition of A046657 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046657.P7830311371866937394

`A002088(n+2)/2`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A046657

/-- `A002088(n+2)/2` -/
def P7830311371866937394.Spec : Prop :=
  ∀ n, P7830311371866937394.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P2226860433209997883

`∑[A023022(2+n)]`
-/

namespace A046657.P2226860433209997883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P2226860433209997883

namespace A046657

/-- `∑[A023022(2+n)]` -/
def P2226860433209997883.Spec : Prop :=
  ∀ n, P2226860433209997883.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P16460247922003545667

`A140466(n+2)/8`
-/

namespace A046657.P16460247922003545667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140466 (n + 2) : ℚ) / 8

end

end A046657.P16460247922003545667

namespace A046657

/-- `A140466(n+2)/8` -/
def P16460247922003545667.Spec : Prop :=
  ∀ n, P16460247922003545667.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P2719779270284857806

`floor(A005728(n+2)/2)`
-/

namespace A046657.P2719779270284857806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005728 (n + 2) : ℚ) / 2⌋

end

end A046657.P2719779270284857806

namespace A046657

/-- `floor(A005728(n+2)/2)` -/
def P2719779270284857806.Spec : Prop :=
  ∀ n, P2719779270284857806.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P5200872457209153040

`round(A018805(n+2)/4)`
-/

namespace A046657.P5200872457209153040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A018805 (n + 2) : ℚ) / 4)

end

end A046657.P5200872457209153040

namespace A046657

/-- `round(A018805(n+2)/4)` -/
def P5200872457209153040.Spec : Prop :=
  ∀ n, P5200872457209153040.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P905351516132946618

`∑[ceil(A000010(n+2)/2)]`
-/

namespace A046657.P905351516132946618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000010 (n + 2) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P905351516132946618

namespace A046657

/-- `∑[ceil(A000010(n+2)/2)]` -/
def P905351516132946618.Spec : Prop :=
  ∀ n, P905351516132946618.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P12129458230282060345

`(∑[A000010(lcm(2, n+2))]+1)/2`
-/

namespace A046657.P12129458230282060345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Nat.lcm 2 (n + 2))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A046657.P12129458230282060345

namespace A046657

/-- `(∑[A000010(lcm(2, n+2))]+1)/2` -/
def P12129458230282060345.Spec : Prop :=
  ∀ n, P12129458230282060345.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P2445263481059410706

`a(n-1)+A000010(C(n+2, n+1))/2` with `a(0)=1`
-/

namespace A046657.P2445263481059410706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A000010 (Nat.choose (n + 2) (n + 1)) : ℚ) / 2

end

end A046657.P2445263481059410706

namespace A046657

/-- `a(n-1)+A000010(C(n+2, n+1))/2` -/
def P2445263481059410706.Spec : Prop :=
  ∀ n, P2445263481059410706.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P10143354274017076419

`∑[A004525(A000010(n+2))]`
-/

namespace A046657.P10143354274017076419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A000010 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P10143354274017076419

namespace A046657

/-- `∑[A004525(A000010(n+2))]` -/
def P10143354274017076419.Spec : Prop :=
  ∀ n, P10143354274017076419.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P4444811362632357938

`∑[A004526(A000010(n+2)+1)]`
-/

namespace A046657.P4444811362632357938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A000010 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P4444811362632357938

namespace A046657

/-- `∑[A004526(A000010(n+2)+1)]` -/
def P4444811362632357938.Spec : Prop :=
  ∀ n, P4444811362632357938.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P15654701386283019973

`∑[A057979(A000010(n+2)+1)]`
-/

namespace A046657.P15654701386283019973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A000010 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P15654701386283019973

namespace A046657

/-- `∑[A057979(A000010(n+2)+1)]` -/
def P15654701386283019973.Spec : Prop :=
  ∀ n, P15654701386283019973.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P8994191033097881305

`∑[A101279(A000010(n+2)+1)]`
-/

namespace A046657.P8994191033097881305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101279 (A000010 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P8994191033097881305

namespace A046657

/-- `∑[A101279(A000010(n+2)+1)]` -/
def P8994191033097881305.Spec : Prop :=
  ∀ n, P8994191033097881305.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P11813974339750354636

`∑[A123108(A000010(n+2)+1)]`
-/

namespace A046657.P11813974339750354636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A000010 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P11813974339750354636

namespace A046657

/-- `∑[A123108(A000010(n+2)+1)]` -/
def P11813974339750354636.Spec : Prop :=
  ∀ n, P11813974339750354636.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P16680009302646256596

`∑[A008619(A000010(n+2)-1)]`
-/

namespace A046657.P16680009302646256596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A000010 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P16680009302646256596

namespace A046657

/-- `∑[A008619(A000010(n+2)-1)]` -/
def P16680009302646256596.Spec : Prop :=
  ∀ n, P16680009302646256596.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P1113463868946125147

`∑[A000010(n+2)/A040000(n)]`
-/

namespace A046657.P1113463868946125147
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 2) : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P1113463868946125147

namespace A046657

/-- `∑[A000010(n+2)/A040000(n)]` -/
def P1113463868946125147.Spec : Prop :=
  ∀ n, P1113463868946125147.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P8497771549361734651

`∑[A000010(n+2)/A040001(2*n)]`
-/

namespace A046657.P8497771549361734651
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 2) : ℚ) / (A040001 (2 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046657.P8497771549361734651

namespace A046657

/-- `∑[A000010(n+2)/A040001(2*n)]` -/
def P8497771549361734651.Spec : Prop :=
  ∀ n, P8497771549361734651.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P4719544545483511680

`(∑[A000010(n+1)]+A000010(n+2))/2`
-/

namespace A046657.P4719544545483511680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + A000010 (n + 2) : ℤ) : ℚ) / 2

end

end A046657.P4719544545483511680

namespace A046657

/-- `(∑[A000010(n+1)]+A000010(n+2))/2` -/
def P4719544545483511680.Spec : Prop :=
  ∀ n, P4719544545483511680.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P13205024743350852941

`A049806(n+2)-1`
-/

namespace A046657.P13205024743350852941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049806 (n + 2) - 1

end

end A046657.P13205024743350852941

namespace A046657

/-- `A049806(n+2)-1` -/
def P13205024743350852941.Spec : Prop :=
  ∀ n, P13205024743350852941.a n = A046657 (n + 2)

end A046657

/-! ## A046657.P3440070848930264557

`A092249(n+2)/2`
-/

namespace A046657.P3440070848930264557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092249 (n + 2) : ℚ) / 2

end

end A046657.P3440070848930264557

namespace A046657

/-- `A092249(n+2)/2` -/
def P3440070848930264557.Spec : Prop :=
  ∀ n, P3440070848930264557.a n = (A046657 (n + 2) : ℚ)

end A046657

/-! ## A046657.P4910228081824462472

`round(A015614(n+2)/2)`
-/

namespace A046657.P4910228081824462472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A015614 (n + 2) : ℚ) / 2)

end

end A046657.P4910228081824462472

namespace A046657

/-- `round(A015614(n+2)/2)` -/
def P4910228081824462472.Spec : Prop :=
  ∀ n, P4910228081824462472.a n = A046657 (n + 2)

end A046657

/-!
# A046658: Triangle related to A001700 and A000302 (powers of 4).

The programs for A046658, there is no canonical definition to state claims against.
-/

/-! ## A046658.P16292941263368969358

`2*A046521(n)-A046527(n)`
-/

namespace A046658.P16292941263368969358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046521 n - A046527 n

end

end A046658.P16292941263368969358

/-! ## A046658.P15078957215751106874

`A004277(A046521(n))-A046527(n)`
-/

namespace A046658.P15078957215751106874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A046521 n).toNat - A046527 n

end

end A046658.P15078957215751106874

/-!
# A046659: Numbers whose sum of divisors and sum of cubes of divisors are relatively prime.

The programs for A046659, there is no canonical definition to state claims against.
-/

/-! ## A046659.P16491450579167922898

`∩[A046683(n+1), A155570(n+1)]`
-/

namespace A046659.P16491450579167922898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155570 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P16491450579167922898

/-! ## A046659.P5778486109119548580

`∩[A005241(n+1), A046683(n+1)]`
-/

namespace A046659.P5778486109119548580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005241 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P5778486109119548580

/-! ## A046659.P5812962084001906793

`∩[A034706(n+1), A046683(n+1)]`
-/

namespace A046659.P5812962084001906793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P5812962084001906793

/-! ## A046659.P2296032108964670721

`∩[A046683(n+1), A155566(n+1)]`
-/

namespace A046659.P2296032108964670721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155566 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P2296032108964670721

/-! ## A046659.P3192924795299142631

`∩[A046683(n+1), A256173(n+1)]`
-/

namespace A046659.P3192924795299142631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256173 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P3192924795299142631

/-! ## A046659.P9324411520809362372

`∩[A046683(n+1), A140612(n+1)]`
-/

namespace A046659.P9324411520809362372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P9324411520809362372

/-! ## A046659.P4020834263452525893

`∩[A046683(n+1), A155567(n+1)]`
-/

namespace A046659.P4020834263452525893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P4020834263452525893

/-! ## A046659.P587682049609827078

`∩[A046683(n+1), A067801(n+1)]`
-/

namespace A046659.P587682049609827078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P587682049609827078

/-! ## A046659.P15331992600757233960

`∩[A046683(n+1), A155563(n+1)]`
-/

namespace A046659.P15331992600757233960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155563 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P15331992600757233960

/-! ## A046659.P17918938060140116698

`∩[A046683(n+1), A155569(n+1)]`
-/

namespace A046659.P17918938060140116698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P17918938060140116698

/-! ## A046659.P5247399988224126877

`∩[A046683(n+1), A155568(n+1)]`
-/

namespace A046659.P5247399988224126877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155568 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P5247399988224126877

/-! ## A046659.P4654967204013739421

`∩[A046683(n+1), A328223(n+1)]`
-/

namespace A046659.P4654967204013739421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P4654967204013739421

/-! ## A046659.P18429565245999154917

`∩[A046683(n+1), A155565(n+1)]`
-/

namespace A046659.P18429565245999154917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155565 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P18429565245999154917

/-! ## A046659.P13765771862048817581

`∩[A046683(n+1), A334832(n+1)]`
-/

namespace A046659.P13765771862048817581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334832 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P13765771862048817581

/-! ## A046659.P3876296481386406652

`∩[A046683(n+1), A066213(n+1)]`
-/

namespace A046659.P3876296481386406652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046683 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066213 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046659.P3876296481386406652

/-!
# A046660: Excess of n = number of prime divisors (with multiplicity) - number of prime divisors (without multiplicity).

The programs for A046660, the canonical program `A046660.P3614759855976580945` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046660 has offset 1).

The definition of A046660 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046660.P9809800693018007801

`A001222(A003557(n+1))`
-/

namespace A046660.P9809800693018007801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A003557 (n + 1)).toNat

end

end A046660.P9809800693018007801

namespace A046660

/-- `A001222(A003557(n+1))` -/
def P9809800693018007801.Spec : Prop :=
  ∀ n, P9809800693018007801.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P3614759855976580945

`A001222(n+1)-A001221(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046660

/-- `A001222(n+1)-A001221(n+1)` -/
def P3614759855976580945.Spec : Prop :=
  ∀ n, P3614759855976580945.a n = A046660 (n + 1)

theorem P3614759855976580945.correct : P3614759855976580945.Spec := by
  intro n
  simp only [A046660, Nat.add_sub_cancel]

end A046660

/-! ## A046660.P1785556007550337681

`A275812(n+1)-A056170(n+1)`
-/

namespace A046660.P1785556007550337681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275812 (n + 1) - A056170 (n + 1)

end

end A046660.P1785556007550337681

namespace A046660

/-- `A275812(n+1)-A056170(n+1)` -/
def P1785556007550337681.Spec : Prop :=
  ∀ n, P1785556007550337681.a n = A046660 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1785556007550337681.correct : P1785556007550337681.Spec := by
  intro n
  simp only [A046660, Nat.add_sub_cancel, A046660.P1785556007550337681.a, A046660.P3614759855976580945.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A056170, A056170.P910878729848546389.a, A275812, A275812.P13506188268199266465.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046660

/-! ## A046660.P9771491776812694744

`∑{e}[1+n, #-1]`
-/

namespace A046660.P9771491776812694744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1)

end

end A046660.P9771491776812694744

namespace A046660

/-- `∑{e}[1+n, #-1]` -/
def P9771491776812694744.Spec : Prop :=
  ∀ n, P9771491776812694744.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P4316494250629145571

`abs(∑{e}[xor(n, -1), #-1])`
-/

namespace A046660.P4316494250629145571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)|

end

end A046660.P4316494250629145571

namespace A046660

/-- `abs(∑{e}[xor(n, -1), #-1])` -/
def P4316494250629145571.Spec : Prop :=
  ∀ n, P4316494250629145571.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P13017687423308156313

`log2(∏{e}[n+1, 2^(#-1)])`
-/

namespace A046660.P13017687423308156313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ p ∈ Nat.primeFactors (f1 n), (2 : ℚ) ^ ((Nat.factorization (f1 n) p : ℤ) - 1 : ℤ) : ℚ) : ℝ)

end

end A046660.P13017687423308156313

namespace A046660

/-- `log2(∏{e}[n+1, 2^(#-1)])` -/
def P13017687423308156313.Spec : Prop :=
  ∀ n, P13017687423308156313.a n = (A046660 (n + 1) : ℝ)

end A046660

/-! ## A046660.P13877848712855810292

`∑{p}[n+1, val(n+1, #)-1]`
-/

namespace A046660.P13877848712855810292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ((SequenceMachineLib.valuation (n + 1) p : ℤ) - 1)

end

end A046660.P13877848712855810292

namespace A046660

/-- `∑{p}[n+1, val(n+1, #)-1]` -/
def P13877848712855810292.Spec : Prop :=
  ∀ n, P13877848712855810292.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P1451566575014651250

`∑{e}[n+1, #+n]%(n+1)`
-/

namespace A046660.P1451566575014651250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + n)) % (n + 1)

end

end A046660.P1451566575014651250

namespace A046660

/-- `∑{e}[n+1, #+n]%(n+1)` -/
def P1451566575014651250.Spec : Prop :=
  ∀ n, (P1451566575014651250.a n : ℤ) = A046660 (n + 1)

end A046660

/-! ## A046660.P12731548522105529671

`∑{p}[n+1, val((n+1)/#, #)]`
-/

namespace A046660.P12731548522105529671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (p : ℚ))).toNat p

end

end A046660.P12731548522105529671

namespace A046660

/-- `∑{p}[n+1, val((n+1)/#, #)]` -/
def P12731548522105529671.Spec : Prop :=
  ∀ n, (P12731548522105529671.a n : ℤ) = A046660 (n + 1)

end A046660

/-! ## A046660.P13248465973118176590

`abs(∑{e}[2*n-(n-1), 1-#])`
-/

namespace A046660.P13248465973118176590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - (Nat.factorization (f1 n).natAbs p : ℤ))|

end

end A046660.P13248465973118176590

namespace A046660

/-- `abs(∑{e}[2*n-(n-1), 1-#])` -/
def P13248465973118176590.Spec : Prop :=
  ∀ n, P13248465973118176590.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P11801640452783027363

`-∑{e}[2*n-(n-1), 1-#]`
-/

namespace A046660.P11801640452783027363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - (Nat.factorization (f1 n).natAbs p : ℤ)))

end

end A046660.P11801640452783027363

namespace A046660

/-- `-∑{e}[2*n-(n-1), 1-#]` -/
def P11801640452783027363.Spec : Prop :=
  ∀ n, P11801640452783027363.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P13296972830955228862

`log2(A162510(n+1))`
-/

namespace A046660.P13296972830955228862
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A162510 (n + 1) : ℝ)

end

end A046660.P13296972830955228862

namespace A046660

/-- `log2(A162510(n+1))` -/
def P13296972830955228862.Spec : Prop :=
  ∀ n, P13296972830955228862.a n = (A046660 (n + 1) : ℝ)

end A046660

/-! ## A046660.P6375298500132441114

`log2(abs(A162512(n+1)))`
-/

namespace A046660.P6375298500132441114
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (|A162512 (n + 1)| : ℝ)

end

end A046660.P6375298500132441114

namespace A046660

/-- `log2(abs(A162512(n+1)))` -/
def P6375298500132441114.Spec : Prop :=
  ∀ n, P6375298500132441114.a n = (A046660 (n + 1) : ℝ)

end A046660

/-! ## A046660.P6249721721175085059

`∑{d}[n+1, A268340(#)]`
-/

namespace A046660.P6249721721175085059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A268340 d

end

end A046660.P6249721721175085059

namespace A046660

/-- `∑{d}[n+1, A268340(#)]` -/
def P6249721721175085059.Spec : Prop :=
  ∀ n, P6249721721175085059.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P11318713859165363622

`A001222(∏{e}[n+1, 2^(#-1)])`
-/

namespace A046660.P11318713859165363622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (2 : ℚ) ^ ((Nat.factorization (f1 n) p : ℤ) - 1 : ℤ))).toNat

end

end A046660.P11318713859165363622

namespace A046660

/-- `A001222(∏{e}[n+1, 2^(#-1)])` -/
def P11318713859165363622.Spec : Prop :=
  ∀ n, P11318713859165363622.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P16304538008888307979

`A062977(A124508(n+1))`
-/

namespace A046660.P16304538008888307979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062977 (A124508 (n + 1)).toNat

end

end A046660.P16304538008888307979

namespace A046660

/-- `A062977(A124508(n+1))` -/
def P16304538008888307979.Spec : Prop :=
  ∀ n, P16304538008888307979.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P10854649524636369999

`A324192(A097272(n+1))`
-/

namespace A046660.P10854649524636369999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324192 (A097272 (n + 1)).toNat

end

end A046660.P10854649524636369999

namespace A046660

/-- `A324192(A097272(n+1))` -/
def P10854649524636369999.Spec : Prop :=
  ∀ n, P10854649524636369999.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P2654110975336004717

`A375136(n+1)+A057428(n)`
-/

namespace A046660.P2654110975336004717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375136 (n + 1) + A057428 n

end

end A046660.P2654110975336004717

namespace A046660

/-- `A375136(n+1)+A057428(n)` -/
def P2654110975336004717.Spec : Prop :=
  ∀ n, P2654110975336004717.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P9101786520330550919

`A375136(n+1)-A057427(n)`
-/

namespace A046660.P9101786520330550919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375136 (n + 1) - A057427 n

end

end A046660.P9101786520330550919

namespace A046660

/-- `A375136(n+1)-A057427(n)` -/
def P9101786520330550919.Spec : Prop :=
  ∀ n, P9101786520330550919.a n = A046660 (n + 1)

end A046660

/-! ## A046660.P167934173359992349

`A033273(n+1)-A081707(n+1)`
-/

namespace A046660.P167934173359992349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1) - A081707 (n + 1)

end

end A046660.P167934173359992349

namespace A046660

/-- `A033273(n+1)-A081707(n+1)` -/
def P167934173359992349.Spec : Prop :=
  ∀ n, P167934173359992349.a n = A046660 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P167934173359992349.correct : P167934173359992349.Spec := by
  intro n
  simp only [A046660, Nat.add_sub_cancel, A046660.P167934173359992349.a, A046660.P3614759855976580945.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A033273, A033273.P18420659424697249895.a, A081707, A081707.P11488317504414789232.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046660

/-!
# A046661: Number of n-step self-avoiding walks on the square lattice with first step specified.

The programs for A046661, there is no canonical definition to state claims against.
-/

/-! ## A046661.P8436479833439433237

`A002900(n+1)/2`
-/

namespace A046661.P8436479833439433237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002900 (n + 1) : ℚ) / 2

end

end A046661.P8436479833439433237

/-! ## A046661.P13606961988618942550

`A001411(n+1)/4`
-/

namespace A046661.P13606961988618942550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001411 (n + 1) : ℚ) / 4

end

end A046661.P13606961988618942550

/-! ## A046661.P14425366559247838434

`Δ[∑[A001411(n)]/4]`
-/

namespace A046661.P14425366559247838434
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001411 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A046661.P14425366559247838434

/-! ## A046661.P17470125572655517775

`record[A002900(A263274(n))/2]`
-/

namespace A046661.P17470125572655517775
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002900 (A263274 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046661.P17470125572655517775

/-! ## A046661.P8309315446948647619

`record[A001411(A123108(n))/4]`
-/

namespace A046661.P8309315446948647619
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001411 (A123108 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046661.P8309315446948647619

/-!
# A046662: Sum of mistyped version of binomial coefficients.

The programs for A046662, the canonical program `A046662.P6568848257066363644` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046662 has offset 0).

The definition of A046662 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046662.P1465605751746188103

`∑{#}[n, n!*#!/(n-#)!]`
-/

namespace A046662.P1465605751746188103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n * Nat.factorial k : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A046662.P1465605751746188103

namespace A046662

/-- `∑{#}[n, n!*#!/(n-#)!]` -/
def P1465605751746188103.Spec : Prop :=
  ∀ n, P1465605751746188103.a n = (A046662 n : ℚ)

end A046662

/-! ## A046662.P6568848257066363644

`n²*a(n-1)-n*(n-1)*a(n-2)+1` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046662

/-- `n²*a(n-1)-n*(n-1)*a(n-2)+1` -/
def P6568848257066363644.Spec : Prop :=
  ∀ n, P6568848257066363644.a n = A046662 n

theorem P6568848257066363644.correct : P6568848257066363644.Spec := by
  intro n
  simp only [A046662]

end A046662

/-! ## A046662.P17313848740181406021

`∑{#}[n, C(n, #)*#!²]`
-/

namespace A046662.P17313848740181406021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial k ^ 2

end

end A046662.P17313848740181406021

namespace A046662

/-- `∑{#}[n, C(n, #)*#!²]` -/
def P17313848740181406021.Spec : Prop :=
  ∀ n, (P17313848740181406021.a n : ℤ) = A046662 n

end A046662

/-! ## A046662.P8876782359261958656

`∑{#}[n, n!/(n-#)!*#!]`
-/

namespace A046662.P8876782359261958656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ) * (Nat.factorial k : ℚ)

end

end A046662.P8876782359261958656

namespace A046662

/-- `∑{#}[n, n!/(n-#)!*#!]` -/
def P8876782359261958656.Spec : Prop :=
  ∀ n, P8876782359261958656.a n = (A046662 n : ℚ)

end A046662

/-! ## A046662.P3995334043389526072

`n*((1-n)*a(n-2)+n*a(n-1))+1` with `a(0)=1, a(1)=2`
-/

namespace A046662.P3995334043389526072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) * ((1 - (n : ℤ)) * a (n - 2) + (n : ℤ) * a (n - 1)) + 1

end

end A046662.P3995334043389526072

namespace A046662

/-- `n*((1-n)*a(n-2)+n*a(n-1))+1` -/
def P3995334043389526072.Spec : Prop :=
  ∀ n, P3995334043389526072.a n = A046662 n

end A046662

/-!
# A046665: Largest prime divisor of n - smallest prime divisor of n (a(1)=0).

The programs for A046665, the canonical program `A046665.P1080562192971006030` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046665 has offset 1).

The definition of A046665 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046665.P1080562192971006030

`A006530(n+1)-A020639(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046665

/-- `A006530(n+1)-A020639(n+1)` -/
def P1080562192971006030.Spec : Prop :=
  ∀ n, P1080562192971006030.a n = A046665 (n + 1)

theorem P1080562192971006030.correct : P1080562192971006030.Spec := by
  intro n
  simp only [A046665, Nat.add_sub_cancel]

end A046665

/-! ## A046665.P11174732244968648856

`A100574(∏{p}[1+n, #])`
-/

namespace A046665.P11174732244968648856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100574 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A046665.P11174732244968648856

namespace A046665

/-- `A100574(∏{p}[1+n, #])` -/
def P11174732244968648856.Spec : Prop :=
  ∀ n, P11174732244968648856.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P6671925857338692232

`A049087(A088835(n+1))`
-/

namespace A046665.P6671925857338692232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049087 (A088835 (n + 1)).toNat

end

end A046665.P6671925857338692232

namespace A046665

/-- `A049087(A088835(n+1))` -/
def P6671925857338692232.Spec : Prop :=
  ∀ n, P6671925857338692232.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P10652634802118804319

`A115013(A322590(n+1))`
-/

namespace A046665.P10652634802118804319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115013 (A322590 (n + 1)).toNat

end

end A046665.P10652634802118804319

namespace A046665

/-- `A115013(A322590(n+1))` -/
def P10652634802118804319.Spec : Prop :=
  ∀ n, P10652634802118804319.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P16349827571599894754

`A081303(n+1)+A020639(n+1)`
-/

namespace A046665.P16349827571599894754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081303 (n + 1) + A020639 (n + 1)

end

end A046665.P16349827571599894754

namespace A046665

/-- `A081303(n+1)+A020639(n+1)` -/
def P16349827571599894754.Spec : Prop :=
  ∀ n, P16349827571599894754.a n = A046665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16349827571599894754.correct : P16349827571599894754.Spec := by
  intro n
  simp only [A046665, Nat.add_sub_cancel, A046665.P16349827571599894754.a, A046665.P1080562192971006030.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A081303, A081303.P11212155109171024427.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046665

/-! ## A046665.P17580898119999201419

`A070777(n+1)-A057237(n+1)`
-/

namespace A046665.P17580898119999201419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070777 (n + 1) - A057237 (n + 1)

end

end A046665.P17580898119999201419

namespace A046665

/-- `A070777(n+1)-A057237(n+1)` -/
def P17580898119999201419.Spec : Prop :=
  ∀ n, P17580898119999201419.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P15095050045947858110

`A070229(n+1)-A061228(n+1)`
-/

namespace A046665.P15095050045947858110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070229 (n + 1) - A061228 (n + 1)

end

end A046665.P15095050045947858110

namespace A046665

/-- `A070229(n+1)-A061228(n+1)` -/
def P15095050045947858110.Spec : Prop :=
  ∀ n, P15095050045947858110.a n = A046665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15095050045947858110.correct : P15095050045947858110.Spec := by
  intro n
  simp only [A046665, Nat.add_sub_cancel, A046665.P15095050045947858110.a, A046665.P1080562192971006030.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A061228, A061228.P15642375842617063633.a, A070229, A070229.P11682460205273147938.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046665

/-! ## A046665.P4085570235096240131

`A085392(n+1)-A107286(n+1)`
-/

namespace A046665.P4085570235096240131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (n + 1) - A107286 (n + 1)

end

end A046665.P4085570235096240131

namespace A046665

/-- `A085392(n+1)-A107286(n+1)` -/
def P4085570235096240131.Spec : Prop :=
  ∀ n, P4085570235096240131.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P16557466734112160975

`A073759(n+1)%A006530(n+1)`
-/

namespace A046665.P16557466734112160975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073759 (n + 1)) (A006530 (n + 1))

end

end A046665.P16557466734112160975

namespace A046665

/-- `A073759(n+1)%A006530(n+1)` -/
def P16557466734112160975.Spec : Prop :=
  ∀ n, P16557466734112160975.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P10485330071582942299

`A006530(n+1)-sqrt(A088377(n+1))`
-/

namespace A046665.P10485330071582942299
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℝ) - Real.sqrt (A088377 (n + 1) : ℝ)

end

end A046665.P10485330071582942299

namespace A046665

/-- `A006530(n+1)-sqrt(A088377(n+1))` -/
def P10485330071582942299.Spec : Prop :=
  ∀ n, P10485330071582942299.a n = (A046665 (n + 1) : ℝ)

end A046665

/-! ## A046665.P8281328449190102046

`2*A006530(n+1)-A074320(n+1)`
-/

namespace A046665.P8281328449190102046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006530 (n + 1) - A074320 (n + 1)

end

end A046665.P8281328449190102046

namespace A046665

/-- `2*A006530(n+1)-A074320(n+1)` -/
def P8281328449190102046.Spec : Prop :=
  ∀ n, P8281328449190102046.a n = A046665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8281328449190102046.correct : P8281328449190102046.Spec := by
  intro n
  simp only [A046665, Nat.add_sub_cancel, A046665.P8281328449190102046.a, A046665.P1080562192971006030.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A074320, A074320.P9286289642036818430.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046665

/-! ## A046665.P4087226589125000888

`A074320(n+1)-2*A020639(n+1)`
-/

namespace A046665.P4087226589125000888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074320 (n + 1) - 2 * A020639 (n + 1)

end

end A046665.P4087226589125000888

namespace A046665

/-- `A074320(n+1)-2*A020639(n+1)` -/
def P4087226589125000888.Spec : Prop :=
  ∀ n, P4087226589125000888.a n = A046665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4087226589125000888.correct : P4087226589125000888.Spec := by
  intro n
  simp only [A046665, Nat.add_sub_cancel, A046665.P4087226589125000888.a, A046665.P1080562192971006030.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A074320, A074320.P9286289642036818430.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046665

/-! ## A046665.P17384262669798818164

`A053585(∏{p}[n+1, #])-A020639(n+1)`
-/

namespace A046665.P17384262669798818164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (∏ p ∈ Nat.primeFactors (f1 n), p) - A020639 (n + 1)

end

end A046665.P17384262669798818164

namespace A046665

/-- `A053585(∏{p}[n+1, #])-A020639(n+1)` -/
def P17384262669798818164.Spec : Prop :=
  ∀ n, P17384262669798818164.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P12566198584706488047

`A006530(n+1)-∏{p}[A068794(n+1), #]`
-/

namespace A046665.P12566198584706488047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)

end

end A046665.P12566198584706488047

namespace A046665

/-- `A006530(n+1)-∏{p}[A068794(n+1), #]` -/
def P12566198584706488047.Spec : Prop :=
  ∀ n, P12566198584706488047.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P12285311657427360393

`A006530(n+1)-(n+1)/gcd(n+1, A060681(n+1))`
-/

namespace A046665.P12285311657427360393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006530 (n + 1) : ℚ) - (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A060681 (n + 1)) : ℚ)

end

end A046665.P12285311657427360393

namespace A046665

/-- `A006530(n+1)-(n+1)/gcd(n+1, A060681(n+1))` -/
def P12285311657427360393.Spec : Prop :=
  ∀ n, P12285311657427360393.a n = (A046665 (n + 1) : ℚ)

end A046665

/-! ## A046665.P1923072797409781146

`A006530(n+1)-A006530(A028233(n+1))`
-/

namespace A046665.P1923072797409781146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A006530 (A028233 (n + 1)).toNat

end

end A046665.P1923072797409781146

namespace A046665

/-- `A006530(n+1)-A006530(A028233(n+1))` -/
def P1923072797409781146.Spec : Prop :=
  ∀ n, P1923072797409781146.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P3487461911317455769

`A006530(n+1)-A006530(A068794(n+1))`
-/

namespace A046665.P3487461911317455769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A006530 (A068794 (n + 1)).toNat

end

end A046665.P3487461911317455769

namespace A046665

/-- `A006530(n+1)-A006530(A068794(n+1))` -/
def P3487461911317455769.Spec : Prop :=
  ∀ n, P3487461911317455769.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P3287417542433731968

`A006530(n+1)-A006530(A074828(n+1))`
-/

namespace A046665.P3287417542433731968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1) - A006530 (A074828 (n + 1)).toNat

end

end A046665.P3287417542433731968

namespace A046665

/-- `A006530(n+1)-A006530(A074828(n+1))` -/
def P3287417542433731968.Spec : Prop :=
  ∀ n, P3287417542433731968.a n = A046665 (n + 1)

end A046665

/-! ## A046665.P10825386264706309514

`A020639(A053585(n+1))-A020639(n+1)`
-/

namespace A046665.P10825386264706309514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A053585 (n + 1)).toNat - A020639 (n + 1)

end

end A046665.P10825386264706309514

namespace A046665

/-- `A020639(A053585(n+1))-A020639(n+1)` -/
def P10825386264706309514.Spec : Prop :=
  ∀ n, P10825386264706309514.a n = A046665 (n + 1)

end A046665

/-!
# A046666: a(n) = n - (smallest prime dividing n).

The programs for A046666, the canonical program `A046666.P977647153724462194` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046666 has offset 2).

The definition of A046666 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046666.P977647153724462194

`n+2-A020639(n+2)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046666

/-- `n+2-A020639(n+2)` -/
def P977647153724462194.Spec : Prop :=
  ∀ n, P977647153724462194.a n = A046666 (n + 2)

theorem P977647153724462194.correct : P977647153724462194.Spec := by
  intro n
  simp only [A046666, Nat.add_sub_cancel]

end A046666

/-! ## A046666.P13492856687985199809

`2*A046667(2+n)`
-/

namespace A046666.P13492856687985199809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046667 (2 + n)

end

end A046666.P13492856687985199809

namespace A046666

/-- `2*A046667(2+n)` -/
def P13492856687985199809.Spec : Prop :=
  ∀ n, P13492856687985199809.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P16143446249129110434

`2*(A175126(2+n)-1)`
-/

namespace A046666.P16143446249129110434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A175126 (2 + n) - 1)

end

end A046666.P16143446249129110434

namespace A046666

/-- `2*(A175126(2+n)-1)` -/
def P16143446249129110434.Spec : Prop :=
  ∀ n, P16143446249129110434.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P1977570973506770054

`1-A057237(2+n)+n`
-/

namespace A046666.P1977570973506770054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A057237 (2 + n) + (n : ℤ)

end

end A046666.P1977570973506770054

namespace A046666

/-- `1-A057237(2+n)+n` -/
def P1977570973506770054.Spec : Prop :=
  ∀ n, P1977570973506770054.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P15409802485347854497

`2-A092067(n+1)+n`
-/

namespace A046666.P15409802485347854497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A092067 (n + 1) + (n : ℤ)

end

end A046666.P15409802485347854497

namespace A046666

/-- `2-A092067(n+1)+n` -/
def P15409802485347854497.Spec : Prop :=
  ∀ n, P15409802485347854497.a n = A046666 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15409802485347854497.correct : P15409802485347854497.Spec := by
  intro n
  simp only [A046666, Nat.add_sub_cancel, A046666.P15409802485347854497.a, A046666.P977647153724462194.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A092067, A092067.P15301257153028573810.a, A087349, A087349.P15107742474444681163.a, A061228, A061228.P15642375842617063633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046666

/-! ## A046666.P9342739124486026199

`2*n+3-A087349(n+1)`
-/

namespace A046666.P9342739124486026199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℤ) - A087349 (n + 1)

end

end A046666.P9342739124486026199

namespace A046666

/-- `2*n+3-A087349(n+1)` -/
def P9342739124486026199.Spec : Prop :=
  ∀ n, P9342739124486026199.a n = A046666 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9342739124486026199.correct : P9342739124486026199.Spec := by
  intro n
  simp only [A046666, Nat.add_sub_cancel, A046666.P9342739124486026199.a, A046666.P977647153724462194.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A087349, A087349.P15107742474444681163.a, A061228, A061228.P15642375842617063633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046666

/-! ## A046666.P17551818175406854305

`∑[Δ[-(A020639(n+1)+1)]+1]`
-/

namespace A046666.P17551818175406854305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A020639 (n + 1) + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046666.P17551818175406854305

namespace A046666

/-- `∑[Δ[-(A020639(n+1)+1)]+1]` -/
def P17551818175406854305.Spec : Prop :=
  ∀ n, P17551818175406854305.a n = A046666 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P17551818175406854305.correct : P17551818175406854305.Spec := by
  sequence_tactic Tactics.keepers_merged [A046666] [A046666.P17551818175406854305.f2, A046666.P17551818175406854305.f1, A046666.P17551818175406854305.a, A046666.P977647153724462194.a] []

end A046666

/-! ## A046666.P3393716337562209910

`A005843(A046667(n+2))`
-/

namespace A046666.P3393716337562209910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A046667 (n + 2)).toNat

end

end A046666.P3393716337562209910

namespace A046666

/-- `A005843(A046667(n+2))` -/
def P3393716337562209910.Spec : Prop :=
  ∀ n, P3393716337562209910.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P6589025162170821288

`A005843(A175126(n+2))-2`
-/

namespace A046666.P6589025162170821288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A175126 (n + 2)).toNat - 2

end

end A046666.P6589025162170821288

namespace A046666

/-- `A005843(A175126(n+2))-2` -/
def P6589025162170821288.Spec : Prop :=
  ∀ n, P6589025162170821288.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P9923814278525624126

`A237588(A020639(n+2))+n`
-/

namespace A046666.P9923814278525624126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237588 (A020639 (n + 2)).toNat + (n : ℤ)

end

end A046666.P9923814278525624126

namespace A046666

/-- `A237588(A020639(n+2))+n` -/
def P9923814278525624126.Spec : Prop :=
  ∀ n, P9923814278525624126.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P17135211305740019437

`A062545(n)%A087349(n+1)`
-/

namespace A046666.P17135211305740019437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062545 n) (A087349 (n + 1))

end

end A046666.P17135211305740019437

namespace A046666

/-- `A062545(n)%A087349(n+1)` -/
def P17135211305740019437.Spec : Prop :=
  ∀ n, P17135211305740019437.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P12658742733981051052

`A089196(n+1)*A092067(n+1)`
-/

namespace A046666.P12658742733981051052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089196 (n + 1) * A092067 (n + 1)

end

end A046666.P12658742733981051052

namespace A046666

/-- `A089196(n+1)*A092067(n+1)` -/
def P12658742733981051052.Spec : Prop :=
  ∀ n, P12658742733981051052.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P9318681758484024250

`A326146(n+2)+A033879(n+2)`
-/

namespace A046666.P9318681758484024250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326146 (n + 2) + A033879 (n + 2)

end

end A046666.P9318681758484024250

namespace A046666

/-- `A326146(n+2)+A033879(n+2)` -/
def P9318681758484024250.Spec : Prop :=
  ∀ n, P9318681758484024250.a n = A046666 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P9318681758484024250.correct : P9318681758484024250.Spec := by
  intro n
  simp only [A046666, Nat.add_sub_cancel, A046666.P9318681758484024250.a, A046666.P977647153724462194.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A033879, A033879.P5965131822542929609.a, A326146, A326146.P10916270591434650742.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046666

/-! ## A046666.P2211278791301549597

`n+2-A006530(A074828(n+2))`
-/

namespace A046666.P2211278791301549597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A006530 (A074828 (n + 2)).toNat

end

end A046666.P2211278791301549597

namespace A046666

/-- `n+2-A006530(A074828(n+2))` -/
def P2211278791301549597.Spec : Prop :=
  ∀ n, P2211278791301549597.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P12723398964163199774

`A020639(n+2)*A089196(n+1)`
-/

namespace A046666.P12723398964163199774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) * A089196 (n + 1)

end

end A046666.P12723398964163199774

namespace A046666

/-- `A020639(n+2)*A089196(n+1)` -/
def P12723398964163199774.Spec : Prop :=
  ∀ n, P12723398964163199774.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P17339922135894860220

`A166250(n+2)-A064916(n+2)`
-/

namespace A046666.P17339922135894860220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166250 (n + 2) - A064916 (n + 2)

end

end A046666.P17339922135894860220

namespace A046666

/-- `A166250(n+2)-A064916(n+2)` -/
def P17339922135894860220.Spec : Prop :=
  ∀ n, P17339922135894860220.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P13136901625523317204

`A144396(n+1)%A087349(n+1)`
-/

namespace A046666.P13136901625523317204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144396 (n + 1)) (A087349 (n + 1))

end

end A046666.P13136901625523317204

namespace A046666

/-- `A144396(n+1)%A087349(n+1)` -/
def P13136901625523317204.Spec : Prop :=
  ∀ n, P13136901625523317204.a n = A046666 (n + 2)

end A046666

/-! ## A046666.P4850478814321838821

`n+2-sqrt(A088377(n+2))`
-/

namespace A046666.P4850478814321838821
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℝ) - Real.sqrt (A088377 (n + 2) : ℝ)

end

end A046666.P4850478814321838821

namespace A046666

/-- `n+2-sqrt(A088377(n+2))` -/
def P4850478814321838821.Spec : Prop :=
  ∀ n, P4850478814321838821.a n = (A046666 (n + 2) : ℝ)

end A046666

/-! ## A046666.P10729705113836298833

`n-A040976(A055396(n+2))`
-/

namespace A046666.P10729705113836298833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A040976 (A055396 (n + 2)).toNat

end

end A046666.P10729705113836298833

namespace A046666

/-- `n-A040976(A055396(n+2))` -/
def P10729705113836298833.Spec : Prop :=
  ∀ n, P10729705113836298833.a n = A046666 (n + 2)

end A046666

/-!
# A046667: a(n) = A046666(n)/2.

The programs for A046667, the canonical program `A046667.P10821974378571257444` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046667 has offset 2).

The definition of A046667 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046667.P10821974378571257444

`A046666(n+2)/2`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046667

/-- `A046666(n+2)/2` -/
def P10821974378571257444.Spec : Prop :=
  ∀ n, P10821974378571257444.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P6843411779295580798

`A175126(2+n)-1`
-/

namespace A046667.P6843411779295580798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (2 + n) - 1

end

end A046667.P6843411779295580798

namespace A046667

/-- `A175126(2+n)-1` -/
def P6843411779295580798.Spec : Prop :=
  ∀ n, P6843411779295580798.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P8963920173660962745

`(n-A092067(n+1))/2+1`
-/

namespace A046667.P8963920173660962745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A092067 (n + 1) : ℚ) / 2 + 1

end

end A046667.P8963920173660962745

namespace A046667

/-- `(n-A092067(n+1))/2+1` -/
def P8963920173660962745.Spec : Prop :=
  ∀ n, P8963920173660962745.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P6171141666925635751

`1+(n-A020639(n+2))/2`
-/

namespace A046667.P6171141666925635751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ((n : ℤ) - A020639 (n + 2) : ℚ) / 2

end

end A046667.P6171141666925635751

namespace A046667

/-- `1+(n-A020639(n+2))/2` -/
def P6171141666925635751.Spec : Prop :=
  ∀ n, P6171141666925635751.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P7893005500016495191

`(1-A057237(2+n)+n)/2`
-/

namespace A046667.P7893005500016495191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - A057237 (2 + n) + (n : ℤ) : ℚ) / 2

end

end A046667.P7893005500016495191

namespace A046667

/-- `(1-A057237(2+n)+n)/2` -/
def P7893005500016495191.Spec : Prop :=
  ∀ n, P7893005500016495191.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P16282531777530190788

`A001281(A046666(n+2))`
-/

namespace A046667.P16282531777530190788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A046666 (n + 2)).toNat

end

end A046667.P16282531777530190788

namespace A046667

/-- `A001281(A046666(n+2))` -/
def P16282531777530190788.Spec : Prop :=
  ∀ n, P16282531777530190788.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P5025935914795460864

`A089196(A046666(n+2)+1)`
-/

namespace A046667.P5025935914795460864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089196 (A046666 (n + 2) + 1).toNat

end

end A046667.P5025935914795460864

namespace A046667

/-- `A089196(A046666(n+2)+1)` -/
def P5025935914795460864.Spec : Prop :=
  ∀ n, P5025935914795460864.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P15796549757118870859

`A004526(2-A092067(n+1)+n)`
-/

namespace A046667.P15796549757118870859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 - A092067 (n + 1) + (n : ℤ)).toNat

end

end A046667.P15796549757118870859

namespace A046667

/-- `A004526(2-A092067(n+1)+n)` -/
def P15796549757118870859.Spec : Prop :=
  ∀ n, P15796549757118870859.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P11456275521161400472

`A025480(2-A092067(n+1)+n)`
-/

namespace A046667.P11456275521161400472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (2 - A092067 (n + 1) + (n : ℤ)).toNat

end

end A046667.P11456275521161400472

namespace A046667

/-- `A025480(2-A092067(n+1)+n)` -/
def P11456275521161400472.Spec : Prop :=
  ∀ n, P11456275521161400472.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P16349003415038062316

`A006370(n+2-A020639(n+2))`
-/

namespace A046667.P16349003415038062316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P16349003415038062316

namespace A046667

/-- `A006370(n+2-A020639(n+2))` -/
def P16349003415038062316.Spec : Prop :=
  ∀ n, P16349003415038062316.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P10934158510600477689

`A014682(n+2-A020639(n+2))`
-/

namespace A046667.P10934158510600477689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P10934158510600477689

namespace A046667

/-- `A014682(n+2-A020639(n+2))` -/
def P10934158510600477689.Spec : Prop :=
  ∀ n, P10934158510600477689.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P9209331876713997265

`A026741(n+2-A020639(n+2))`
-/

namespace A046667.P9209331876713997265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P9209331876713997265

namespace A046667

/-- `A026741(n+2-A020639(n+2))` -/
def P9209331876713997265.Spec : Prop :=
  ∀ n, P9209331876713997265.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P5785006733835922932

`A064680(n+2-A020639(n+2))`
-/

namespace A046667.P5785006733835922932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P5785006733835922932

namespace A046667

/-- `A064680(n+2-A020639(n+2))` -/
def P5785006733835922932.Spec : Prop :=
  ∀ n, P5785006733835922932.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P15421451371861071116

`A078898(n+2-A020639(n+2))`
-/

namespace A046667.P15421451371861071116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P15421451371861071116

namespace A046667

/-- `A078898(n+2-A020639(n+2))` -/
def P15421451371861071116.Spec : Prop :=
  ∀ n, P15421451371861071116.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P3839530952617888652

`A110654(n+2-A020639(n+2))`
-/

namespace A046667.P3839530952617888652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 ((n + 2 : ℤ) - A020639 (n + 2)).toNat

end

end A046667.P3839530952617888652

namespace A046667

/-- `A110654(n+2-A020639(n+2))` -/
def P3839530952617888652.Spec : Prop :=
  ∀ n, P3839530952617888652.a n = A046667 (n + 2)

end A046667

/-! ## A046667.P12163533858661501873

`(A144396(n+1)-A087349(n+1))/2`
-/

namespace A046667.P12163533858661501873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144396 (n + 1) - A087349 (n + 1) : ℚ) / 2

end

end A046667.P12163533858661501873

namespace A046667

/-- `(A144396(n+1)-A087349(n+1))/2` -/
def P12163533858661501873.Spec : Prop :=
  ∀ n, P12163533858661501873.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P16728636607227553209

`A089196(n+1)/2*A092067(n+1)`
-/

namespace A046667.P16728636607227553209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089196 (n + 1) : ℚ) / 2 * (A092067 (n + 1) : ℚ)

end

end A046667.P16728636607227553209

namespace A046667

/-- `A089196(n+1)/2*A092067(n+1)` -/
def P16728636607227553209.Spec : Prop :=
  ∀ n, P16728636607227553209.a n = (A046667 (n + 2) : ℚ)

end A046667

/-! ## A046667.P16514545529700675597

`(A166250(n+2)-A064916(n+2))/2`
-/

namespace A046667.P16514545529700675597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166250 (n + 2) - A064916 (n + 2) : ℚ) / 2

end

end A046667.P16514545529700675597

namespace A046667

/-- `(A166250(n+2)-A064916(n+2))/2` -/
def P16514545529700675597.Spec : Prop :=
  ∀ n, P16514545529700675597.a n = (A046667 (n + 2) : ℚ)

end A046667

/-!
# A046668: Numbers m such that partition function p(m) divides m!.

The programs for A046668, there is no canonical definition to state claims against.
-/

/-! ## A046668.P4194057687761560572

`lt[A192885(n), 1]`
-/

namespace A046668.P4194057687761560572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192885 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A046668.P4194057687761560572

/-! ## A046668.P4222747735818055742

`lt[A071963(n), n+1]`
-/

namespace A046668.P4222747735818055742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071963 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A046668.P4222747735818055742

/-! ## A046668.P12971554111386657126

`eq[A000007(n), A397552(n)]`
-/

namespace A046668.P12971554111386657126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397552 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046668.P12971554111386657126

/-! ## A046668.P1618482746437191861

`eq[A000038(n), A397552(n)]`
-/

namespace A046668.P1618482746437191861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397552 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046668.P1618482746437191861

/-! ## A046668.P9692646739512666093

`eq[A014034(n), A397552(n)]`
-/

namespace A046668.P9692646739512666093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397552 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046668.P9692646739512666093

/-!
# A046669: Partial sums of A020639.

The programs for A046669, the canonical program `A046669.P15983163477569148833` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046669 has offset 1).

The definition of A046669 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088821, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A046669.P15983163477569148833

`A088821(n+1)+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A046669

/-- `A088821(n+1)+1` -/
def P15983163477569148833.Spec : Prop :=
  ∀ n, P15983163477569148833.a n = A046669 (n + 1)

theorem P15983163477569148833.correct : P15983163477569148833.Spec := by
  intro n
  simp only [A046669, Nat.add_sub_cancel]

end A046669

/-! ## A046669.P9217985356221062275

`∑[A020639(1+n)]`
-/

namespace A046669.P9217985356221062275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P9217985356221062275

namespace A046669

/-- `∑[A020639(1+n)]` -/
def P9217985356221062275.Spec : Prop :=
  ∀ n, P9217985356221062275.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P4143488480169053517

`∑[sqrt(A088377(1+n))]`
-/

namespace A046669.P4143488480169053517
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A088377 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P4143488480169053517

namespace A046669

/-- `∑[sqrt(A088377(1+n))]` -/
def P4143488480169053517.Spec : Prop :=
  ∀ n, P4143488480169053517.a n = (A046669 (n + 1) : ℝ)

end A046669

/-! ## A046669.P14930177337873868385

`∑[A057237(n+1)]+n`
-/

namespace A046669.P14930177337873868385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057237 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A046669.P14930177337873868385

namespace A046669

/-- `∑[A057237(n+1)]+n` -/
def P14930177337873868385.Spec : Prop :=
  ∀ n, P14930177337873868385.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P6810961646555126084

`∑[A028233(∏{p}[n+1, #])]`
-/

namespace A046669.P6810961646555126084
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P6810961646555126084

namespace A046669

/-- `∑[A028233(∏{p}[n+1, #])]` -/
def P6810961646555126084.Spec : Prop :=
  ∀ n, P6810961646555126084.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P8439795825796308417

`A092067(n)+a(n-1)` with `a(0)=1`
-/

namespace A046669.P8439795825796308417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A092067 n + a (n - 1)

end

end A046669.P8439795825796308417

namespace A046669

/-- `A092067(n)+a(n-1)` -/
def P8439795825796308417.Spec : Prop :=
  ∀ n, P8439795825796308417.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P9777960642471970469

`∑[A061228(n+1)-(n+1)]`
-/

namespace A046669.P9777960642471970469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061228 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P9777960642471970469

namespace A046669

/-- `∑[A061228(n+1)-(n+1)]` -/
def P9777960642471970469.Spec : Prop :=
  ∀ n, P9777960642471970469.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P549527296557615791

`∑[(n+1)/A032742(n+1)]`
-/

namespace A046669.P549527296557615791
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A032742 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P549527296557615791

namespace A046669

/-- `∑[(n+1)/A032742(n+1)]` -/
def P549527296557615791.Spec : Prop :=
  ∀ n, P549527296557615791.a n = (A046669 (n + 1) : ℚ)

end A046669

/-! ## A046669.P3384015178720648288

`∑[A285109(n+1)/(n+1)]`
-/

namespace A046669.P3384015178720648288
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A285109 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P3384015178720648288

namespace A046669

/-- `∑[A285109(n+1)/(n+1)]` -/
def P3384015178720648288.Spec : Prop :=
  ∀ n, P3384015178720648288.a n = (A046669 (n + 1) : ℚ)

end A046669

/-! ## A046669.P248529334902755835

`∑[A159475(n+1)-n]-n`
-/

namespace A046669.P248529334902755835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159475 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A046669.P248529334902755835

namespace A046669

/-- `∑[A159475(n+1)-n]-n` -/
def P248529334902755835.Spec : Prop :=
  ∀ n, P248529334902755835.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P10125763538703588758

`∑[(n+1)/gcd(n+1, A060681(n+1))]`
-/

namespace A046669.P10125763538703588758
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (n + 1 : ℤ) (A060681 (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P10125763538703588758

namespace A046669

/-- `∑[(n+1)/gcd(n+1, A060681(n+1))]` -/
def P10125763538703588758.Spec : Prop :=
  ∀ n, P10125763538703588758.a n = (A046669 (n + 1) : ℚ)

end A046669

/-! ## A046669.P14741421968872976502

`A020639(2*n+1-n)+a(n-1)` with `a(0)=1`
-/

namespace A046669.P14741421968872976502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020639 (2 * n + 1 - n) + a (n - 1)

end

end A046669.P14741421968872976502

namespace A046669

/-- `A020639(2*n+1-n)+a(n-1)` -/
def P14741421968872976502.Spec : Prop :=
  ∀ n, P14741421968872976502.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P17050925557031123186

`∑[A006530(A028233(n+1))]`
-/

namespace A046669.P17050925557031123186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A028233 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P17050925557031123186

namespace A046669

/-- `∑[A006530(A028233(n+1))]` -/
def P17050925557031123186.Spec : Prop :=
  ∀ n, P17050925557031123186.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P13931270529000959642

`∑[A006530(A068794(n+1))]`
-/

namespace A046669.P13931270529000959642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A068794 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P13931270529000959642

namespace A046669

/-- `∑[A006530(A068794(n+1))]` -/
def P13931270529000959642.Spec : Prop :=
  ∀ n, P13931270529000959642.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P11988980660510559322

`∑[A006530(A074828(n+1))]`
-/

namespace A046669.P11988980660510559322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A074828 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P11988980660510559322

namespace A046669

/-- `∑[A006530(A074828(n+1))]` -/
def P11988980660510559322.Spec : Prop :=
  ∀ n, P11988980660510559322.a n = A046669 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11988980660510559322.correct : P11988980660510559322.Spec := by
  intro n
  simp only [A046669, Nat.add_sub_cancel, A046669.P11988980660510559322.f1, A046669.P11988980660510559322.a, A046669.P15983163477569148833.a, A006530, A006530.P7497384957521200611.a, A074828, A074828.P11040426196341194612.f1, A074828.P11040426196341194612.a, A088821, A088821.P3945839753920840161.f1, A088821.P3945839753920840161.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046669

/-! ## A046669.P2828893866419936006

`∑[A079068(A117367(n+1))]`
-/

namespace A046669.P2828893866419936006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A117367 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P2828893866419936006

namespace A046669

/-- `∑[A079068(A117367(n+1))]` -/
def P2828893866419936006.Spec : Prop :=
  ∀ n, P2828893866419936006.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P9694683292403908132

`∑[A284694(A007947(n+1))]`
-/

namespace A046669.P9694683292403908132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284694 (A007947 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P9694683292403908132

namespace A046669

/-- `∑[A284694(A007947(n+1))]` -/
def P9694683292403908132.Spec : Prop :=
  ∀ n, P9694683292403908132.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P5903933134982646411

`∑[A006530(A304181(n+1))]`
-/

namespace A046669.P5903933134982646411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A304181 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P5903933134982646411

namespace A046669

/-- `∑[A006530(A304181(n+1))]` -/
def P5903933134982646411.Spec : Prop :=
  ∀ n, P5903933134982646411.a n = A046669 (n + 1)

end A046669

/-! ## A046669.P8982754605541044147

`∑[A014673((1+n)*2)]`
-/

namespace A046669.P8982754605541044147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 ((1 + n) * 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046669.P8982754605541044147

namespace A046669

/-- `∑[A014673((1+n)*2)]` -/
def P8982754605541044147.Spec : Prop :=
  ∀ n, P8982754605541044147.a n = A046669 (n + 1)

end A046669

/-!
# A046670: Partial sums of A006530.

The programs for A046670, the canonical program `A046670.P16588452056840067361` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046670 has offset 1).

The definition of A046670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046670.P1808939732651429825

`∑[A006530(1+n)]`
-/

namespace A046670.P1808939732651429825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P1808939732651429825

namespace A046670

/-- `∑[A006530(1+n)]` -/
def P1808939732651429825.Spec : Prop :=
  ∀ n, P1808939732651429825.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P16588452056840067361

`A088822(1+n)+1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A046670

/-- `A088822(1+n)+1` -/
def P16588452056840067361.Spec : Prop :=
  ∀ n, P16588452056840067361.a n = A046670 (n + 1)

theorem P16588452056840067361.correct : P16588452056840067361.Spec := by
  intro n
  simp only [A046670, Nat.add_sub_cancel]

end A046670

/-! ## A046670.P5552991112045111845

`∑[A111089(1+n)]-1`
-/

namespace A046670.P5552991112045111845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111089 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A046670.P5552991112045111845

namespace A046670

/-- `∑[A111089(1+n)]-1` -/
def P5552991112045111845.Spec : Prop :=
  ∀ n, P5552991112045111845.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P851410449692285104

`∑[A070777(n+1)]+n`
-/

namespace A046670.P851410449692285104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070777 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A046670.P851410449692285104

namespace A046670

/-- `∑[A070777(n+1)]+n` -/
def P851410449692285104.Spec : Prop :=
  ∀ n, P851410449692285104.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P15499942175421892777

`∑[A053585(∏{p}[n+1, #])]`
-/

namespace A046670.P15499942175421892777
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P15499942175421892777

namespace A046670

/-- `∑[A053585(∏{p}[n+1, #])]` -/
def P15499942175421892777.Spec : Prop :=
  ∀ n, P15499942175421892777.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P4436198125745801638

`∑[A070229(n+1)-(n+1)]`
-/

namespace A046670.P4436198125745801638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070229 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P4436198125745801638

namespace A046670

/-- `∑[A070229(n+1)-(n+1)]` -/
def P4436198125745801638.Spec : Prop :=
  ∀ n, P4436198125745801638.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P10051352141908469275

`∑[(n+1)/A052126(n+1)]`
-/

namespace A046670.P10051352141908469275
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A052126 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P10051352141908469275

namespace A046670

/-- `∑[(n+1)/A052126(n+1)]` -/
def P10051352141908469275.Spec : Prop :=
  ∀ n, P10051352141908469275.a n = (A046670 (n + 1) : ℚ)

end A046670

/-! ## A046670.P16841327273828684733

`∑[A253560(n+1)/(n+1)]`
-/

namespace A046670.P16841327273828684733
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253560 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P16841327273828684733

namespace A046670

/-- `∑[A253560(n+1)/(n+1)]` -/
def P16841327273828684733.Spec : Prop :=
  ∀ n, P16841327273828684733.a n = (A046670 (n + 1) : ℚ)

end A046670

/-! ## A046670.P4761954959030980826

`∑[(n+1)²/A342768(n+1)]`
-/

namespace A046670.P4761954959030980826
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A342768 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P4761954959030980826

namespace A046670

/-- `∑[(n+1)²/A342768(n+1)]` -/
def P4761954959030980826.Spec : Prop :=
  ∀ n, P4761954959030980826.a n = (A046670 (n + 1) : ℚ)

end A046670

/-! ## A046670.P13795547623844361224

`A006530(2*(n+1))+a(n-1)` with `a(0)=1`
-/

namespace A046670.P13795547623844361224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (2 * (n + 1)) + a (n - 1)

end

end A046670.P13795547623844361224

namespace A046670

/-- `A006530(2*(n+1))+a(n-1)` -/
def P13795547623844361224.Spec : Prop :=
  ∀ n, P13795547623844361224.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P5924834762870937861

`∑[A006530(2*(2*n-(n-1)))]-1`
-/

namespace A046670.P5924834762870937861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * ((2 * n : ℤ) - ((n : ℤ) - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A046670.P5924834762870937861

namespace A046670

/-- `∑[A006530(2*(2*n-(n-1)))]-1` -/
def P5924834762870937861.Spec : Prop :=
  ∀ n, P5924834762870937861.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P9703226701714480383

`floor(A006530(n+2+n)+a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A046670.P9703226701714480383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (n + 2 + n) + a (n - 1)

end

end A046670.P9703226701714480383

namespace A046670

/-- `floor(A006530(n+2+n)+a(n-1))` -/
def P9703226701714480383.Spec : Prop :=
  ∀ n, P9703226701714480383.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P16722560963889419848

`∑[A002034(A007947(n+1))]`
-/

namespace A046670.P16722560963889419848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A007947 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P16722560963889419848

namespace A046670

/-- `∑[A002034(A007947(n+1))]` -/
def P16722560963889419848.Spec : Prop :=
  ∀ n, P16722560963889419848.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P15238601018391249851

`∑[A020639(A053585(n+1))]`
-/

namespace A046670.P15238601018391249851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A053585 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P15238601018391249851

namespace A046670

/-- `∑[A020639(A053585(n+1))]` -/
def P15238601018391249851.Spec : Prop :=
  ∀ n, P15238601018391249851.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P6954209058848551338

`∑[A002034(A088835(n+1))]`
-/

namespace A046670.P6954209058848551338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A088835 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P6954209058848551338

namespace A046670

/-- `∑[A002034(A088835(n+1))]` -/
def P6954209058848551338.Spec : Prop :=
  ∀ n, P6954209058848551338.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P13399412956303775444

`∑[A014963(A323129(n+1))]`
-/

namespace A046670.P13399412956303775444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A323129 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P13399412956303775444

namespace A046670

/-- `∑[A014963(A323129(n+1))]` -/
def P13399412956303775444.Spec : Prop :=
  ∀ n, P13399412956303775444.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P14436367756436417955

`∑[A020639(A345941(n+1))]`
-/

namespace A046670.P14436367756436417955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A345941 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P14436367756436417955

namespace A046670

/-- `∑[A020639(A345941(n+1))]` -/
def P14436367756436417955.Spec : Prop :=
  ∀ n, P14436367756436417955.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P4940849495631493998

`∑[A318884(n+1)-A318886(n+1)]`
-/

namespace A046670.P4940849495631493998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318884 (n + 1) - A318886 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P4940849495631493998

namespace A046670

/-- `∑[A318884(n+1)-A318886(n+1)]` -/
def P4940849495631493998.Spec : Prop :=
  ∀ n, P4940849495631493998.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P14387236381137190907

`∑[A085392((1+n)*2)]`
-/

namespace A046670.P14387236381137190907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 ((1 + n) * 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P14387236381137190907

namespace A046670

/-- `∑[A085392((1+n)*2)]` -/
def P14387236381137190907.Spec : Prop :=
  ∀ n, P14387236381137190907.a n = A046670 (n + 1)

end A046670

/-! ## A046670.P6873948837802003877

`∑[A020639(A298268(n+1))]`
-/

namespace A046670.P6873948837802003877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A298268 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046670.P6873948837802003877

namespace A046670

/-- `∑[A020639(A298268(n+1))]` -/
def P6873948837802003877.Spec : Prop :=
  ∀ n, P6873948837802003877.a n = A046670 (n + 1)

end A046670

/-!
# A046672: Expansion of 1/(1-2*x-3*x^2+2*x^3).

The programs for A046672, the canonical program `A046672.P6292427835853316728` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046672 has offset 0).

The definition of A046672 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-3x^2+2x^3))` (program `A046672.P6292427835853316728`, by `A046672.P6292427835853316728.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A046672.P6292427835853316728

`ogf(1/(1-2x-3x^2+2x^3))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046672

/-- `ogf(1/(1-2x-3x^2+2x^3))` -/
def P6292427835853316728.Spec : Prop :=
  ∀ n, P6292427835853316728.a n = A046672 n

theorem P6292427835853316728.correct : P6292427835853316728.Spec := by
  intro n
  simp only [A046672]

end A046672

/-! ## A046672.P10537606057819695466

`2*a(n-1)+3*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A046672.P10537606057819695466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  2 * a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3)

end

end A046672.P10537606057819695466

namespace A046672

/-- `2*a(n-1)+3*a(n-2)-2*a(n-3)` -/
def P10537606057819695466.Spec : Prop :=
  ∀ n, P10537606057819695466.a n = A046672 n

/-- Found by the tactic `generating_function`. -/
theorem P10537606057819695466.correct : P10537606057819695466.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046672, Nat.add_sub_cancel, A046672.P10537606057819695466.a, A046672.P6292427835853316728.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A046672

/-! ## A046672.P1102818629784856760

`∑[A054854(n)]`
-/

namespace A046672.P1102818629784856760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046672.P1102818629784856760

namespace A046672

/-- `∑[A054854(n)]` -/
def P1102818629784856760.Spec : Prop :=
  ∀ n, P1102818629784856760.a n = A046672 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1102818629784856760.correct : P1102818629784856760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046672, Nat.add_sub_cancel, A046672.P1102818629784856760.f1, A046672.P1102818629784856760.a, A046672.P6292427835853316728.a, A054854, A054854.P3746837891486373270.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -2, -3, 2] [1, -1] [1, -3, -1, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A046672

/-! ## A046672.P11331332481395188928

`∑[A230893(n+2)/2]`
-/

namespace A046672.P11331332481395188928
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A230893 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046672.P11331332481395188928

namespace A046672

/-- `∑[A230893(n+2)/2]` -/
def P11331332481395188928.Spec : Prop :=
  ∀ n, P11331332481395188928.a n = (A046672 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11331332481395188928.correct : P11331332481395188928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046672, Nat.add_sub_cancel, A046672.P11331332481395188928.f1, A046672.P11331332481395188928.a, A046672.P6292427835853316728.a, A230893, A230893.P10344782664287852436.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -2, -3, 2] [1, -1] [1, -3, -1, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A046672

/-! ## A046672.P14056142898844501693

`A101197(n)-a(n-1)` with `a(0)=1`
-/

namespace A046672.P14056142898844501693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A101197 n - a (n - 1)

end

end A046672.P14056142898844501693

namespace A046672

/-- `A101197(n)-a(n-1)` -/
def P14056142898844501693.Spec : Prop :=
  ∀ n, P14056142898844501693.a n = A046672 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14056142898844501693.correct : P14056142898844501693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046672] [A046672.P14056142898844501693.a, A046672.P6292427835853316728.a] [A101197, A101197.P1686148446952103945.a]

end A046672

/-! ## A046672.P2994954784285479383

`A228501(n+1)-A054854(n)`
-/

namespace A046672.P2994954784285479383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228501 (n + 1) - A054854 n

end

end A046672.P2994954784285479383

namespace A046672

/-- `A228501(n+1)-A054854(n)` -/
def P2994954784285479383.Spec : Prop :=
  ∀ n, P2994954784285479383.a n = A046672 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2994954784285479383.correct : P2994954784285479383.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046672, Nat.add_sub_cancel, A046672.P2994954784285479383.a, A046672.P6292427835853316728.a, A054854, A054854.P3746837891486373270.a, A228501, A228501.P7214165198873070640.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, -3, 2] [1] [1, -2, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A046672

/-! ## A046672.P799367140454493983

`(A101197(n)+A054854(n))/2`
-/

namespace A046672.P799367140454493983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101197 n + A054854 n : ℚ) / 2

end

end A046672.P799367140454493983

namespace A046672

/-- `(A101197(n)+A054854(n))/2` -/
def P799367140454493983.Spec : Prop :=
  ∀ n, P799367140454493983.a n = (A046672 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P799367140454493983.correct : P799367140454493983.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046672, Nat.add_sub_cancel, A046672.P799367140454493983.a, A046672.P6292427835853316728.a, A054854, A054854.P3746837891486373270.a, A101197, A101197.P1686148446952103945.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, -3, 2] [1] [1, -2, -3, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A046672

/-! ## A046672.P6779804884108294263

`A054854(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A046672.P6779804884108294263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054854 n + a (A023443 n).toNat

end

end A046672.P6779804884108294263

namespace A046672

/-- `A054854(n)+a(A023443(n))` -/
def P6779804884108294263.Spec : Prop :=
  ∀ n, P6779804884108294263.a n = A046672 n

end A046672

/-! ## A046672.P16864862472136716403

`∑[A101197(n)-∑[A230893(n+1)]]`
-/

namespace A046672.P16864862472136716403
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230893 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101197 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046672.P16864862472136716403

namespace A046672

/-- `∑[A101197(n)-∑[A230893(n+1)]]` -/
def P16864862472136716403.Spec : Prop :=
  ∀ n, P16864862472136716403.a n = A046672 n

end A046672

/-!
# A046673: a(n) = (2n)!*Sum_{i=1..n} 1/i.

The programs for A046673, there is no canonical definition to state claims against.
-/

/-! ## A046673.P12580013615125816689

`∑{#}[n, (2*(n+1))!/(#+1)]`
-/

namespace A046673.P12580013615125816689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (2 * (n + 1)) : ℚ) / (k + 1 : ℚ)

end

end A046673.P12580013615125816689

/-! ## A046673.P16054766290403101709

`2*A046674(n+1)`
-/

namespace A046673.P16054766290403101709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046674 (n + 1)

end

end A046673.P16054766290403101709

/-! ## A046673.P16110539700171026409

`A101609(2*(n+1))`
-/

namespace A046673.P16110539700171026409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101609 (2 * (n + 1))

end

end A046673.P16110539700171026409

/-! ## A046673.P9485152386559235015

`2*A092691(2*(n+1))`
-/

namespace A046673.P9485152386559235015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092691 (2 * (n + 1))

end

end A046673.P9485152386559235015

/-! ## A046673.P10780083420706321342

`2*A092692(2*(n+1))`
-/

namespace A046673.P10780083420706321342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092692 (2 * (n + 1))

end

end A046673.P10780083420706321342

/-!
# A046674: a(n) = A046673(n)/2.

The programs for A046674, there is no canonical definition to state claims against.
-/

/-! ## A046674.P15915571419797017046

`A046673(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046674.P15915571419797017046
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046673 (n + 1) : ℚ) / 2

end

end A046674.P15915571419797017046

/-! ## A046674.P9474310293001871030

`2/(2*(n+1)+1)*∑{#}[n, (2*(n+1)+1)*(2*(n+1))!/(2*(#+1)*2)]`
-/

namespace A046674.P9474310293001871030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (2 * (n + 1) + 1 : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), ((2 * (n + 1) + 1) * Nat.factorial (2 * (n + 1)) : ℚ) / (2 * (k + 1) * 2 : ℚ))

end

end A046674.P9474310293001871030

/-! ## A046674.P10978952288865947206

`A092691(2*(1+n))`
-/

namespace A046674.P10978952288865947206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092691 (2 * (1 + n))

end

end A046674.P10978952288865947206

/-! ## A046674.P16522149057248247938

`A092692(2*(n+1))`
-/

namespace A046674.P16522149057248247938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092692 (2 * (n + 1))

end

end A046674.P16522149057248247938

/-! ## A046674.P14124231759910187196

`A101609(2*(1+n))/2`
-/

namespace A046674.P14124231759910187196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101609 (2 * (1 + n)) : ℚ) / 2

end

end A046674.P14124231759910187196

/-!
# A046675: Expansion of Product_{i>0} (1-x^{p_i}), where p_i are the primes.

The programs for A046675, there is no canonical definition to state claims against.
-/

/-! ## A046675.P10318121278278544690

`A184171(n)-A184172(n)`
-/

namespace A046675.P10318121278278544690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 n - A184172 n

end

end A046675.P10318121278278544690

/-! ## A046675.P3206793161190098422

`∑[A298602(n)]`
-/

namespace A046675.P3206793161190098422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298602 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046675.P3206793161190098422

/-! ## A046675.P14632741558224745579

`2*A184171(n)-A000586(n)`
-/

namespace A046675.P14632741558224745579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184171 n - A000586 n

end

end A046675.P14632741558224745579

/-! ## A046675.P1556059951315231623

`A000586(n)-2*A184172(n)`
-/

namespace A046675.P1556059951315231623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 n - 2 * A184172 n

end

end A046675.P1556059951315231623

/-! ## A046675.P12240411476766889852

`A184171(n)-A024937(A004442(n+1))`
-/

namespace A046675.P12240411476766889852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 n - A024937 (A004442 (n + 1)).toNat

end

end A046675.P12240411476766889852

/-! ## A046675.P2701568634269255523

`A184171(n)-A184171(xor(1, A014681(n)))`
-/

namespace A046675.P2701568634269255523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 n - A184171 (Int.xor 1 (A014681 n)).toNat

end

end A046675.P2701568634269255523

/-! ## A046675.P7047631777896815598

`A024937(A014681(n+1))-A184172(n)`
-/

namespace A046675.P7047631777896815598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024937 (A014681 (n + 1)).toNat - A184172 n

end

end A046675.P7047631777896815598

/-! ## A046675.P18406099049932286191

`A339383(n+1)-(A184172(n+1)+A184172(n))`
-/

namespace A046675.P18406099049932286191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339383 (n + 1) - (A184172 (n + 1) + A184172 n)

end

end A046675.P18406099049932286191

/-! ## A046675.P13816461267716337074

`∑[A339382(n)-A339383(n)]`
-/

namespace A046675.P13816461267716337074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339382 n - A339383 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046675.P13816461267716337074

/-! ## A046675.P16348229611141797144

`A184171(n+1)+A184171(n)-A339382(n+1)`
-/

namespace A046675.P16348229611141797144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184171 (n + 1) + (A184171 n - A339382 (n + 1))

end

end A046675.P16348229611141797144

/-! ## A046675.P5225151382265425040

`(A024939(n)-A024937(n))/(-2)^n*A000079(n)`
-/

namespace A046675.P5225151382265425040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024939 n - A024937 n : ℚ) / ((-2) ^ n : ℚ) * (A000079 n : ℚ)

end

end A046675.P5225151382265425040

/-! ## A046675.P13493799662440601156

`A000586(n)-A005843(A184172(n))`
-/

namespace A046675.P13493799662440601156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 n - A005843 (A184172 n).toNat

end

end A046675.P13493799662440601156

/-!
# A046676: Expansion of 1 + Sum_{k>=1} x^(p_1+p_2+...+p_k)/((1-x)*(1-x^2)*(1-x^3)*...*(1-x^k)) (where p_i are the primes).

The programs for A046676, there is no canonical definition to state claims against.
-/

/-! ## A046676.P15813820823004053264

`A192541(n)+A000607(n)`
-/

namespace A046676.P15813820823004053264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192541 n + A000607 n

end

end A046676.P15813820823004053264

/-! ## A046676.P17178614131693371132

`A000586(n)+A331849(n)+A192541(n)`
-/

namespace A046676.P17178614131693371132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 n + (A331849 n + A192541 n)

end

end A046676.P17178614131693371132

/-! ## A046676.P16738569240833852869

`A184198(n)+A192541(n)+A184199(n)`
-/

namespace A046676.P16738569240833852869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184198 n + (A192541 n + A184199 n)

end

end A046676.P16738569240833852869

/-! ## A046676.P13353417148304631635

`A000607(n)-A057428(n)*A192541(n)`
-/

namespace A046676.P13353417148304631635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000607 n - A057428 n * A192541 n

end

end A046676.P13353417148304631635

/-! ## A046676.P2218869692185437946

`A192541(n)+A048165(n)+2*A184199(n)`
-/

namespace A046676.P2218869692185437946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192541 n + (A048165 n + 2 * A184199 n)

end

end A046676.P2218869692185437946

/-!
# A046677: Number of primes p of the form p = 4m^2+1 for n^2 < m < (n+1)^2.

The programs for A046677, there is no canonical definition to state claims against.
-/

/-! ## A046677.P9846229896712738635

`Δ[A071868(2*(1+n)²)]`
-/

namespace A046677.P9846229896712738635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071868 (2 * (1 + n) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A046677.P9846229896712738635

/-!
# A046678: Number of divisors of n and sum of divisors of n are relatively prime.

The programs for A046678, there is no canonical definition to state claims against.
-/

/-! ## A046678.P9157968674962977449

`eq[1, A009205(n+1)]+1`
-/

namespace A046678.P9157968674962977449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009205 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046678.P9157968674962977449

/-! ## A046678.P11834930977497597918

`eq[1, A087801(n+1)]+1`
-/

namespace A046678.P11834930977497597918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046678.P11834930977497597918

/-! ## A046678.P12652205635025182207

`record[A057020(n+1)-A001065(n+1)]`
-/

namespace A046678.P12652205635025182207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057020 (n + 1) - A001065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046678.P12652205635025182207

/-! ## A046678.P17300859118010028172

`record[A000027(n+1)/A009205(n+1)]`
-/

namespace A046678.P17300859118010028172
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A009205 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046678.P17300859118010028172

/-! ## A046678.P10874851106641275802

`record[A235872(n+1)/A009205(n+1)]`
-/

namespace A046678.P10874851106641275802
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A235872 (n + 1) : ℚ) / (A009205 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046678.P10874851106641275802

/-! ## A046678.P2008566393413693282

`eq[A000005(n+1), A057021(n+1)]+1`
-/

namespace A046678.P2008566393413693282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057021 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046678.P2008566393413693282

/-!
# A046679: Numbers k such that the number of divisors of k and sum of squares of divisors of k are relatively prime.

The programs for A046679, there is no canonical definition to state claims against.
-/

/-! ## A046679.P9316377648007524697

`eq[A000005(n+1), A158298(n+1)]+1`
-/

namespace A046679.P9316377648007524697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158298 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046679.P9316377648007524697

/-! ## A046679.P9504037232121928009

`eq[A001157(n+1), A158299(n+1)]+1`
-/

namespace A046679.P9504037232121928009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158299 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046679.P9504037232121928009

/-! ## A046679.P14746578382488352070

`eq[1, gcd(A001157(n+1), A062011(n+1))]+1`
-/

namespace A046679.P14746578382488352070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001157 (n + 1)) (A062011 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046679.P14746578382488352070

/-! ## A046679.P11313789974049166517

`∩[A349151(n+1), A037456(n)]`
-/

namespace A046679.P11313789974049166517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037456 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046679.P11313789974049166517

/-! ## A046679.P1701508739678689700

`∩[A025611(n+1), A213257(n+1)]`
-/

namespace A046679.P1701508739678689700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213257 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046679.P1701508739678689700

/-!
# A046680: Numbers k such that the number of divisors of k and sum of cubes of divisors of k are relatively prime.

The programs for A046680, there is no canonical definition to state claims against.
-/

/-! ## A046680.P1696674772330673378

`A046678(A031980(n+1)%A094144(n+1))`
-/

namespace A046680.P1696674772330673378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046678 (Int.tmod (A031980 (n + 1)) (A094144 (n + 1))).toNat

end

end A046680.P1696674772330673378

/-! ## A046680.P5465178221759956515

`record[A046678(n+1)%A179386(n+1)]`
-/

namespace A046680.P5465178221759956515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046678 (n + 1)) (A179386 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046680.P5465178221759956515

/-! ## A046680.P15317091533337847399

`record[record[(n+1)/A087801(n+1)]%A179386(n+1)]`
-/

namespace A046680.P15317091533337847399
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A087801 (n + 1) : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))) (A179386 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046680.P15317091533337847399

/-! ## A046680.P7001919156576119349

`A046678(A107037(n+1))-A185234(A185274(n))`
-/

namespace A046680.P7001919156576119349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046678 (A107037 (n + 1)).toNat - A185234 (A185274 n).toNat

end

end A046680.P7001919156576119349

/-! ## A046680.P17731083543860468993

`∩[A046678(n+1), A099402(n+1)]`
-/

namespace A046680.P17731083543860468993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046678 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046680.P17731083543860468993

/-!
# A046681: Numbers k such that the number of divisors of k and sum of 4th powers of divisors of k are relatively prime.

The programs for A046681, there is no canonical definition to state claims against.
-/

/-! ## A046681.P7459926696615321020

`A046679(lt[A007476(n+2), A001008(n+1)])`
-/

namespace A046681.P7459926696615321020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007476 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046679 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A046681.P7459926696615321020

/-! ## A046681.P172127566342141557

`∩[A046679(n+1), A093110(n)]`
-/

namespace A046681.P172127566342141557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093110 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046681.P172127566342141557

/-! ## A046681.P10215952739879130222

`∩[A046679(n+1), A358330(n+1)]`
-/

namespace A046681.P10215952739879130222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A046681.P10215952739879130222

/-!
# A046682: Number of cycle types of conjugacy classes of all even permutations of n elements.

The programs for A046682, there is no canonical definition to state claims against.
-/

/-! ## A046682.P8336244052390332379

`A000041(n)-A000701(n)`
-/

namespace A046682.P8336244052390332379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A000701 n

end

end A046682.P8336244052390332379

/-! ## A046682.P13637748286073462698

`(A000041(n)+A000700(n))/2`
-/

namespace A046682.P13637748286073462698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n + A000700 n : ℚ) / 2

end

end A046682.P13637748286073462698

/-! ## A046682.P5823328407610173744

`A000701(n)+A000700(n)`
-/

namespace A046682.P5823328407610173744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000701 n + A000700 n

end

end A046682.P5823328407610173744

/-! ## A046682.P15513151053873515080

`max(A027187(n), A027193(n))`
-/

namespace A046682.P15513151053873515080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A027187 n) (A027193 n)

end

end A046682.P15513151053873515080

/-! ## A046682.P6873814012670852301

`A000701(n)+abs(A081362(n))`
-/

namespace A046682.P6873814012670852301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000701 n + |A081362 n|

end

end A046682.P6873814012670852301

/-! ## A046682.P3326196855893801496

`A027187(n)+A027193(n)-A000701(n)`
-/

namespace A046682.P3326196855893801496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027187 n + (A027193 n - A000701 n)

end

end A046682.P3326196855893801496

/-! ## A046682.P17292106125549741900

`∑[A002865(n)]-A000701(n)`
-/

namespace A046682.P17292106125549741900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000701 n

end

end A046682.P17292106125549741900

/-! ## A046682.P9278635643158190354

`A000065(n)+1-A000701(n)`
-/

namespace A046682.P9278635643158190354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + (1 - A000701 n)

end

end A046682.P9278635643158190354

/-! ## A046682.P16401997359089257739

`A000700(n)+A330644(n)/2`
-/

namespace A046682.P16401997359089257739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000700 n : ℚ) + (A330644 n : ℚ) / 2

end

end A046682.P16401997359089257739

/-! ## A046682.P8482772666607817513

`A000041(n)-A330644(n)/2`
-/

namespace A046682.P8482772666607817513
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n : ℚ) - (A330644 n : ℚ) / 2

end

end A046682.P8482772666607817513

/-! ## A046682.P16900742586961437355

`(A000041(n)+abs(A081362(n)))/2`
-/

namespace A046682.P16900742586961437355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n + |A081362 n| : ℚ) / 2

end

end A046682.P16900742586961437355

/-! ## A046682.P17573520173468227401

`(A000700(n)+∑[A002865(n)])/2`
-/

namespace A046682.P17573520173468227401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000700 n + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A046682.P17573520173468227401

/-! ## A046682.P1763366543884669296

`A000700(n)-(A000701(n)-A330644(n))`
-/

namespace A046682.P1763366543884669296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n - (A000701 n - A330644 n)

end

end A046682.P1763366543884669296

/-! ## A046682.P16740586587288228064

`A045931(n)+A171967(n)-A000701(n)`
-/

namespace A046682.P16740586587288228064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045931 n + (A171967 n - A000701 n)

end

end A046682.P16740586587288228064

/-! ## A046682.P6373652463830414366

`A035363(2*n)-A000701(n)`
-/

namespace A046682.P6373652463830414366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A000701 n

end

end A046682.P6373652463830414366

/-! ## A046682.P4224681865481610341

`A119620(2*n)-A000701(n)`
-/

namespace A046682.P4224681865481610341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 (2 * n) - A000701 n

end

end A046682.P4224681865481610341

/-! ## A046682.P806549682486034314

`sqrt(A001255(n))-A000701(n)`
-/

namespace A046682.P806549682486034314
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A000701 n : ℝ)

end

end A046682.P806549682486034314

/-! ## A046682.P8347993577331378873

`(A000700(n)+sqrt(A001255(n)))/2`
-/

namespace A046682.P8347993577331378873
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A000700 n : ℝ) + Real.sqrt (A001255 n : ℝ)) / 2

end

end A046682.P8347993577331378873

/-! ## A046682.P9181844533672855875

`A100824(2*n)-A000701(n)`
-/

namespace A046682.P9181844533672855875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100824 (2 * n) - A000701 n

end

end A046682.P9181844533672855875

/-! ## A046682.P417376191049861643

`(A194543(A000217(n))+A000700(n))/2`
-/

namespace A046682.P417376191049861643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A194543 (A000217 n).toNat + A000700 n : ℚ) / 2

end

end A046682.P417376191049861643

/-!
# A046683: Numbers k such that the sum of squares of divisors of k and sum of cubes of divisors of k are relatively prime.

The programs for A046683, there is no canonical definition to state claims against.
-/

/-! ## A046683.P903808733004612411

`eq[1, A073810(n+1)]+1`
-/

namespace A046683.P903808733004612411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073810 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046683.P903808733004612411

/-! ## A046683.P4017534990555582482

`record[root(A000027(n+1), A073810(n+1))]`
-/

namespace A046683.P4017534990555582482
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℝ) ^ (1 / (A073810 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046683.P4017534990555582482

/-! ## A046683.P10748046143705375685

`record[root(A235872(n+1), A073810(n+1))]`
-/

namespace A046683.P10748046143705375685
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A235872 (n + 1) : ℝ) ^ (1 / (A073810 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046683.P10748046143705375685

/-! ## A046683.P6754366349043542121

`eq[A001157(n+1), A091260(n+1)]+1`
-/

namespace A046683.P6754366349043542121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046683.P6754366349043542121

/-! ## A046683.P347320414406399369

`eq[A057427(n), A073810(A028310(n))]`
-/

namespace A046683.P347320414406399369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073810 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046683.P347320414406399369

/-!
# A046684: Numbers k such that k and sum of squares of divisors of k are relatively prime.

The programs for A046684, the canonical program `A046684.P6655960875311446709` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046684 has offset 1).

The definition of A046684 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6671 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046684.P8970242361919747925

`eq[1, A082069(1+n)]+1`
-/

namespace A046684.P8970242361919747925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082069 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046684.P8970242361919747925

namespace A046684

/-- `eq[1, A082069(1+n)]+1` -/
def P8970242361919747925.Spec : Prop :=
  ∀ n, (P8970242361919747925.a n : ℤ) = A046684 (n + 1)

end A046684

/-! ## A046684.P6655960875311446709

`eq[1, A179930(1+n)]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046684

/-- `eq[1, A179930(1+n)]+1` -/
def P6655960875311446709.Spec : Prop :=
  ∀ n, (P6655960875311446709.a n : ℤ) = A046684 (n + 1)

theorem P6655960875311446709.correct : P6655960875311446709.Spec := by
  intro n
  simp only [A046684, Nat.add_sub_cancel]

end A046684

/-! ## A046684.P3088761386585558642

`record[A000027(n+1)/A179930(n+1)]`
-/

namespace A046684.P3088761386585558642
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A179930 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046684.P3088761386585558642

namespace A046684

/-- `record[A000027(n+1)/A179930(n+1)]` -/
def P3088761386585558642.Spec : Prop :=
  ∀ n, P3088761386585558642.a n = (A046684 (n + 1) : ℚ)

end A046684

/-! ## A046684.P5849424837448033769

`record[sqrt(A017668(n+1))]`
-/

namespace A046684.P5849424837448033769
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A017668 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046684.P5849424837448033769

namespace A046684

/-- `record[sqrt(A017668(n+1))]` -/
def P5849424837448033769.Spec : Prop :=
  ∀ n, P5849424837448033769.a n = (A046684 (n + 1) : ℝ)

end A046684

/-! ## A046684.P5506926845953304719

`eq[1, A082063(n+1)]+1`
-/

namespace A046684.P5506926845953304719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082063 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046684.P5506926845953304719

namespace A046684

/-- `eq[1, A082063(n+1)]+1` -/
def P5506926845953304719.Spec : Prop :=
  ∀ n, (P5506926845953304719.a n : ℤ) = A046684 (n + 1)

end A046684

/-! ## A046684.P390960622894958230

`eq[1, gcd(1+n, A001157(n+1))]+1`
-/

namespace A046684.P390960622894958230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A001157 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046684.P390960622894958230

namespace A046684

/-- `eq[1, gcd(1+n, A001157(n+1))]+1` -/
def P390960622894958230.Spec : Prop :=
  ∀ n, (P390960622894958230.a n : ℤ) = A046684 (n + 1)

end A046684

/-! ## A046684.P13813608375083860201

`eq[n, A028310(n)*A179930(A028310(n))]`
-/

namespace A046684.P13813608375083860201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A179930 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A046684.P13813608375083860201

namespace A046684

/-- `eq[n, A028310(n)*A179930(A028310(n))]` -/
def P13813608375083860201.Spec : Prop :=
  ∀ n, (P13813608375083860201.a n : ℤ) = A046684 (n + 1)

end A046684

/-! ## A046684.P10305167292392093297

`eq[1, gcd(n, A367326(n))]`
-/

namespace A046684.P10305167292392093297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A367326 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046684.P10305167292392093297

namespace A046684

/-- `eq[1, gcd(n, A367326(n))]` -/
def P10305167292392093297.Spec : Prop :=
  ∀ n, (P10305167292392093297.a n : ℤ) = A046684 (n + 1)

end A046684

/-!
# A046686: Numbers k such that k and sum of cubes of divisors of k are relatively prime.

The programs for A046686, the canonical program `A046686.P5418367239292958158` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046686 has offset 1).

The definition of A046686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3287 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046686.P9919109456118072391

`record[root(A017670(1+n), 3)]`
-/

namespace A046686.P9919109456118072391
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A017670 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046686.P9919109456118072391

namespace A046686

/-- `record[root(A017670(1+n), 3)]` -/
def P9919109456118072391.Spec : Prop :=
  ∀ n, P9919109456118072391.a n = (A046686 (n + 1) : ℝ)

end A046686

/-! ## A046686.P5418367239292958158

`eq[1, gcd(1+n, A001158(n+1))]+1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046686

/-- `eq[1, gcd(1+n, A001158(n+1))]+1` -/
def P5418367239292958158.Spec : Prop :=
  ∀ n, (P5418367239292958158.a n : ℤ) = A046686 (n + 1)

theorem P5418367239292958158.correct : P5418367239292958158.Spec := by
  intro n
  simp only [A046686, Nat.add_sub_cancel]

end A046686

/-! ## A046686.P16091900887516663938

`record[A017670(n+1)/A000027(n+1)²]`
-/

namespace A046686.P16091900887516663938
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017670 (n + 1) : ℚ) / (A000027 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046686.P16091900887516663938

namespace A046686

/-- `record[A017670(n+1)/A000027(n+1)²]` -/
def P16091900887516663938.Spec : Prop :=
  ∀ n, P16091900887516663938.a n = (A046686 (n + 1) : ℚ)

end A046686

/-! ## A046686.P12563569209664618947

`record[A017670(n+1)/A001478(n+1)²]`
-/

namespace A046686.P12563569209664618947
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017670 (n + 1) : ℚ) / (A001478 (n + 1) ^ 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046686.P12563569209664618947

namespace A046686

/-- `record[A017670(n+1)/A001478(n+1)²]` -/
def P12563569209664618947.Spec : Prop :=
  ∀ n, P12563569209664618947.a n = (A046686 (n + 1) : ℚ)

end A046686

/-! ## A046686.P10003548495658709584

`eq[1, gcd(n, ∑{d}[n, A000578(#)])]`
-/

namespace A046686.P10003548495658709584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (∑ d ∈ Nat.divisors (f3 n), A000578 d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A046686.P10003548495658709584

namespace A046686

/-- `eq[1, gcd(n, ∑{d}[n, A000578(#)])]` -/
def P10003548495658709584.Spec : Prop :=
  ∀ n, (P10003548495658709584.a n : ℤ) = A046686 (n + 1)

end A046686

/-!
# A046687: Numbers k such that k and sum of 4th powers of divisors of k are relatively prime.

The programs for A046687, the canonical program `A046687.P16814962762525960109` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046687 has offset 1).

The definition of A046687 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4718 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046687.P12194078039493535063

`record[floor(root(A017672(1+n), 4))]`
-/

namespace A046687.P12194078039493535063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017672 (1 + n) : ℝ) ^ (1 / (4 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046687.P12194078039493535063

namespace A046687

/-- `record[floor(root(A017672(1+n), 4))]` -/
def P12194078039493535063.Spec : Prop :=
  ∀ n, P12194078039493535063.a n = A046687 (n + 1)

end A046687

/-! ## A046687.P16814962762525960109

`eq[1, gcd(n+1, A279363(n+1))]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046687

/-- `eq[1, gcd(n+1, A279363(n+1))]+1` -/
def P16814962762525960109.Spec : Prop :=
  ∀ n, (P16814962762525960109.a n : ℤ) = A046687 (n + 1)

theorem P16814962762525960109.correct : P16814962762525960109.Spec := by
  intro n
  simp only [A046687, Nat.add_sub_cancel]

end A046687

/-! ## A046687.P5853824247912937881

`eq[n²², A017672(A028310(n))]`
-/

namespace A046687.P5853824247912937881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017672 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A046687.P5853824247912937881

namespace A046687

/-- `eq[n²², A017672(A028310(n))]` -/
def P5853824247912937881.Spec : Prop :=
  ∀ n, (P5853824247912937881.a n : ℤ) = A046687 (n + 1)

end A046687

/-! ## A046687.P16212977833335447531

`eq[A000583(n+1), A017672(n+1)]+1`
-/

namespace A046687.P16212977833335447531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017672 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046687.P16212977833335447531

namespace A046687

/-- `eq[A000583(n+1), A017672(n+1)]+1` -/
def P16212977833335447531.Spec : Prop :=
  ∀ n, (P16212977833335447531.a n : ℤ) = A046687 (n + 1)

end A046687

/-! ## A046687.P8010636982144282208

`eq[A001159(n+1), A017671(n+1)]+1`
-/

namespace A046687.P8010636982144282208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017671 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046687.P8010636982144282208

namespace A046687

/-- `eq[A001159(n+1), A017671(n+1)]+1` -/
def P8010636982144282208.Spec : Prop :=
  ∀ n, (P8010636982144282208.a n : ℤ) = A046687 (n + 1)

end A046687

/-! ## A046687.P8875700020758142173

`eq[A017671(n+1), A351307((n+1)²)]+1`
-/

namespace A046687.P8875700020758142173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351307 ((n + 1) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A046687.P8875700020758142173

namespace A046687

/-- `eq[A017671(n+1), A351307((n+1)²)]+1` -/
def P8875700020758142173.Spec : Prop :=
  ∀ n, (P8875700020758142173.a n : ℤ) = A046687 (n + 1)

end A046687

/-!
# A046688: Antidiagonals of square array in which k-th row (k>0) is an arithmetic progression of difference 2^(k-1).

The programs for A046688, the canonical program `A046688.P903510788573287376` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046688 has offset 0).

The definition of A046688 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046688.P13103183917384086129

`(C(comp[∑[n]]-n, 2)-(n+1))*A140531(n)+1`
-/

namespace A046688.P13103183917384086129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ)) * A140531 n + 1

end

end A046688.P13103183917384086129

namespace A046688

/-- `(C(comp[∑[n]]-n, 2)-(n+1))*A140531(n)+1` -/
def P13103183917384086129.Spec : Prop :=
  ∀ n, P13103183917384086129.a n = A046688 n

end A046688

/-! ## A046688.P4283134959811521332

`A025581(n)*A140531(n)+1`
-/

namespace A046688.P4283134959811521332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A140531 n + 1

end

end A046688.P4283134959811521332

namespace A046688

/-- `A025581(n)*A140531(n)+1` -/
def P4283134959811521332.Spec : Prop :=
  ∀ n, P4283134959811521332.a n = A046688 n

/-- Found by the tactic `unfold_references`. -/
theorem P4283134959811521332.correct : P4283134959811521332.Spec := by
  intro n
  simp only [A046688, Nat.add_sub_cancel, A046688.P4283134959811521332.a, A046688.P903510788573287376.a, A025581, A025581.P16112744757063613497.a, A059268, A059268.P15217573790077737885.a, A140531, A140531.P3500918698213880928.a, A018900, A018900.P2868698677378612256.a, A140513, A140513.P13579608035938851890.a, A002024, A002024.P11700297927830783882.a, A002262, A002262.P17823619022233514403.a, A137688, A137688.P9746695207037186753.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A046688

/-! ## A046688.P18415686551164993201

`log2(A130321(n))*A140531(n)+1`
-/

namespace A046688.P18415686551164993201
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A130321 n : ℝ) * (A140531 n : ℝ) + 1

end

end A046688.P18415686551164993201

namespace A046688

/-- `log2(A130321(n))*A140531(n)+1` -/
def P18415686551164993201.Spec : Prop :=
  ∀ n, P18415686551164993201.a n = (A046688 n : ℝ)

end A046688

/-! ## A046688.P11859697164650748144

`ceil(A049513(n)/A130270(n+1))`
-/

namespace A046688.P11859697164650748144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A049513 n : ℚ) / (A130270 (n + 1) : ℚ)⌉

end

end A046688.P11859697164650748144

namespace A046688

/-- `ceil(A049513(n)/A130270(n+1))` -/
def P11859697164650748144.Spec : Prop :=
  ∀ n, P11859697164650748144.a n = A046688 n

end A046688

/-! ## A046688.P12925649732505711324

`ceil(A049513(n)/A144328(n+1))`
-/

namespace A046688.P12925649732505711324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A049513 n : ℚ) / (A144328 (n + 1) : ℚ)⌉

end

end A046688.P12925649732505711324

namespace A046688

/-- `ceil(A049513(n)/A144328(n+1))` -/
def P12925649732505711324.Spec : Prop :=
  ∀ n, P12925649732505711324.a n = A046688 n

end A046688

/-! ## A046688.P903510788573287376

`floor(A059268(n)/2)*A025581(n)+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A046688

/-- `floor(A059268(n)/2)*A025581(n)+1` -/
def P903510788573287376.Spec : Prop :=
  ∀ n, P903510788573287376.a n = A046688 n

theorem P903510788573287376.correct : P903510788573287376.Spec := by
  intro n
  simp only [A046688]

end A046688

/-! ## A046688.P14083499261595942766

`log2(A057728(n+1))*A059268(n)/2+1`
-/

namespace A046688.P14083499261595942766
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A057728 (n + 1) : ℝ) * (A059268 n : ℝ) / 2 + 1

end

end A046688.P14083499261595942766

namespace A046688

/-- `log2(A057728(n+1))*A059268(n)/2+1` -/
def P14083499261595942766.Spec : Prop :=
  ∀ n, P14083499261595942766.a n = (A046688 n : ℝ)

end A046688

/-! ## A046688.P8575107489545164624

`A025581(n)*A034008(A002260(n+1))+1`
-/

namespace A046688.P8575107489545164624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A034008 (A002260 (n + 1)).toNat + 1

end

end A046688.P8575107489545164624

namespace A046688

/-- `A025581(n)*A034008(A002260(n+1))+1` -/
def P8575107489545164624.Spec : Prop :=
  ∀ n, P8575107489545164624.a n = A046688 n

end A046688

/-! ## A046688.P6916491618156828370

`log2(A057728(n+1))*A000010(A059268(n))+1`
-/

namespace A046688.P6916491618156828370
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A057728 (n + 1) : ℝ) * (A000010 (A059268 n).toNat : ℝ) + 1

end

end A046688.P6916491618156828370

namespace A046688

/-- `log2(A057728(n+1))*A000010(A059268(n))+1` -/
def P6916491618156828370.Spec : Prop :=
  ∀ n, P6916491618156828370.a n = (A046688 n : ℝ)

end A046688

/-! ## A046688.P2145893122714300626

`A052938(log2(A057728(n+1))*A059268(n))`
-/

namespace A046688.P2145893122714300626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (SequenceMachineLib.roundAway (Real.logb 2 (A057728 (n + 1) : ℝ) * (A059268 n : ℝ))).toNat

end

end A046688.P2145893122714300626

namespace A046688

/-- `A052938(log2(A057728(n+1))*A059268(n))` -/
def P2145893122714300626.Spec : Prop :=
  ∀ n, P2145893122714300626.a n = A046688 n

end A046688

/-!
# A046691: a(n) = (n^2 + 5*n - 2)/2.

The programs for A046691, the canonical program `A046691.P4440521238781218067` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046691 has offset 0).

The definition of A046691 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n²+5*n-2)/2` (program `A046691.P16306708747309539289`, by `A046691.P16306708747309539289.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A046691.P4440521238781218067

`C(n+3, 2)-4`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046691

/-- `C(n+3, 2)-4` -/
def P4440521238781218067.Spec : Prop :=
  ∀ n, P4440521238781218067.a n = A046691 n

theorem P4440521238781218067.correct : P4440521238781218067.Spec := by
  intro n
  simp only [A046691]

end A046691

/-! ## A046691.P16984795893013241008

`a(n-1)+n+2` with `a(0)=-1`
-/

namespace A046691.P16984795893013241008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  a (n - 1) + (n : ℤ) + 2

end

end A046691.P16984795893013241008

namespace A046691

/-- `a(n-1)+n+2` -/
def P16984795893013241008.Spec : Prop :=
  ∀ n, P16984795893013241008.a n = A046691 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16984795893013241008.correct : P16984795893013241008.Spec := by
  sequence_tactic Tactics.keepers_merged [A046691] [A046691.P16984795893013241008.a, A046691.P4440521238781218067.a] []

end A046691

/-! ## A046691.P9582324476595715996

`ogf((-1+5x-3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A046691.P9582324476595715996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 5, -3] [1, -3, 3, -1] n

end

end A046691.P9582324476595715996

namespace A046691

/-- `ogf((-1+5x-3x^2)/(1-3x+3x^2-x^3))` -/
def P9582324476595715996.Spec : Prop :=
  ∀ n, P9582324476595715996.a n = A046691 n

/-- Found by the tactic `generating_function`. -/
theorem P9582324476595715996.correct : P9582324476595715996.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A046691, Nat.add_sub_cancel, A046691.P9582324476595715996.a, A046691.P4440521238781218067.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A046691

/-! ## A046691.P16306708747309539289

`(n²+5*n-2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046691.P16306708747309539289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 + 5 * n : ℤ) - 2 : ℚ) / 2

end

end A046691.P16306708747309539289

namespace A046691

/-- `(n²+5*n-2)/2` -/
def P16306708747309539289.Spec : Prop :=
  ∀ n, P16306708747309539289.a n = (A046691 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16306708747309539289.correct : P16306708747309539289.Spec := by
  intro n
  simp only [A046691, Nat.add_sub_cancel, A046691.P16306708747309539289.a, A046691.P4440521238781218067.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046691

/-! ## A046691.P16117591556272815040

`A000217(n+2)-4`
-/

namespace A046691.P16117591556272815040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2) - 4

end

end A046691.P16117591556272815040

namespace A046691

/-- `A000217(n+2)-4` -/
def P16117591556272815040.Spec : Prop :=
  ∀ n, P16117591556272815040.a n = A046691 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16117591556272815040.correct : P16117591556272815040.Spec := by
  sequence_tactic Tactics.offset_window_closers [A046691] [A046691.P16117591556272815040.a, A046691.P4440521238781218067.a] []

end A046691

/-! ## A046691.P2200392359297161976

`∑[n-(1-3*n)%3]`
-/

namespace A046691.P2200392359297161976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (1 - (3 * n : ℤ)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046691.P2200392359297161976

namespace A046691

/-- `∑[n-(1-3*n)%3]` -/
def P2200392359297161976.Spec : Prop :=
  ∀ n, P2200392359297161976.a n = A046691 n

end A046691

/-! ## A046691.P15322606251152127171

`record[C(n, 2)-1-2*n]`
-/

namespace A046691.P15322606251152127171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℤ) - 1 - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046691.P15322606251152127171

namespace A046691

/-- `record[C(n, 2)-1-2*n]` -/
def P15322606251152127171.Spec : Prop :=
  ∀ n, P15322606251152127171.a n = A046691 n

end A046691

/-! ## A046691.P11976318961601677312

`-(∑[xor(n+1, -1)]+3)`
-/

namespace A046691.P11976318961601677312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A046691.P11976318961601677312

namespace A046691

/-- `-(∑[xor(n+1, -1)]+3)` -/
def P11976318961601677312.Spec : Prop :=
  ∀ n, P11976318961601677312.a n = A046691 n

end A046691

/-! ## A046691.P14815768898527281773

`-(Δ[-C(n+3, 3)]+4)`
-/

namespace A046691.P14815768898527281773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.choose (n + 3) 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n + 4)

end

end A046691.P14815768898527281773

namespace A046691

/-- `-(Δ[-C(n+3, 3)]+4)` -/
def P14815768898527281773.Spec : Prop :=
  ∀ n, P14815768898527281773.a n = A046691 n

/-- Found by the tactic `unfold_references`. -/
theorem P14815768898527281773.correct : P14815768898527281773.Spec := by
  intro n
  simp only [A046691, Nat.add_sub_cancel, A046691.P14815768898527281773.f1, A046691.P14815768898527281773.a, A046691.P4440521238781218067.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046691

/-! ## A046691.P6752226208213674483

`ceil(tan(2)+∑[n+1]+n)`
-/

namespace A046691.P6752226208213674483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (2 : ℝ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + (n : ℝ)⌉

end

end A046691.P6752226208213674483

namespace A046691

/-- `ceil(tan(2)+∑[n+1]+n)` -/
def P6752226208213674483.Spec : Prop :=
  ∀ n, P6752226208213674483.a n = A046691 n

end A046691

/-! ## A046691.P18236405233187795294

`round(tan(2)+∑[n+1]+n)`
-/

namespace A046691.P18236405233187795294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (2 : ℝ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + (n : ℝ))

end

end A046691.P18236405233187795294

namespace A046691

/-- `round(tan(2)+∑[n+1]+n)` -/
def P18236405233187795294.Spec : Prop :=
  ∀ n, P18236405233187795294.a n = A046691 n

end A046691

/-! ## A046691.P4911201718871270245

`1-∑[a(n-1)-1]` with `a(0)=2, a(1)=-3`
-/

namespace A046691.P4911201718871270245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -3] fun n f1 =>
  f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046691.P4911201718871270245

namespace A046691

/-- `1-∑[a(n-1)-1]` -/
def P4911201718871270245.Spec : Prop :=
  ∀ n, P4911201718871270245.a n = A046691 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4911201718871270245.correct : P4911201718871270245.Spec := by
  sequence_tactic Tactics.keepers_merged [A046691] [A046691.P4911201718871270245.f1, A046691.P4911201718871270245.a, A046691.P4440521238781218067.a] []

end A046691

/-! ## A046691.P16089041480117251800

`record[(n-2)*(n-3)/2-4]`
-/

namespace A046691.P16089041480117251800
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) * (((n : ℤ) - 3 : ℚ) / 2) - 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046691.P16089041480117251800

namespace A046691

/-- `record[(n-2)*(n-3)/2-4]` -/
def P16089041480117251800.Spec : Prop :=
  ∀ n, P16089041480117251800.a n = (A046691 n : ℚ)

end A046691

/-! ## A046691.P6270929702836764180

`floor(tan(2)+∑[n+1]+n+1)`
-/

namespace A046691.P6270929702836764180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (2 : ℝ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + (n + 1 : ℝ)⌋

end

end A046691.P6270929702836764180

namespace A046691

/-- `floor(tan(2)+∑[n+1]+n+1)` -/
def P6270929702836764180.Spec : Prop :=
  ∀ n, P6270929702836764180.a n = A046691 n

end A046691

/-! ## A046691.P728446738449167182

`n-1+A000096(n)`
-/

namespace A046691.P728446738449167182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 + A000096 n

end

end A046691.P728446738449167182

namespace A046691

/-- `n-1+A000096(n)` -/
def P728446738449167182.Spec : Prop :=
  ∀ n, P728446738449167182.a n = A046691 n

/-- Found by the tactic `unfold_references`. -/
theorem P728446738449167182.correct : P728446738449167182.Spec := by
  intro n
  simp only [A046691, Nat.add_sub_cancel, A046691.P728446738449167182.a, A046691.P4440521238781218067.a, A000096, A000096.P6925830517264718723.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046691

/-! ## A046691.P1841461990757148720

`A060747(n)+A000217(n)`
-/

namespace A046691.P1841461990757148720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n + A000217 n

end

end A046691.P1841461990757148720

namespace A046691

/-- `A060747(n)+A000217(n)` -/
def P1841461990757148720.Spec : Prop :=
  ∀ n, P1841461990757148720.a n = A046691 n

/-- Found by the tactic `unfold_references`. -/
theorem P1841461990757148720.correct : P1841461990757148720.Spec := by
  intro n
  simp only [A046691, Nat.add_sub_cancel, A046691.P1841461990757148720.a, A046691.P4440521238781218067.a, A000217, A000217.P10269402890581615239.a, A060747, A060747.P16920431360270313306.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A046691

/-! ## A046691.P58477046608354995

`A167487(n)+A023451(n)`
-/

namespace A046691.P58477046608354995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167487 n + A023451 n

end

end A046691.P58477046608354995

namespace A046691

/-- `A167487(n)+A023451(n)` -/
def P58477046608354995.Spec : Prop :=
  ∀ n, P58477046608354995.a n = A046691 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P58477046608354995.correct : P58477046608354995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046691] [A046691.P58477046608354995.a, A046691.P4440521238781218067.a] [A023451, A023451.P10918551651332973129.a, A167487, A167487.P765205423099107319.a]

end A046691

/-! ## A046691.P7299349568954459125

`A167499(n)+A023449(n)`
-/

namespace A046691.P7299349568954459125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 n + A023449 n

end

end A046691.P7299349568954459125

namespace A046691

/-- `A167499(n)+A023449(n)` -/
def P7299349568954459125.Spec : Prop :=
  ∀ n, P7299349568954459125.a n = A046691 n

end A046691

/-! ## A046691.P10533772370487463616

`A000466(n)-A001106(n)`
-/

namespace A046691.P10533772370487463616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000466 n - A001106 n

end

end A046691.P10533772370487463616

namespace A046691

/-- `A000466(n)-A001106(n)` -/
def P10533772370487463616.Spec : Prop :=
  ∀ n, P10533772370487463616.a n = A046691 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10533772370487463616.correct : P10533772370487463616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046691] [A046691.P10533772370487463616.a, A046691.P4440521238781218067.a] [A000466, A000466.P5626493666969552810.a, A001106, A001106.P14394773760670510598.a]

end A046691

/-! ## A046691.P16770297519374606810

`A004538(n)-A005475(n)`
-/

namespace A046691.P16770297519374606810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004538 n - A005475 n

end

end A046691.P16770297519374606810

namespace A046691

/-- `A004538(n)-A005475(n)` -/
def P16770297519374606810.Spec : Prop :=
  ∀ n, P16770297519374606810.a n = A046691 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16770297519374606810.correct : P16770297519374606810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A046691] [A046691.P16770297519374606810.a, A046691.P4440521238781218067.a] [A004538, A004538.P10298653278695798692.a, A005475, A005475.P15184904620928258333.a]

end A046691

/-!
# A046692: Dirichlet inverse of sigma function (A000203).

The programs for A046692, the canonical program `A046692.P11257548500229714198` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046692 has offset 1).

The definition of A046692 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A046692.P11257548500229714198

`∑{#}[n, gcd(#+1, n+1)*A007427(gcd(#+1, n+1))]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A046692

/-- `∑{#}[n, gcd(#+1, n+1)*A007427(gcd(#+1, n+1))]` -/
def P11257548500229714198.Spec : Prop :=
  ∀ n, P11257548500229714198.a n = A046692 (n + 1)

theorem P11257548500229714198.correct : P11257548500229714198.Spec := by
  intro n
  simp only [A046692, Nat.add_sub_cancel]

end A046692

/-! ## A046692.P13208057133948708692

`A323403(n+1)-∑{d}[n+1, #]`
-/

namespace A046692.P13208057133948708692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323403 (n + 1) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A046692.P13208057133948708692

namespace A046692

/-- `A323403(n+1)-∑{d}[n+1, #]` -/
def P13208057133948708692.Spec : Prop :=
  ∀ n, P13208057133948708692.a n = A046692 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13208057133948708692.correct : P13208057133948708692.Spec := by
  intro n
  simp only [A046692, Nat.add_sub_cancel, A046692.P13208057133948708692.f1, A046692.P13208057133948708692.a, A046692.P11257548500229714198.f1, A046692.P11257548500229714198.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A323403, A323403.P2905685922637902047.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046692

/-! ## A046692.P2122140602833396605

`∑{d}[n+1, #*A327960((n+1)/#)]`
-/

namespace A046692.P2122140602833396605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A327960 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P2122140602833396605

namespace A046692

/-- `∑{d}[n+1, #*A327960((n+1)/#)]` -/
def P2122140602833396605.Spec : Prop :=
  ∀ n, P2122140602833396605.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P6218208306061640536

`A323403(n+1)-A000203(n+1)`
-/

namespace A046692.P6218208306061640536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323403 (n + 1) - A000203 (n + 1)

end

end A046692.P6218208306061640536

namespace A046692

/-- `A323403(n+1)-A000203(n+1)` -/
def P6218208306061640536.Spec : Prop :=
  ∀ n, P6218208306061640536.a n = A046692 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6218208306061640536.correct : P6218208306061640536.Spec := by
  intro n
  simp only [A046692, Nat.add_sub_cancel, A046692.P6218208306061640536.a, A046692.P11257548500229714198.f1, A046692.P11257548500229714198.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A323403, A323403.P2905685922637902047.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046692

/-! ## A046692.P290233297002435685

`A378229(n+1)/A003961(n+1)`
-/

namespace A046692.P290233297002435685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378229 (n + 1) : ℚ) / (A003961 (n + 1) : ℚ)

end

end A046692.P290233297002435685

namespace A046692

/-- `A378229(n+1)/A003961(n+1)` -/
def P290233297002435685.Spec : Prop :=
  ∀ n, P290233297002435685.a n = (A046692 (n + 1) : ℚ)

end A046692

/-! ## A046692.P13626301450657378358

`(A378211(n+1)+A055615(n+1))/2`
-/

namespace A046692.P13626301450657378358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378211 (n + 1) + A055615 (n + 1) : ℚ) / 2

end

end A046692.P13626301450657378358

namespace A046692

/-- `(A378211(n+1)+A055615(n+1))/2` -/
def P13626301450657378358.Spec : Prop :=
  ∀ n, P13626301450657378358.a n = (A046692 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13626301450657378358.correct : P13626301450657378358.Spec := by
  intro n
  simp only [A046692, Nat.add_sub_cancel, A046692.P13626301450657378358.a, A046692.P11257548500229714198.f1, A046692.P11257548500229714198.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A055615, A055615.P8993130195977213181.a, A378211, A378211.P10174579376731078055.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A046692

/-! ## A046692.P2950453407224442031

`∑{d}[n+1, A007427(#)*A023900((n+1)/#)]`
-/

namespace A046692.P2950453407224442031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A023900 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P2950453407224442031

namespace A046692

/-- `∑{d}[n+1, A007427(#)*A023900((n+1)/#)]` -/
def P2950453407224442031.Spec : Prop :=
  ∀ n, P2950453407224442031.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P10181420092669170870

`∑{d}[n+1, A000056(#)*A053825((n+1)/#)]`
-/

namespace A046692.P10181420092669170870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000056 d * A053825 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P10181420092669170870

namespace A046692

/-- `∑{d}[n+1, A000056(#)*A053825((n+1)/#)]` -/
def P10181420092669170870.Spec : Prop :=
  ∀ n, P10181420092669170870.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P9531334060276509450

`∑{d}[n+1, A002618(#)*A053822((n+1)/#)]`
-/

namespace A046692.P9531334060276509450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A002618 d * A053822 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P9531334060276509450

namespace A046692

/-- `∑{d}[n+1, A002618(#)*A053822((n+1)/#)]` -/
def P9531334060276509450.Spec : Prop :=
  ∀ n, P9531334060276509450.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P17926528164749732773

`∑{d}[n+1, A008683(#)*A055615((n+1)/#)]`
-/

namespace A046692.P17926528164749732773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A055615 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P17926528164749732773

namespace A046692

/-- `∑{d}[n+1, A008683(#)*A055615((n+1)/#)]` -/
def P17926528164749732773.Spec : Prop :=
  ∀ n, P17926528164749732773.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P11412668874415589113

`∑{d}[n+1, A007428(#)*A130054((n+1)/#)]`
-/

namespace A046692.P11412668874415589113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A130054 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P11412668874415589113

namespace A046692

/-- `∑{d}[n+1, A007428(#)*A130054((n+1)/#)]` -/
def P11412668874415589113.Spec : Prop :=
  ∀ n, P11412668874415589113.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P13471128838698114500

`∑{d}[n+1, A000290(#)*A328254((n+1)/#)]`
-/

namespace A046692.P13471128838698114500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000290 d * A328254 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P13471128838698114500

namespace A046692

/-- `∑{d}[n+1, A000290(#)*A328254((n+1)/#)]` -/
def P13471128838698114500.Spec : Prop :=
  ∀ n, P13471128838698114500.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P11089064077477470193

`∑{d}[n+1, A000010(#)*A328722((n+1)/#)]`
-/

namespace A046692.P11089064077477470193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A328722 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P11089064077477470193

namespace A046692

/-- `∑{d}[n+1, A000010(#)*A328722((n+1)/#)]` -/
def P11089064077477470193.Spec : Prop :=
  ∀ n, P11089064077477470193.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P1739446018504935078

`∑{d}[n+1, A007432(#)*A328641((n+1)/#)]`
-/

namespace A046692.P1739446018504935078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A328641 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P1739446018504935078

namespace A046692

/-- `∑{d}[n+1, A007432(#)*A328641((n+1)/#)]` -/
def P1739446018504935078.Spec : Prop :=
  ∀ n, P1739446018504935078.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P7268571070457366464

`∑{d}[n+1, A010052(#)*A347090((n+1)/#)]`
-/

namespace A046692.P7268571070457366464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 d * A347090 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P7268571070457366464

namespace A046692

/-- `∑{d}[n+1, A010052(#)*A347090((n+1)/#)]` -/
def P7268571070457366464.Spec : Prop :=
  ∀ n, P7268571070457366464.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P12495336187851030106

`∑{d}[n+1, A063445(#)*A334657((n+1)/#)]`
-/

namespace A046692.P12495336187851030106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063445 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P12495336187851030106

namespace A046692

/-- `∑{d}[n+1, A063445(#)*A334657((n+1)/#)]` -/
def P12495336187851030106.Spec : Prop :=
  ∀ n, P12495336187851030106.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P17826134031675244791

`∑{d}[n+1, A092673(#)*A349341((n+1)/#)]`
-/

namespace A046692.P17826134031675244791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A092673 d * A349341 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P17826134031675244791

namespace A046692

/-- `∑{d}[n+1, A092673(#)*A349341((n+1)/#)]` -/
def P17826134031675244791.Spec : Prop :=
  ∀ n, P17826134031675244791.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P15115312446327901181

`∑{d}[n+1, A117212(#)*A327274((n+1)/#)]`
-/

namespace A046692.P15115312446327901181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A117212 d * A327274 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P15115312446327901181

namespace A046692

/-- `∑{d}[n+1, A117212(#)*A327274((n+1)/#)]` -/
def P15115312446327901181.Spec : Prop :=
  ∀ n, P15115312446327901181.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P13693026271560730462

`∑{d}[n+1, A087003(#)*A359484((n+1)/#)]`
-/

namespace A046692.P13693026271560730462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087003 d * A359484 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P13693026271560730462

namespace A046692

/-- `∑{d}[n+1, A087003(#)*A359484((n+1)/#)]` -/
def P13693026271560730462.Spec : Prop :=
  ∀ n, P13693026271560730462.a n = A046692 (n + 1)

end A046692

/-! ## A046692.P12369804261751527730

`∑{d}[n+1, A130107(#)*A347092((n+1)/#)]`
-/

namespace A046692.P12369804261751527730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130107 d * A347092 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A046692.P12369804261751527730

namespace A046692

/-- `∑{d}[n+1, A130107(#)*A347092((n+1)/#)]` -/
def P12369804261751527730.Spec : Prop :=
  ∀ n, P12369804261751527730.a n = A046692 (n + 1)

end A046692

/-!
# A046693: Size of smallest subset S of N={0,1,2,...,n} such that S-S=N, where S-S={abs(i-j) | i,j in S}.

The programs for A046693, there is no canonical definition to state claims against.
-/

/-! ## A046693.P5941308003132179915

`A103298(n)+1`
-/

namespace A046693.P5941308003132179915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103298 n + 1

end

end A046693.P5941308003132179915

/-! ## A046693.P167615422025804923

`A175213(A103298(n)²)`
-/

namespace A046693.P167615422025804923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175213 (A103298 n ^ 2).toNat

end

end A046693.P167615422025804923

/-! ## A046693.P16719234045140102686

`A260056(A103298(n)²)`
-/

namespace A046693.P16719234045140102686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260056 (A103298 n ^ 2).toNat

end

end A046693.P16719234045140102686

/-! ## A046693.P13812551775061493017

`A008619(2*A103298(n))`
-/

namespace A046693.P13812551775061493017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A103298 n).toNat

end

end A046693.P13812551775061493017

/-! ## A046693.P1923586409607524934

`A027656(2*A103298(n))`
-/

namespace A046693.P1923586409607524934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (2 * A103298 n).toNat

end

end A046693.P1923586409607524934

/-! ## A046693.P1533785009176700252

`A028242(2*A103298(n))`
-/

namespace A046693.P1533785009176700252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A103298 n).toNat

end

end A046693.P1533785009176700252

/-! ## A046693.P4683668526019876241

`A052938(2*A103298(n))`
-/

namespace A046693.P4683668526019876241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 * A103298 n).toNat

end

end A046693.P4683668526019876241

/-! ## A046693.P8813518150874311268

`A080513(2*A103298(n))`
-/

namespace A046693.P8813518150874311268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (2 * A103298 n).toNat

end

end A046693.P8813518150874311268

/-! ## A046693.P8738632826830154002

`A008611(3*A103298(n))`
-/

namespace A046693.P8738632826830154002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A103298 n).toNat

end

end A046693.P8738632826830154002

/-! ## A046693.P2159123311776379653

`A008620(3*A103298(n))`
-/

namespace A046693.P2159123311776379653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A103298 n).toNat

end

end A046693.P2159123311776379653

/-! ## A046693.P210420377633377833

`A008621(4*A103298(n))`
-/

namespace A046693.P210420377633377833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A103298 n).toNat

end

end A046693.P210420377633377833

/-! ## A046693.P1641827585158130511

`A008612(6*A103298(n))`
-/

namespace A046693.P1641827585158130511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (6 * A103298 n).toNat

end

end A046693.P1641827585158130511

/-! ## A046693.P5435900404447102159

`A008651(30*A103298(n))`
-/

namespace A046693.P5435900404447102159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (30 * A103298 n).toNat

end

end A046693.P5435900404447102159

/-! ## A046693.P3318272014890969308

`1-A001057(2*A103298(n))`
-/

namespace A046693.P3318272014890969308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001057 (2 * A103298 n).toNat

end

end A046693.P3318272014890969308

/-! ## A046693.P5914063812493337787

`A001057(or(1, 2*A103298(n)))`
-/

namespace A046693.P5914063812493337787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (Int.lor 1 (2 * A103298 n)).toNat

end

end A046693.P5914063812493337787

/-!
# A046694: Ramanujan tau numbers mod 691 = sum of 11th power of divisors mod 691.

The programs for A046694, the canonical program `A046694.P13063374531925501038` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046694 has offset 1).

The definition of A046694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A046694.P7019122345201478668

`∑[abs(Δ[∑{d}[n, #^11]])]%691`
-/

namespace A046694.P7019122345201478668
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d ^ 11

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 691

end

end A046694.P7019122345201478668

namespace A046694

/-- `∑[abs(Δ[∑{d}[n, #^11]])]%691` -/
def P7019122345201478668.Spec : Prop :=
  ∀ n, P7019122345201478668.a n = A046694 (n + 1)

end A046694

/-! ## A046694.P13063374531925501038

`A013959(n+1)%691`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A046694

/-- `A013959(n+1)%691` -/
def P13063374531925501038.Spec : Prop :=
  ∀ n, P13063374531925501038.a n = A046694 (n + 1)

theorem P13063374531925501038.correct : P13063374531925501038.Spec := by
  intro n
  simp only [A046694, Nat.add_sub_cancel]

end A046694

/-!
# A046695: Sprague-Grundy values for the game Couples-are-Forever (and for octal games .6, .601, .61, .611, .62, .621, .63, .631).

The programs for A046695, there is no canonical definition to state claims against.
-/

/-! ## A046695.P14608039745122073558

`∑{e}[A011782(n), A071433(#)]`
-/

namespace A046695.P14608039745122073558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A071433 (Nat.factorization (f1 n).natAbs p)

end

end A046695.P14608039745122073558

/-! ## A046695.P1592253109037064516

`A002188(eq[A034547(n+1), A237420(n)])`
-/

namespace A046695.P1592253109037064516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034547 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002188 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A046695.P1592253109037064516

/-!
# A046696: Nim-value of 0 for Couples-are-Forever occurs for these heap sizes.

The programs for A046696, there is no canonical definition to state claims against.
-/

/-! ## A046696.P10090699430479540336

`A267194(n+1)+1`
-/

namespace A046696.P10090699430479540336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267194 (n + 1) + 1

end

end A046696.P10090699430479540336

/-! ## A046696.P16123771031969407472

`eq[0, A046695(n)]+1`
-/

namespace A046696.P16123771031969407472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046695 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A046696.P16123771031969407472

/-! ## A046696.P6979416108166022562

`A141310(A267194(n+1))`
-/

namespace A046696.P6979416108166022562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A267194 (n + 1)).toNat

end

end A046696.P6979416108166022562

/-! ## A046696.P15562595789596320821

`record[gcd(A000027(n+1), A046695(n))]`
-/

namespace A046696.P15562595789596320821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A046695 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A046696.P15562595789596320821

/-! ## A046696.P3541799636871447897

`A137295(A028310(n))+A040000(n)`
-/

namespace A046696.P3541799636871447897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137295 (A028310 n).toNat + A040000 n

end

end A046696.P3541799636871447897

/-!
# A046697: Number of catacondensed simply-connected monopentapolyhexes (catafusenes).

The programs for A046697, there is no canonical definition to state claims against.
-/

/-! ## A046697.P11150720388313312903

`A038392(n+1)+A044046(n)`
-/

namespace A046697.P11150720388313312903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038392 (n + 1) + A044046 n

end

end A046697.P11150720388313312903

/-! ## A046697.P8809644702968856539

`A044048(n)-A044047(n)`
-/

namespace A046697.P8809644702968856539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044048 n - A044047 n

end

end A046697.P8809644702968856539

/-! ## A046697.P3249522377103466518

`A181768(n)+∑[A044046(n)]`
-/

namespace A046697.P3249522377103466518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046697.P3249522377103466518

/-! ## A046697.P9714254874641044349

`A045868(n)-∑[A045908(n)]`
-/

namespace A046697.P9714254874641044349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045868 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046697.P9714254874641044349

/-! ## A046697.P3452131989078563677

`Δ[∑[A044045(n)]-A181768(n)]`
-/

namespace A046697.P3452131989078563677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A046697.P3452131989078563677

/-! ## A046697.P5975367397693548756

`A044045(n+1)-Δ[A181768(n)]`
-/

namespace A046697.P5975367397693548756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 (n + 1) - (f1 (n + 1) - f1 n)

end

end A046697.P5975367397693548756

/-! ## A046697.P14235292573594020683

`Δ[A044045(n)]-A030529(n+2)`
-/

namespace A046697.P14235292573594020683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A030529 (n + 2)

end

end A046697.P14235292573594020683

/-! ## A046697.P14026218130345741000

`A038392(n+2)-Δ[A181768(n)]`
-/

namespace A046697.P14026218130345741000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038392 (n + 2) - (f1 (n + 1) - f1 n)

end

end A046697.P14026218130345741000

/-! ## A046697.P8122313180557018044

`A055879(n+1)+A024311(n+1)`
-/

namespace A046697.P8122313180557018044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055879 (n + 1) + A024311 (n + 1)

end

end A046697.P8122313180557018044

/-! ## A046697.P12335901341946528494

`A044046(n)+A044045(A028310(n))`
-/

namespace A046697.P12335901341946528494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044046 n + A044045 (A028310 n).toNat

end

end A046697.P12335901341946528494

/-! ## A046697.P13581362098256569821

`A044045(A028310(n)+1)-A002212(n)`
-/

namespace A046697.P13581362098256569821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 (A028310 n + 1).toNat - A002212 n

end

end A046697.P13581362098256569821

/-! ## A046697.P706452839378122193

`A000007(n)+A044046(n)+A044045(n)`
-/

namespace A046697.P706452839378122193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A044046 n + A044045 n)

end

end A046697.P706452839378122193

/-! ## A046697.P6706367784164871183

`A044045(n+1)+A000007(n)-A002212(n)`
-/

namespace A046697.P6706367784164871183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 (n + 1) + (A000007 n - A002212 n)

end

end A046697.P6706367784164871183

/-! ## A046697.P9552078776448354693

`A038392(n+2)+A045868(n)-A002212(n+1)`
-/

namespace A046697.P9552078776448354693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038392 (n + 2) + (A045868 n - A002212 (n + 1))

end

end A046697.P9552078776448354693

/-!
# A046698: a(0) = 0, a(1) = 1, a(n) = a(a(n-1)) + a(a(n-2)) if n > 1.

The programs for A046698, the canonical program `A046698.P7385547556069971027` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046698 has offset 0).

The definition of A046698 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)` (program `A046698.P7385547556069971027`, by `A046698.P7385547556069971027.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A046698.P7385547556069971027

`a(n-1)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046698

/-- `a(n-1)` -/
def P7385547556069971027.Spec : Prop :=
  ∀ n, (P7385547556069971027.a n : ℤ) = A046698 n

theorem P7385547556069971027.correct : P7385547556069971027.Spec := by
  intro n
  simp only [A046698]

end A046698

/-! ## A046698.P2377589415217908102

`a(n-2)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046698.P2377589415217908102
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 2, 2] fun n a =>
  a (n - 2)

end

end A046698.P2377589415217908102

namespace A046698

/-- `a(n-2)` -/
def P2377589415217908102.Spec : Prop :=
  ∀ n, (P2377589415217908102.a n : ℤ) = A046698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2377589415217908102.correct : P2377589415217908102.Spec := by
  sequence_tactic Tactics.keepers_merged [A046698] [A046698.P2377589415217908102.a, A046698.P7385547556069971027.a] []

end A046698

/-! ## A046698.P9019788629881825975

`1+a(a(n-1))` with `a(0)=0, a(1)=1, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046698.P9019788629881825975
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  1 + a (a (n - 1))

end

end A046698.P9019788629881825975

namespace A046698

/-- `1+a(a(n-1))` -/
def P9019788629881825975.Spec : Prop :=
  ∀ n, (P9019788629881825975.a n : ℤ) = A046698 n

end A046698

/-! ## A046698.P16215011140649265158

`1+a(a(a(n-1)))` with `a(0)=0, a(1)=1, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046698.P16215011140649265158
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  1 + a (a (a (n - 1)))

end

end A046698.P16215011140649265158

namespace A046698

/-- `1+a(a(a(n-1)))` -/
def P16215011140649265158.Spec : Prop :=
  ∀ n, (P16215011140649265158.a n : ℤ) = A046698 n

end A046698

/-! ## A046698.P12138239371150468814

`1+a(a(a(a(n-1))))` with `a(0)=0, a(1)=1, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046698.P12138239371150468814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  1 + a (a (a (a (n - 1))))

end

end A046698.P12138239371150468814

namespace A046698

/-- `1+a(a(a(a(n-1))))` -/
def P12138239371150468814.Spec : Prop :=
  ∀ n, (P12138239371150468814.a n : ℤ) = A046698 n

end A046698

/-! ## A046698.P5448304770090406625

`a(a(n-1))+a(a(n-2))` with `a(0)=0, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A046698.P5448304770090406625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (a (n - 1)) + a (a (n - 2))

end

end A046698.P5448304770090406625

namespace A046698

/-- `a(a(n-1))+a(a(n-2))` -/
def P5448304770090406625.Spec : Prop :=
  ∀ n, (P5448304770090406625.a n : ℤ) = A046698 n

end A046698

/-!
# A046699: a(1) = a(2) = 1, a(n) = a(n - a(n-1)) + a(n-1 - a(n-2)) if n > 2.

The programs for A046699, the canonical program `A046699.P9378092664418736944` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A046699 has offset 1).

The definition of A046699 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-1-a(n-2))` (program `A046699.P9378092664418736944`, by `A046699.P9378092664418736944.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A046699.P9378092664418736944

`a(n-a(n-1))+a(n-1-a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A046699

/-- `a(n-a(n-1))+a(n-1-a(n-2))` -/
def P9378092664418736944.Spec : Prop :=
  ∀ n, (P9378092664418736944.a n : ℤ) = A046699 (n + 1)

theorem P9378092664418736944.correct : P9378092664418736944.Spec := by
  intro n
  simp only [A046699, Nat.add_sub_cancel]

end A046699

/-! ## A046699.P6712448678598353460

`∑[char[a(floor(n/2))+n]]` with `a(0)=0, a(1)=2`
-/

namespace A046699.P6712448678598353460
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046699.P6712448678598353460

namespace A046699

/-- `∑[char[a(floor(n/2))+n]]` -/
def P6712448678598353460.Spec : Prop :=
  ∀ n, (P6712448678598353460.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P3137240001226907963

`comp[∑[val(n+1, 2)+2]]+1-n`
-/

namespace A046699.P3137240001226907963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1 : ℤ) - (n : ℤ)

end

end A046699.P3137240001226907963

namespace A046699

/-- `comp[∑[val(n+1, 2)+2]]+1-n` -/
def P3137240001226907963.Spec : Prop :=
  ∀ n, P3137240001226907963.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P2572575010033109113

`∑[char[val(n+1, 2)+a(n-1)]]` with `a(0)=0, a(1)=2`
-/

namespace A046699.P2572575010033109113
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  SequenceMachineLib.valuation (n + 1) 2 + f2 (n - 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A046699.P2572575010033109113

namespace A046699

/-- `∑[char[val(n+1, 2)+a(n-1)]]` -/
def P2572575010033109113.Spec : Prop :=
  ∀ n, (P2572575010033109113.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P11335317106605783697

`∑[char[∑[val(n+1, 2)+1]+1]]+1`
-/

namespace A046699.P11335317106605783697
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A046699.P11335317106605783697

namespace A046699

/-- `∑[char[∑[val(n+1, 2)+1]+1]]+1` -/
def P11335317106605783697.Spec : Prop :=
  ∀ n, (P11335317106605783697.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P121068589245997773

`floor(a(n-a(n-1))+(a(n-1)+1)/2)` with `a(0)=1, a(1)=1`
-/

namespace A046699.P121068589245997773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊(a ((n : ℤ) - a (n - 1)).toNat : ℚ) + (a (n - 1) + 1 : ℚ) / 2⌋

end

end A046699.P121068589245997773

namespace A046699

/-- `floor(a(n-a(n-1))+(a(n-1)+1)/2)` -/
def P121068589245997773.Spec : Prop :=
  ∀ n, P121068589245997773.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P16564245035682137332

`2-floor(a(n-1)/a(n-a(n-1))-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A046699.P16564245035682137332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - ⌊(a (n - 1) : ℚ) / (a ((n : ℤ) - a (n - 1)).toNat : ℚ) - (a (n - 1) : ℚ)⌋

end

end A046699.P16564245035682137332

namespace A046699

/-- `2-floor(a(n-1)/a(n-a(n-1))-a(n-1))` -/
def P16564245035682137332.Spec : Prop :=
  ∀ n, P16564245035682137332.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P2816878762191385582

`ceil(A007843(n)/2)`
-/

namespace A046699.P2816878762191385582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007843 n : ℚ) / 2⌉

end

end A046699.P2816878762191385582

namespace A046699

/-- `ceil(A007843(n)/2)` -/
def P2816878762191385582.Spec : Prop :=
  ∀ n, P2816878762191385582.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P9388519478135794610

`∑[char[A101925(n+1)]]+1`
-/

namespace A046699.P9388519478135794610
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A046699.P9388519478135794610

namespace A046699

/-- `∑[char[A101925(n+1)]]+1` -/
def P9388519478135794610.Spec : Prop :=
  ∀ n, (P9388519478135794610.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P13081679204619673567

`comp[∑[A085058(n)]]+1-n`
-/

namespace A046699.P13081679204619673567
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085058 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) + (1 - (n : ℤ))

end

end A046699.P13081679204619673567

namespace A046699

/-- `comp[∑[A085058(n)]]+1-n` -/
def P13081679204619673567.Spec : Prop :=
  ∀ n, P13081679204619673567.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P15059864053059531465

`A079559(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A046699.P15059864053059531465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A079559 (n - 1) + a (n - 1)

end

end A046699.P15059864053059531465

namespace A046699

/-- `A079559(n-1)+a(n-1)` -/
def P15059864053059531465.Spec : Prop :=
  ∀ n, P15059864053059531465.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P8794925889749683072

`∑[char[∑[A001511(n+1)]+1]]+1`
-/

namespace A046699.P8794925889749683072
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A046699.P8794925889749683072

namespace A046699

/-- `∑[char[∑[A001511(n+1)]+1]]+1` -/
def P8794925889749683072.Spec : Prop :=
  ∀ n, (P8794925889749683072.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P14397785386290496315

`char[A005187(n+1)+1]+a(n-1)` with `a(0)=1`
-/

namespace A046699.P14397785386290496315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + a (n - 1)

end

end A046699.P14397785386290496315

namespace A046699

/-- `char[A005187(n+1)+1]+a(n-1)` -/
def P14397785386290496315.Spec : Prop :=
  ∀ n, (P14397785386290496315.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P11939241078988376334

`∑[char[2*(n+1)-(A000120(n+1)-1)]]+1`
-/

namespace A046699.P11939241078988376334
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - (A000120 (n + 1) - 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A046699.P11939241078988376334

namespace A046699

/-- `∑[char[2*(n+1)-(A000120(n+1)-1)]]+1` -/
def P11939241078988376334.Spec : Prop :=
  ∀ n, (P11939241078988376334.a n : ℤ) = A046699 (n + 1)

end A046699

/-! ## A046699.P7473842857606712284

`A007843(A028310(n))/2`
-/

namespace A046699.P7473842857606712284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007843 (A028310 n).toNat : ℚ) / 2

end

end A046699.P7473842857606712284

namespace A046699

/-- `A007843(A028310(n))/2` -/
def P7473842857606712284.Spec : Prop :=
  ∀ n, P7473842857606712284.a n = (A046699 (n + 1) : ℚ)

end A046699

/-! ## A046699.P10671102442880973033

`A007843(n)/A040000(n)`
-/

namespace A046699.P10671102442880973033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007843 n : ℚ) / (A040000 n : ℚ)

end

end A046699.P10671102442880973033

namespace A046699

/-- `A007843(n)/A040000(n)` -/
def P10671102442880973033.Spec : Prop :=
  ∀ n, P10671102442880973033.a n = (A046699 (n + 1) : ℚ)

end A046699

/-! ## A046699.P3136777977298692422

`A006949(A070939(n)-1+n)`
-/

namespace A046699.P3136777977298692422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006949 (A070939 n - 1 + (n : ℤ)).toNat

end

end A046699.P3136777977298692422

namespace A046699

/-- `A006949(A070939(n)-1+n)` -/
def P3136777977298692422.Spec : Prop :=
  ∀ n, P3136777977298692422.a n = A046699 (n + 1)

end A046699

/-! ## A046699.P3799167013913349021

`A007843(A000007(n)+n)/2`
-/

namespace A046699.P3799167013913349021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007843 (A000007 n + (n : ℤ)).toNat : ℚ) / 2

end

end A046699.P3799167013913349021

namespace A046699

/-- `A007843(A000007(n)+n)/2` -/
def P3799167013913349021.Spec : Prop :=
  ∀ n, P3799167013913349021.a n = (A046699 (n + 1) : ℚ)

end A046699

/-! ## A046699.P3031708539957700163

`A007843(n)/(1-A057428(n))`
-/

namespace A046699.P3031708539957700163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007843 n : ℚ) / (1 - A057428 n : ℚ)

end

end A046699.P3031708539957700163

namespace A046699

/-- `A007843(n)/(1-A057428(n))` -/
def P3031708539957700163.Spec : Prop :=
  ∀ n, P3031708539957700163.a n = (A046699 (n + 1) : ℚ)

end A046699

/-! ## A046699.P16605388498363033946

`A288934(n+1)-A087156(n+1)`
-/

namespace A046699.P16605388498363033946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288934 (n + 1) - A087156 (n + 1)

end

end A046699.P16605388498363033946

namespace A046699

/-- `A288934(n+1)-A087156(n+1)` -/
def P16605388498363033946.Spec : Prop :=
  ∀ n, P16605388498363033946.a n = A046699 (n + 1)

end A046699

